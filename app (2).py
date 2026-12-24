"""
SendRadar - compare ways to send money home from Dubai
Run:  python3 app.py
Then open http://127.0.0.1:5000

WHAT IS IN THIS FILE
  1. Settings you should change (name, contact email, affiliate links)
  2. Countries, providers, fees (VERIFIED = real, everything else = Estimate)
  3. Exchange rates (two free sources, updated about once a day)
  4. Sign in with email or phone (one-time code), account page
  5. Pages (look and words in English, Hindi, Urdu, Tagalog)
  6. Installable app files (icon, manifest, offline page)

SETTINGS FOR SIGN-IN (environment variables, all optional for testing)
  SECRET_KEY                       a long random text, keeps logins safe
  ENABLE_LOGIN=1                   turns the Sign in feature ON (OFF by default online)
  BREVO_API_KEY + EMAIL_FROM       to send email codes over https (works on free Render)
  RESEND_API_KEY + EMAIL_FROM      same, with Resend instead of Brevo
  SMTP_HOST SMTP_PORT SMTP_USER SMTP_PASS SMTP_FROM     email by SMTP (blocked on free Render)
  TWILIO_SID TWILIO_TOKEN TWILIO_FROM                   to send SMS codes
  DB_PATH                          where the user database file is kept
  COOKIE_SECURE=1  BEHIND_PROXY=1  set both when the site is online (https)
  DEV_CODES=1                      show codes in the terminal (testing only)
Sign-in needs a database that survives restarts. Free hosting does not keep
files, so keep ENABLE_LOGIN off until you have a paid disk or a database.
"""
import base64
import hashlib
import hmac
import json
import os
import re
import secrets
import smtplib
import sqlite3
import ssl
import struct
from werkzeug.security import generate_password_hash, check_password_hash
import threading
import time
import urllib.parse
import urllib.request
import zlib
from contextlib import closing
from email.message import EmailMessage
from functools import lru_cache

from flask import (Flask, Response, abort, g, redirect, render_template,
                   request, session, render_template_string)
from jinja2 import DictLoader

# ===========================================================================
# 1. SETTINGS YOU SHOULD CHANGE
# ===========================================================================
APP_NAME = os.environ.get("APP_NAME", "FlashRemit")
CONTACT_EMAIL = os.environ.get("CONTACT_EMAIL", "your-email@example.com")   # set CONTACT_EMAIL online
DATA_UPDATED = "18 Dec 2026"                  # change when you update the fees

# YOUR AFFILIATE LINKS ("" = none yet, the official website is used).
# You can use {amount} {cc} {cur} {pay} inside a link, they are filled in.
LINKS = {
    "Remitly": "", "Western Union": "", "Al Ansari Exchange": "",
    "LuLu Exchange": "", "Lari Exchange": "", "MoneyGram": "",
    "GCC Exchange": "", "Al Fardan Exchange": "",
    "Emirates NBD DirectRemit": "", "TapTap Send": "", "Careem Pay": "",
}
# Official websites (please check them, they could not be tested from here).
SITES = {
    "Remitly": "https://www.remitly.com/ae/en/",
    "Western Union": "https://www.westernunion.com/AE/en/",
    "Al Ansari Exchange": "https://alansariexchange.com/",
    "LuLu Exchange": "https://www.luluexchange.com/",
    "Lari Exchange": "https://www.lariexchange.com/",
    "MoneyGram": "https://www.moneygram.com/",
    "GCC Exchange": "https://www.gccexchange.com/",
    "Al Fardan Exchange": "https://www.alfardanexchange.com/",
    "Emirates NBD DirectRemit": "https://www.emiratesnbd.com/",
    "TapTap Send": "https://www.taptapsend.com/",
    "Careem Pay": "https://www.careem.com/",
}

HERE = os.path.dirname(os.path.abspath(__file__))
DB_PATH = os.environ.get("DB_PATH", os.path.join(HERE, "sendradar.db"))
DEV_CODES = os.environ.get("DEV_CODES") == "1"
LOGIN_ENABLED = os.environ.get("ENABLE_LOGIN", "1") == "1"
INF = float("inf")
EST = "Estimate"
WB25 = "World Bank, Aug 2025"
WB24 = "World Bank, Nov 2024"

# ===========================================================================
# APP + SECURITY SETUP
# ===========================================================================
app = Flask(__name__)


def load_secret():
    key = os.environ.get("SECRET_KEY")
    if key:
        return key
    path = os.path.join(HERE, ".secret_key")
    try:
        with open(path) as f:
            return f.read().strip()
    except OSError:
        key = secrets.token_hex(32)
        try:
            fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600)
            with os.fdopen(fd, "w") as f:
                f.write(key)
        except OSError:
            pass
        return key


app.secret_key = load_secret()
app.config.update(
    SESSION_COOKIE_HTTPONLY=True,
    SESSION_COOKIE_SAMESITE="Lax",
    SESSION_COOKIE_SECURE=os.environ.get("COOKIE_SECURE") == "1",
    PERMANENT_SESSION_LIFETIME=30 * 24 * 3600,
    MAX_CONTENT_LENGTH=16 * 1024,
)
if os.environ.get("BEHIND_PROXY") == "1":
    from werkzeug.middleware.proxy_fix import ProxyFix
    app.wsgi_app = ProxyFix(app.wsgi_app, x_for=1, x_proto=1)


@app.after_request
def security_headers(resp):
    resp.headers.setdefault("X-Content-Type-Options", "nosniff")
    resp.headers.setdefault("X-Frame-Options", "DENY")
    resp.headers.setdefault("Referrer-Policy", "strict-origin-when-cross-origin")
    if request.path in ("/login", "/verify", "/account"):
        resp.headers["Cache-Control"] = "no-store"
    return resp


# ===========================================================================
# 2. COUNTRIES, PROVIDERS, FEES
# ===========================================================================
def C(code, cur, en, hi=None, ur=None, tl=None):
    return code, {"code": cur, "name": {"en": en, "hi": hi or en, "ur": ur or en, "tl": tl or en}}


TOP = ["IN", "PK", "PH", "BD", "EG", "LK", "NP"]

_countries = dict([
    C("IN", "INR", "India", "\u092d\u093e\u0930\u0924", "\u0628\u06be\u0627\u0631\u062a"),
    C("PK", "PKR", "Pakistan", "\u092a\u093e\u0915\u093f\u0938\u094d\u0924\u093e\u0928", "\u067e\u0627\u06a9\u0633\u062a\u0627\u0646"),
    C("PH", "PHP", "Philippines", "\u092b\u093f\u0932\u0940\u092a\u0940\u0902\u0938", "\u0641\u0644\u067e\u0627\u0626\u0646", "Pilipinas"),
    C("BD", "BDT", "Bangladesh", "\u092c\u093e\u0902\u0917\u094d\u0932\u093e\u0926\u0947\u0936", "\u0628\u0646\u06af\u0644\u06c1 \u062f\u06cc\u0634"),
    C("EG", "EGP", "Egypt", "\u092e\u093f\u0938\u094d\u0930", "\u0645\u0635\u0631", "Ehipto"),
    C("LK", "LKR", "Sri Lanka", "\u0936\u094d\u0930\u0940\u0932\u0902\u0915\u093e", "\u0633\u0631\u06cc \u0644\u0646\u06a9\u0627"),
    C("NP", "NPR", "Nepal", "\u0928\u0947\u092a\u093e\u0932", "\u0646\u06cc\u067e\u0627\u0644"),
    C("ID", "IDR", "Indonesia", "\u0907\u0902\u0921\u094b\u0928\u0947\u0936\u093f\u092f\u093e", "\u0627\u0646\u0688\u0648\u0646\u06cc\u0634\u06cc\u0627"),
    C("JO", "JOD", "Jordan", "\u091c\u0949\u0930\u094d\u0921\u0928", "\u0627\u0631\u062f\u0646"),
    C("MA", "MAD", "Morocco", "\u092e\u094b\u0930\u0915\u094d\u0915\u094b", "\u0645\u0631\u0627\u06a9\u0634"),
    C("TN", "TND", "Tunisia", "\u091f\u094d\u092f\u0942\u0928\u0940\u0936\u093f\u092f\u093e", "\u062a\u06cc\u0648\u0646\u0633"),
    C("IQ", "IQD", "Iraq", "\u0907\u0930\u093e\u0915", "\u0639\u0631\u0627\u0642"),
    C("KE", "KES", "Kenya", "\u0915\u0947\u0928\u094d\u092f\u093e", "\u06a9\u06cc\u0646\u06cc\u0627"),
    C("NG", "NGN", "Nigeria", "\u0928\u093e\u0907\u091c\u0940\u0930\u093f\u092f\u093e", "\u0646\u0627\u0626\u06cc\u062c\u06cc\u0631\u06cc\u0627"),
    C("GH", "GHS", "Ghana", "\u0918\u093e\u0928\u093e", "\u06af\u06be\u0627\u0646\u0627"),
    C("UG", "UGX", "Uganda", "\u092f\u0941\u0917\u093e\u0902\u0921\u093e", "\u06cc\u0648\u06af\u0646\u0688\u0627"),
    C("TZ", "TZS", "Tanzania", "\u0924\u0902\u091c\u093c\u093e\u0928\u093f\u092f\u093e", "\u062a\u0646\u0632\u0627\u0646\u06cc\u06c1"),
    C("ET", "ETB", "Ethiopia", "\u0907\u0925\u093f\u092f\u094b\u092a\u093f\u092f\u093e", "\u0627\u06cc\u062a\u06be\u0648\u067e\u06cc\u0627"),
    C("SN", "XOF", "Senegal", "\u0938\u0947\u0928\u0947\u0917\u0932", "\u0633\u06cc\u0646\u06cc\u06af\u0627\u0644"),
    C("CM", "XAF", "Cameroon", "\u0915\u0948\u092e\u0930\u0942\u0928", "\u06a9\u06cc\u0645\u0631\u0648\u0646"),
    C("ZA", "ZAR", "South Africa", "\u0926\u0915\u094d\u0937\u093f\u0923 \u0905\u092b\u094d\u0930\u0940\u0915\u093e", "\u062c\u0646\u0648\u0628\u06cc \u0627\u0641\u0631\u06cc\u0642\u06c1", "Timog Aprika"),
    C("TR", "TRY", "Turkey", "\u0924\u0941\u0930\u094d\u0915\u0940", "\u062a\u0631\u06a9\u06cc"),
    C("CN", "CNY", "China", "\u091a\u0940\u0928", "\u0686\u06cc\u0646"),
    C("MY", "MYR", "Malaysia", "\u092e\u0932\u0947\u0936\u093f\u092f\u093e", "\u0645\u0644\u0627\u0626\u06cc\u0634\u06cc\u0627"),
    C("TH", "THB", "Thailand", "\u0925\u093e\u0908\u0932\u0948\u0902\u0921", "\u062a\u06be\u0627\u0626\u06cc \u0644\u06cc\u0646\u0688"),
    C("VN", "VND", "Vietnam", "\u0935\u093f\u092f\u0924\u0928\u093e\u092e", "\u0648\u06cc\u062a\u0646\u0627\u0645"),
    C("SG", "SGD", "Singapore", "\u0938\u093f\u0902\u0917\u093e\u092a\u0941\u0930", "\u0633\u0646\u06af\u0627\u067e\u0648\u0631"),
    C("KR", "KRW", "South Korea", "\u0926\u0915\u094d\u0937\u093f\u0923 \u0915\u094b\u0930\u093f\u092f\u093e", "\u062c\u0646\u0648\u0628\u06cc \u06a9\u0648\u0631\u06cc\u0627", "Timog Korea"),
    C("JP", "JPY", "Japan", "\u091c\u093e\u092a\u093e\u0928", "\u062c\u0627\u067e\u0627\u0646", "Hapon"),
    C("GB", "GBP", "United Kingdom", "\u092f\u0942\u0928\u093e\u0907\u091f\u0947\u0921 \u0915\u093f\u0902\u0917\u0921\u092e", "\u0628\u0631\u0637\u0627\u0646\u06cc\u06c1"),
    C("US", "USD", "United States", "\u0905\u092e\u0947\u0930\u093f\u0915\u093e", "\u0627\u0645\u0631\u06cc\u06a9\u06c1"),
    C("CA", "CAD", "Canada", "\u0915\u0928\u093e\u0921\u093e", "\u06a9\u06cc\u0646\u06cc\u0688\u0627"),
    C("AU", "AUD", "Australia", "\u0911\u0938\u094d\u091f\u094d\u0930\u0947\u0932\u093f\u092f\u093e", "\u0622\u0633\u0679\u0631\u06cc\u0644\u06cc\u0627"),
    C("NZ", "NZD", "New Zealand", "\u0928\u094d\u092f\u0942\u091c\u093c\u0940\u0932\u0948\u0902\u0921", "\u0646\u06cc\u0648\u0632\u06cc \u0644\u06cc\u0646\u0688"),
    C("DE", "EUR", "Germany", "\u091c\u0930\u094d\u092e\u0928\u0940", "\u062c\u0631\u0645\u0646\u06cc", "Alemanya"),
    C("FR", "EUR", "France", "\u092b\u094d\u0930\u093e\u0902\u0938", "\u0641\u0631\u0627\u0646\u0633", "Pransya"),
    C("IT", "EUR", "Italy", "\u0907\u091f\u0932\u0940", "\u0627\u0679\u0644\u06cc"),
    C("ES", "EUR", "Spain", "\u0938\u094d\u092a\u0947\u0928", "\u0627\u0633\u067e\u06cc\u0646", "Espanya"),
    C("NL", "EUR", "Netherlands", "\u0928\u0940\u0926\u0930\u0932\u0948\u0902\u0921", "\u0646\u06cc\u062f\u0631\u0644\u06cc\u0646\u0688\u0632"),
    C("IE", "EUR", "Ireland", "\u0906\u092f\u0930\u0932\u0948\u0902\u0921", "\u0622\u0626\u0631\u0644\u06cc\u0646\u0688"),
    C("PL", "PLN", "Poland", "\u092a\u094b\u0932\u0948\u0902\u0921", "\u067e\u0648\u0644\u06cc\u0646\u0688"),
    C("RO", "RON", "Romania", "\u0930\u094b\u092e\u093e\u0928\u093f\u092f\u093e", "\u0631\u0648\u0645\u0627\u0646\u06cc\u06c1"),
    C("RU", "RUB", "Russia", "\u0930\u0942\u0938", "\u0631\u0648\u0633", "Rusya"),
    C("UA", "UAH", "Ukraine", "\u092f\u0942\u0915\u094d\u0930\u0947\u0928", "\u06cc\u0648\u06a9\u0631\u06cc\u0646"),
    C("GE", "GEL", "Georgia", "\u091c\u0949\u0930\u094d\u091c\u093f\u092f\u093e", "\u062c\u0627\u0631\u062c\u06cc\u0627"),
    C("AM", "AMD", "Armenia", "\u0906\u0930\u094d\u092e\u0947\u0928\u093f\u092f\u093e", "\u0622\u0631\u0645\u06cc\u0646\u06cc\u0627"),
    C("AZ", "AZN", "Azerbaijan", "\u0905\u091c\u093c\u0930\u092c\u0948\u091c\u093e\u0928", "\u0622\u0630\u0631\u0628\u0627\u0626\u06cc\u062c\u0627\u0646"),
    C("KZ", "KZT", "Kazakhstan", "\u0915\u091c\u093c\u093e\u0916\u0938\u094d\u0924\u093e\u0928", "\u0642\u0627\u0632\u0642\u0633\u062a\u0627\u0646"),
    C("UZ", "UZS", "Uzbekistan", "\u0909\u091c\u093c\u094d\u092c\u0947\u0915\u093f\u0938\u094d\u0924\u093e\u0928", "\u0627\u0632\u0628\u06a9\u0633\u062a\u0627\u0646"),
    C("BR", "BRL", "Brazil", "\u092c\u094d\u0930\u093e\u091c\u093c\u0940\u0932", "\u0628\u0631\u0627\u0632\u06cc\u0644", "Brasil"),
    C("MX", "MXN", "Mexico", "\u092e\u0947\u0915\u094d\u0938\u093f\u0915\u094b", "\u0645\u06cc\u06a9\u0633\u06cc\u06a9\u0648"),
    # More countries (English names; add translations the same way as above)
    C("SA", "SAR", "Saudi Arabia", "\u0938\u090a\u0926\u0940 \u0905\u0930\u092c", "\u0633\u0639\u0648\u062f\u06cc \u0639\u0631\u0628"),
    C("KW", "KWD", "Kuwait", "\u0915\u0941\u0935\u0948\u0924", "\u06a9\u0648\u06cc\u062a"),
    C("OM", "OMR", "Oman", "\u0913\u092e\u093e\u0928", "\u0639\u0645\u0627\u0646"),
    C("BH", "BHD", "Bahrain", "\u092c\u0939\u0930\u0940\u0928", "\u0628\u062d\u0631\u06cc\u0646"),
    C("QA", "QAR", "Qatar", "\u0915\u093c\u0924\u0930", "\u0642\u0637\u0631"),
    C("DZ", "DZD", "Algeria"),
    C("RW", "RWF", "Rwanda"),
    C("ZM", "ZMW", "Zambia"),
    C("MZ", "MZN", "Mozambique"),
    C("AO", "AOA", "Angola"),
    C("CI", "XOF", "Ivory Coast"),
    C("MG", "MGA", "Madagascar"),
    C("MU", "MUR", "Mauritius"),
    C("BW", "BWP", "Botswana"),
    C("NA", "NAD", "Namibia"),
    C("KH", "KHR", "Cambodia"),
    C("LA", "LAK", "Laos"),
    C("MV", "MVR", "Maldives", "\u092e\u093e\u0932\u0926\u0940\u0935", "\u0645\u0627\u0644\u062f\u06cc\u067e"),
    C("BT", "BTN", "Bhutan"),
    C("MN", "MNT", "Mongolia"),
    C("TW", "TWD", "Taiwan"),
    C("HK", "HKD", "Hong Kong"),
    C("BN", "BND", "Brunei"),
    C("SE", "SEK", "Sweden"),
    C("NO", "NOK", "Norway"),
    C("DK", "DKK", "Denmark"),
    C("CH", "CHF", "Switzerland"),
    C("CZ", "CZK", "Czechia"),
    C("HU", "HUF", "Hungary"),
    C("BG", "BGN", "Bulgaria"),
    C("RS", "RSD", "Serbia"),
    C("MD", "MDL", "Moldova"),
    C("KG", "KGS", "Kyrgyzstan"),
    C("TJ", "TJS", "Tajikistan"),
    C("AR", "ARS", "Argentina"),
    C("CL", "CLP", "Chile"),
    C("CO", "COP", "Colombia"),
    C("PE", "PEN", "Peru"),
    C("JM", "JMD", "Jamaica"),
    C("PT", "EUR", "Portugal"),
    C("GR", "EUR", "Greece"),
    C("BE", "EUR", "Belgium"),
    C("AT", "EUR", "Austria"),
    C("FI", "EUR", "Finland"),
])

# Top corridors first, then the rest A to Z.
COUNTRIES = {k: _countries[k] for k in TOP}
for _k in sorted((k for k in _countries if k not in TOP), key=lambda k: _countries[k]["name"]["en"]):
    COUNTRIES[_k] = _countries[_k]

AR_COUNTRY_NAMES = {'IN': 'الهند', 'PK': 'باكستان', 'PH': 'الفلبين', 'BD': 'بنغلاديش', 'EG': 'مصر', 'LK': 'سريلانكا', 'NP': 'نيبال', 'ID': 'إندونيسيا', 'JO': 'الأردن', 'MA': 'المغرب', 'TN': 'تونس', 'IQ': 'العراق', 'KE': 'كينيا', 'NG': 'نيجيريا', 'GH': 'غانا', 'UG': 'أوغندا', 'TZ': 'تنزانيا', 'ET': 'إثيوبيا', 'SN': 'السنغال', 'CM': 'الكاميرون', 'ZA': 'جنوب أفريقيا', 'TR': 'تركيا', 'CN': 'الصين', 'MY': 'ماليزيا', 'TH': 'تايلاند', 'VN': 'فيتنام', 'SG': 'سنغافورة', 'KR': 'كوريا الجنوبية', 'JP': 'اليابان', 'GB': 'المملكة المتحدة', 'US': 'الولايات المتحدة', 'CA': 'كندا', 'AU': 'أستراليا', 'NZ': 'نيوزيلندا', 'DE': 'ألمانيا', 'FR': 'فرنسا', 'IT': 'إيطاليا', 'ES': 'إسبانيا', 'NL': 'هولندا', 'IE': 'أيرلندا', 'PL': 'بولندا', 'RO': 'رومانيا', 'RU': 'روسيا', 'UA': 'أوكرانيا', 'GE': 'جورجيا', 'AM': 'أرمينيا', 'AZ': 'أذربيجان', 'KZ': 'كازاخستان', 'UZ': 'أوزبكستان', 'BR': 'البرازيل', 'MX': 'المكسيك', 'SA': 'المملكة العربية السعودية', 'KW': 'الكويت', 'OM': 'عُمان', 'BH': 'البحرين', 'QA': 'قطر', 'DZ': 'الجزائر', 'RW': 'رواندا', 'ZM': 'زامبيا', 'MZ': 'موزمبيق', 'AO': 'أنغولا', 'CI': 'ساحل العاج', 'MG': 'مدغشقر', 'MU': 'موريشيوس', 'BW': 'بوتسوانا', 'NA': 'ناميبيا', 'KH': 'كمبوديا', 'LA': 'لاوس', 'MV': 'المالديف', 'BT': 'بوتان', 'MN': 'منغوليا', 'TW': 'تايوان', 'HK': 'هونغ كونغ', 'BN': 'بروناي', 'SE': 'السويد', 'NO': 'النرويج', 'DK': 'الدنمارك', 'CH': 'سويسرا', 'CZ': 'التشيك', 'HU': 'المجر', 'BG': 'بلغاريا', 'RS': 'صربيا', 'MD': 'مولدوفا', 'KG': 'قيرغيزستان', 'TJ': 'طاجيكستان', 'AR': 'الأرجنتين', 'CL': 'تشيلي', 'CO': 'كولومبيا', 'PE': 'بيرو', 'JM': 'جامايكا', 'PT': 'البرتغال', 'GR': 'اليونان', 'BE': 'بلجيكا'}
for _cc, _arabic_name in AR_COUNTRY_NAMES.items():
    if _cc in COUNTRIES:
        COUNTRIES[_cc]["name"]["ar"] = _arabic_name

# Rough numbers, only used if BOTH live sources fail, for the main corridors.
FALLBACK_RATES = {"INR": 24.0, "PKR": 76.0, "PHP": 16.0, "BDT": 33.0,
                  "EGP": 13.5, "LKR": 82.0, "NPR": 38.0}

# Mobile wallets people can usually receive in (a hint only, confirm in the app).
WALLETS = {
    "PH": "GCash, Maya", "BD": "bKash, Nagad", "PK": "JazzCash, Easypaisa",
    "EG": "Vodafone Cash", "NP": "eSewa, Khalti", "KE": "M-Pesa",
    "UG": "MTN MoMo, Airtel Money", "TZ": "M-Pesa, Tigo Pesa", "GH": "MTN MoMo",
    "NG": "OPay, PalmPay", "SN": "Orange Money, Wave", "CM": "Orange Money, MTN MoMo",
    "CI": "Orange Money, MTN MoMo", "RW": "MTN MoMo", "ZM": "MTN MoMo, Airtel Money",
    "MZ": "M-Pesa", "KH": "Wing", "IN": "UPI", "ET": "telebirr", "ID": "GoPay, DANA",
    "TH": "PromptPay", "VN": "MoMo", "MA": "Orange Money",
}

# --- PROVIDERS -------------------------------------------------------------
#   pay    : how YOU pay -> {method: fee}  (fee = number, or list of
#            (limit, fee) steps: the first step where amount < limit applies)
#   margin : estimated % worse than the mid-market rate
#   recv   : how the FAMILY can receive (bank / cash / wallet)
#   where  : "ALL" or a list of country codes
CORE = ["IN", "PK", "PH", "BD", "EG", "LK", "NP"]
LULU_FEE = [(1000, 19.50), (INF, 26.50)]

PROVIDERS = {
    "Al Ansari Exchange": {"pay": {"cash": 19.50, "bank": 10.50}, "margin": 1.0,
                           "recv": ["bank", "cash"], "where": CORE},
    "LuLu Exchange": {"pay": {"cash": LULU_FEE, "app": LULU_FEE}, "margin": 1.0,
                      "recv": ["bank", "cash", "wallet"], "where": "ALL"},
    "Lari Exchange": {"pay": {"cash": 19.50, "bank": 10.50}, "margin": 1.0,
                      "recv": ["bank", "cash"], "where": CORE},
    "Al Fardan Exchange": {"pay": {"cash": 19.50, "bank": 18.0}, "margin": 1.5,
                           "recv": ["bank", "cash"], "where": "ALL"},
    "GCC Exchange": {"pay": {"cash": 15.75}, "margin": 1.0,
                     "recv": ["bank", "cash"], "where": CORE},
    "MoneyGram": {"pay": {"cash": 15.75}, "margin": 1.0,
                  "recv": ["bank", "cash", "wallet"], "where": "ALL"},
    "Western Union": {"pay": {"cash": 19.50, "bank": 7.88}, "margin": 1.5,
                      "recv": ["bank", "cash", "wallet"], "where": "ALL"},
    "Remitly": {"pay": {"debit": 5.0, "credit": 19.70}, "margin": 0.8,
                "recv": ["bank", "cash", "wallet"],
                "where": ["IN", "PK", "PH", "BD", "EG", "NP"]},
    "TapTap Send": {"pay": {"bank": 0.0, "debit": 0.0}, "margin": 1.0,
                    "recv": ["bank", "wallet"],
                    "where": ["BD", "PK", "IN", "PH", "NP", "EG", "KE", "NG", "GH",
                              "UG", "TZ", "SN", "CM", "MA"]},
    "Careem Pay": {"pay": {"app": 20.0}, "margin": 1.0,
                   "recv": ["bank", "wallet"], "where": ["PH", "IN"]},
    "Emirates NBD DirectRemit": {"pay": {"bank": 0.0}, "margin": 1.1,
                                 "recv": ["bank"], "where": ["IN", "PK", "PH", "LK", "EG"]},
}

# Fees that differ for one country: (provider, pay or None for all, country) -> fee
FEE_OVERRIDES = {
    ("Al Ansari Exchange", "cash", "PK"): [(740, 21.0), (INF, 0.0)],
    ("LuLu Exchange", None, "PH"): 21.0,
    ("Careem Pay", "app", "PH"): [(400, 20.0), (INF, 15.0)],
    ("Careem Pay", "app", "IN"): [(1000, 5.0), (INF, 0.0)],
}

# REAL numbers: (provider, pay) -> (fee AED, margin %, source)
VERIFIED = {
    "IN": {
        ("Emirates NBD DirectRemit", "bank"): (0.0, 1.11, WB25),
        ("Remitly", "debit"): (5.0, 0.36, WB25),
        ("Remitly", "credit"): (19.70, 0.36, WB25),
        ("Western Union", "bank"): (7.88, 0.52, WB25),
        ("Western Union", "cash"): (19.50, 0.62, WB25),
        ("Lari Exchange", "bank"): (10.50, 0.20, WB25),
        ("Lari Exchange", "cash"): (19.50, 0.20, WB25),
        ("Al Ansari Exchange", "bank"): (10.50, 0.40, WB25),
        ("Al Ansari Exchange", "cash"): (19.50, 0.40, WB25),
        ("MoneyGram", "cash"): (15.75, 0.34, WB25),
        ("GCC Exchange", "cash"): (15.75, 0.37, WB25),
        ("Al Fardan Exchange", "cash"): (19.50, 0.56, WB25),
        ("Al Fardan Exchange", "bank"): (19.50, 0.56, WB25),
    },
    "BD": {   # negative margins in the data were set to 0
        ("MoneyGram", "cash"): (15.75, 0.0, WB24),
        ("GCC Exchange", "cash"): (15.75, 0.0, WB24),
        ("Western Union", "bank"): (7.88, 2.00, WB24),
        ("Western Union", "cash"): (19.50, 2.00, WB24),
        ("Al Fardan Exchange", "cash"): (18.0, 1.55, WB24),
        ("Al Fardan Exchange", "bank"): (18.0, 1.55, WB24),
        ("Al Ansari Exchange", "cash"): (19.50, 1.97, WB24),
        ("Lari Exchange", "cash"): (19.50, 2.00, WB24),
    },
}

PAY_KEYS = ["cash", "bank", "debit", "credit", "app"]
RECV_KEYS = ["bank", "cash", "wallet"]

# ===========================================================================
# 3. EXCHANGE RATES  (two free sources, about one update per day)
# ===========================================================================
_cache = {"time": 0, "rates": None, "updated": "", "failed": 0}


def fetch_json(url):
    req = urllib.request.Request(url, headers={"User-Agent": "SendRadar/1.0"})
    with urllib.request.urlopen(req, timeout=6) as r:
        return json.load(r)


def load_rates():
    """Try source 1, then source 2. Returns (rates by currency code, date text)."""
    try:
        d = fetch_json("https://open.er-api.com/v6/latest/AED")
        if d.get("result") == "success":
            rates = {k.upper(): float(v) for k, v in d["rates"].items()
                     if isinstance(v, (int, float)) and v > 0}
            return rates, str(d.get("time_last_update_utc", ""))[:16]
    except Exception:
        pass
    try:
        d = fetch_json("https://cdn.jsdelivr.net/npm/@fawazahmed0/currency-api@latest/v1/currencies/aed.json")
        rates = {k.upper(): float(v) for k, v in d["aed"].items()
                 if isinstance(v, (int, float)) and v > 0}
        return rates, str(d.get("date", ""))
    except Exception:
        pass
    return None, ""


def get_rates():
    """Return (rates, is_live, updated_text). Cached 1 hour; after a failure waits 60 s."""
    now = time.time()
    if _cache["rates"] and now - _cache["time"] < 3600:
        return _cache["rates"], True, _cache["updated"]
    if now - _cache["failed"] >= 60:
        rates, updated = load_rates()
        if rates:
            _cache.update(time=now, rates=rates, updated=updated)
            return rates, True, updated
        _cache["failed"] = now
    return dict(FALLBACK_RATES), False, ""


def fee_for(fee, amount):
    """A fee is a number, or a list of (limit, fee): first step with amount < limit."""
    if isinstance(fee, (int, float)):
        return float(fee)
    for limit, value in fee:
        if amount < limit:
            return value
    return fee[-1][1]


def make_link(name, amount, country, cur, pay):
    overrides = affiliate_overrides() if "affiliate_overrides" in globals() else {}
    base = overrides.get(name) or overrides.get(name.lower()) or LINKS.get(name) or SITES.get(name) or "#"
    for k, v in (("{amount}", str(int(amount))), ("{cc}", country), ("{cur}", cur), ("{pay}", pay)):
        base = base.replace(k, v)
    return base


def build_rows(amount, country, mid, cur, pay_filter, recv_filter):
    rows = []
    verified = VERIFIED.get(country, {})
    for name, p in PROVIDERS.items():
        if p["where"] != "ALL" and country not in p["where"]:
            continue
        recv = [m for m in p["recv"] if m != "wallet" or country in WALLETS]
        if recv_filter != "all" and recv_filter not in recv:
            continue
        for pay, base_fee in p["pay"].items():
            if pay_filter != "all" and pay != pay_filter:
                continue
            if (name, pay) in verified:
                fee_spec, margin, src = verified[(name, pay)]
            else:
                fee_spec = FEE_OVERRIDES.get((name, pay, country),
                           FEE_OVERRIDES.get((name, None, country), base_fee))
                margin, src = p["margin"], EST
            fee = fee_for(fee_spec, amount)
            rate = mid * (1 - margin / 100)
            rows.append({
                "name": name, "pay": pay, "recv": recv, "fee_aed": fee, "rate": rate,
                "received": max(amount - fee, 0) * rate, "src": src, "est": src == EST,
                "link": make_link(name, amount, country, cur, pay),
            })
    rows.sort(key=lambda r: (r["name"].lower() in sponsored_keys() if "sponsored_keys" in globals() else False, r["received"]), reverse=True)
    diff = rows[0]["received"] - rows[-1]["received"] if rows else 0
    return rows, diff


# ===========================================================================
# 4. USERS: sign in with email or phone (one-time code)
# ===========================================================================
def db():
    conn = sqlite3.connect(DB_PATH, timeout=10)
    conn.row_factory = sqlite3.Row
    return conn


def q(sql, args=(), fetch=None):
    with closing(db()) as c:
        with c:
            cur = c.execute(sql, args)
            if fetch == "one":
                return cur.fetchone()
            if fetch == "all":
                return cur.fetchall()
            return cur.lastrowid


def init_db():
    with closing(db()) as c:
        with c:
            c.executescript("""
            CREATE TABLE IF NOT EXISTS users(
              id INTEGER PRIMARY KEY AUTOINCREMENT,
              email TEXT UNIQUE, phone TEXT UNIQUE,
              created INTEGER NOT NULL, prefs TEXT NOT NULL DEFAULT '{}');
            CREATE TABLE IF NOT EXISTS codes(
              id INTEGER PRIMARY KEY AUTOINCREMENT,
              ident TEXT NOT NULL, code_hash TEXT NOT NULL,
              expires INTEGER NOT NULL, attempts INTEGER NOT NULL DEFAULT 0,
              used INTEGER NOT NULL DEFAULT 0);
            CREATE TABLE IF NOT EXISTS hits(key TEXT NOT NULL, ts INTEGER NOT NULL);
            CREATE INDEX IF NOT EXISTS hits_key ON hits(key, ts);
            CREATE TABLE IF NOT EXISTS rate_alerts(
              id INTEGER PRIMARY KEY AUTOINCREMENT, email TEXT NOT NULL,
              country TEXT NOT NULL, target REAL NOT NULL, created INTEGER NOT NULL,
              active INTEGER NOT NULL DEFAULT 1, sent INTEGER NOT NULL DEFAULT 0);
            CREATE TABLE IF NOT EXISTS rate_history(
              id INTEGER PRIMARY KEY AUTOINCREMENT, country TEXT NOT NULL,
              rate REAL NOT NULL, captured INTEGER NOT NULL,
              UNIQUE(country, captured));
            CREATE TABLE IF NOT EXISTS saved_corridors(
              id INTEGER PRIMARY KEY AUTOINCREMENT, user_id INTEGER NOT NULL,
              country TEXT NOT NULL, label TEXT NOT NULL, amount REAL NOT NULL DEFAULT 1000,
              created INTEGER NOT NULL, FOREIGN KEY(user_id) REFERENCES users(id));
            CREATE TABLE IF NOT EXISTS push_subscriptions(
              id INTEGER PRIMARY KEY AUTOINCREMENT, endpoint TEXT UNIQUE NOT NULL,
              subscription TEXT NOT NULL, created INTEGER NOT NULL);
            """)


init_db()


def allow(key, limit, window):
    """Rate limit: True if this key has done fewer than limit things in window seconds."""
    now = int(time.time())
    q("DELETE FROM hits WHERE ts < ?", (now - 86400,))
    n = q("SELECT COUNT(*) AS n FROM hits WHERE key=? AND ts>?", (key, now - window), "one")["n"]
    if n >= limit:
        return False
    q("INSERT INTO hits(key, ts) VALUES (?,?)", (key, now))
    return True


EMAIL_RE = re.compile(r"^[^@\s]{1,64}@[^@\s]+\.[^@\s]{2,}$")


def normalize_ident(raw):
    """Return ('email'|'phone', cleaned) or (None, None)."""
    raw = (raw or "").strip()
    if "@" in raw:
        e = raw.lower()
        if len(e) <= 254 and EMAIL_RE.match(e):
            return "email", e
        return None, None
    p = re.sub(r"[\s\-().]", "", raw)
    if p.startswith("00"):
        p = "+" + p[2:]
    if re.fullmatch(r"05\d{8}", p):          # UAE mobile written locally
        p = "+971" + p[1:]
    if re.fullmatch(r"\+[1-9]\d{7,14}", p):
        return "phone", p
    return None, None


def hash_code(ident, code):
    return hmac.new(app.secret_key.encode(), f"{ident}:{code}".encode(), hashlib.sha256).hexdigest()


def smtp_ready():
    return all(os.environ.get(k) for k in ("SMTP_HOST", "SMTP_USER", "SMTP_PASS", "SMTP_FROM"))


def twilio_ready():
    return all(os.environ.get(k) for k in ("TWILIO_SID", "TWILIO_TOKEN", "TWILIO_FROM"))


def api_email_ready():
    return bool(os.environ.get("EMAIL_FROM") and
                (os.environ.get("BREVO_API_KEY") or os.environ.get("RESEND_API_KEY")))


def email_ready():
    return api_email_ready() or smtp_ready()


def post_json(url, payload, headers):
    req = urllib.request.Request(url, data=json.dumps(payload).encode(), method="POST")
    req.add_header("Content-Type", "application/json")
    for k, v in headers.items():
        req.add_header(k, v)
    urllib.request.urlopen(req, timeout=15).read()


def send_email_api(to, code):
    """Email over https (port 443), so it also works where SMTP ports are blocked."""
    sender = os.environ["EMAIL_FROM"]
    subject = f"{APP_NAME} sign-in code: {code}"
    text = (f"Your {APP_NAME} sign-in code is {code}.\n"
            "It works for 10 minutes. If you did not ask for it, ignore this message.")
    try:
        if os.environ.get("BREVO_API_KEY"):
            post_json("https://api.brevo.com/v3/smtp/email",
                      {"sender": {"name": APP_NAME, "email": sender}, "to": [{"email": to}],
                       "subject": subject, "textContent": text},
                      {"api-key": os.environ["BREVO_API_KEY"], "accept": "application/json"})
        else:
            post_json("https://api.resend.com/emails",
                      {"from": f"{APP_NAME} <{sender}>", "to": [to], "subject": subject, "text": text},
                      {"Authorization": "Bearer " + os.environ["RESEND_API_KEY"]})
        return True
    except Exception as e:
        print("[email api error]", type(e).__name__, flush=True)
        return False


def send_email(to, code):
    if api_email_ready():
        return send_email_api(to, code)
    msg = EmailMessage()
    msg["Subject"] = f"{APP_NAME} sign-in code: {code}"
    msg["From"] = os.environ["SMTP_FROM"]
    msg["To"] = to
    msg.set_content(f"Your {APP_NAME} sign-in code is {code}.\n"
                    "It works for 10 minutes. If you did not ask for it, ignore this message.")
    host, port = os.environ["SMTP_HOST"], int(os.environ.get("SMTP_PORT", "587"))
    ctx = ssl.create_default_context()
    try:
        if port == 465:
            with smtplib.SMTP_SSL(host, port, context=ctx, timeout=15) as s:
                s.login(os.environ["SMTP_USER"], os.environ["SMTP_PASS"])
                s.send_message(msg)
        else:
            with smtplib.SMTP(host, port, timeout=15) as s:
                s.starttls(context=ctx)
                s.login(os.environ["SMTP_USER"], os.environ["SMTP_PASS"])
                s.send_message(msg)
        return True
    except Exception as e:
        print("[email error]", type(e).__name__, flush=True)
        return False


def send_sms(to, code):
    sid, token = os.environ["TWILIO_SID"], os.environ["TWILIO_TOKEN"]
    url = f"https://api.twilio.com/2010-04-01/Accounts/{sid}/Messages.json"
    body = urllib.parse.urlencode({
        "To": to, "From": os.environ["TWILIO_FROM"],
        "Body": f"{APP_NAME} code: {code}. Valid for 10 minutes."}).encode()
    req = urllib.request.Request(url, data=body)
    req.add_header("Authorization", "Basic " + base64.b64encode(f"{sid}:{token}".encode()).decode())
    try:
        urllib.request.urlopen(req, timeout=15).read()
        return True
    except Exception as e:
        print("[sms error]", type(e).__name__, flush=True)
        return False


def deliver(kind, ident, code):
    """Returns 'sent', 'dev', 'failed' or 'unavailable'."""
    ready = email_ready() if kind == "email" else twilio_ready()
    if ready:
        ok = send_email(ident, code) if kind == "email" else send_sms(ident, code)
        return "sent" if ok else "failed"
    if DEV_CODES:
        print(f"\n[TEST MODE] sign-in code for {ident}: {code}\n", flush=True)
        return "dev"
    return "unavailable"


def csrf_token():
    if "csrf" not in session:
        session["csrf"] = secrets.token_hex(16)
    return session["csrf"]


def check_csrf():
    if not hmac.compare_digest(request.form.get("csrf", ""), session.get("csrf", "")):
        abort(400)


app.jinja_env.globals["csrf"] = csrf_token


def current_user():
    if "user" in g:
        return g.user
    g.user = None
    uid = session.get("uid")
    if uid:
        row = q("SELECT * FROM users WHERE id=?", (uid,), "one")
        if row:
            g.user = row
        else:
            session.pop("uid", None)
    return g.user


def user_prefs():
    u = current_user()
    if not u:
        return {}
    try:
        return json.loads(u["prefs"])
    except ValueError:
        return {}


def get_or_create_user(kind, ident):
    col = "email" if kind == "email" else "phone"      # fixed names only
    row = q(f"SELECT id FROM users WHERE {col}=?", (ident,), "one")
    if row:
        return row["id"]
    return q(f"INSERT INTO users({col}, created) VALUES (?,?)", (ident, int(time.time())))


def client_ip():
    return request.remote_addr or "unknown"


# ===========================================================================
# 5. WORDS ON THE PAGES
# ===========================================================================
T = {
    "en": {"title": "Send money from Dubai: who gives you the most?",
           "amount": "Amount to send (AED)", "country": "Send to",
           "pay": "How will you pay?", "recv": "How will they receive?",
           "any": "Any", "go": "Compare",
           "best": "Best today", "fee": "Fee", "rate": "Rate",
           "more": "more than the worst option", "send": "Send with",
           "choose": "At checkout choose", "receives": "They can receive by",
           "mid": "Mid-market rate", "est": "Estimate", "src": "Source",
           "updated": "Fee data updated", "none": "No provider matches these choices. Try 'Any'.",
           "norate": "Exchange rate not available for this country right now. Try again later.",
           "sample": "Live rates unavailable. Showing sample rates.",
           "note": "Rates and fees are estimates and change often. Check the provider before sending. "
                   "We may earn a commission if you sign up through our links.",
           "pm": {"cash": "Cash at branch", "bank": "Bank transfer", "debit": "Debit card",
                  "credit": "Credit card", "app": "App / wallet"},
           "rm": {"bank": "Bank deposit", "cash": "Cash pickup", "wallet": "Mobile wallet"}},
    "hi": {"title": "\u0926\u0941\u092c\u0908 \u0938\u0947 \u092a\u0948\u0938\u0947 \u092d\u0947\u091c\u0947\u0902: \u0938\u092c\u0938\u0947 \u091c\u093c\u094d\u092f\u093e\u0926\u093e \u0915\u094c\u0928 \u0926\u0947\u0924\u093e \u0939\u0948?",
           "amount": "\u092d\u0947\u091c\u0928\u0947 \u0915\u0940 \u0930\u0915\u092e (AED)", "country": "\u0915\u0939\u093e\u0901 \u092d\u0947\u091c\u0928\u093e \u0939\u0948",
           "pay": "\u0906\u092a \u0915\u0948\u0938\u0947 \u092d\u0941\u0917\u0924\u093e\u0928 \u0915\u0930\u0947\u0902\u0917\u0947?", "recv": "\u0909\u0928\u094d\u0939\u0947\u0902 \u0915\u0948\u0938\u0947 \u092e\u093f\u0932\u0947\u0917\u093e?",
           "any": "\u0938\u092d\u0940", "go": "\u0924\u0941\u0932\u0928\u093e \u0915\u0930\u0947\u0902",
           "best": "\u0906\u091c \u0938\u092c\u0938\u0947 \u0905\u091a\u094d\u091b\u093e", "fee": "\u092b\u0940\u0938", "rate": "\u0930\u0947\u091f",
           "more": "\u0938\u092c\u0938\u0947 \u0916\u0930\u093e\u092c \u0935\u093f\u0915\u0932\u094d\u092a \u0938\u0947 \u091c\u093c\u094d\u092f\u093e\u0926\u093e", "send": "\u0907\u0938\u0938\u0947 \u092d\u0947\u091c\u0947\u0902",
           "choose": "\u091a\u0947\u0915\u0906\u0909\u091f \u092a\u0930 \u091a\u0941\u0928\u0947\u0902", "receives": "\u0909\u0928\u094d\u0939\u0947\u0902 \u0907\u0938 \u0924\u0930\u0939 \u092e\u093f\u0932 \u0938\u0915\u0924\u093e \u0939\u0948",
           "mid": "\u092e\u093f\u0921-\u092e\u093e\u0930\u094d\u0915\u0947\u091f \u0930\u0947\u091f", "est": "\u0905\u0928\u0941\u092e\u093e\u0928", "src": "\u0938\u094d\u0930\u094b\u0924",
           "updated": "\u092b\u0940\u0938 \u0921\u0947\u091f\u093e \u0905\u092a\u0921\u0947\u091f", "none": "\u0907\u0928 \u091a\u0941\u0928\u093e\u0935\u094b\u0902 \u0938\u0947 \u0915\u094b\u0908 \u092a\u094d\u0930\u094b\u0935\u093e\u0907\u0921\u0930 \u0928\u0939\u0940\u0902 \u092e\u093f\u0932\u093e\u0964 '\u0938\u092d\u0940' \u091a\u0941\u0928\u0947\u0902\u0964",
           "norate": "\u0907\u0938 \u0926\u0947\u0936 \u0915\u093e \u0930\u0947\u091f \u0905\u092d\u0940 \u0909\u092a\u0932\u092c\u094d\u0927 \u0928\u0939\u0940\u0902 \u0939\u0948\u0964 \u092c\u093e\u0926 \u092e\u0947\u0902 \u0915\u094b\u0936\u093f\u0936 \u0915\u0930\u0947\u0902\u0964",
           "sample": "\u0932\u093e\u0907\u0935 \u0930\u0947\u091f \u0909\u092a\u0932\u092c\u094d\u0927 \u0928\u0939\u0940\u0902\u0964 \u0938\u0948\u0902\u092a\u0932 \u0930\u0947\u091f \u0926\u093f\u0916\u093e\u090f \u091c\u093e \u0930\u0939\u0947 \u0939\u0948\u0902\u0964",
           "note": "\u0930\u0947\u091f \u0914\u0930 \u092b\u0940\u0938 \u0905\u0928\u0941\u092e\u093e\u0928\u093f\u0924 \u0939\u0948\u0902 \u0914\u0930 \u092c\u0926\u0932\u0924\u0947 \u0930\u0939\u0924\u0947 \u0939\u0948\u0902\u0964 \u092d\u0947\u091c\u0928\u0947 \u0938\u0947 \u092a\u0939\u0932\u0947 \u092a\u094d\u0930\u094b\u0935\u093e\u0907\u0921\u0930 \u0938\u0947 \u091c\u093e\u0901\u091a \u0932\u0947\u0902\u0964 "
                   "\u0939\u092e\u093e\u0930\u0947 \u0932\u093f\u0902\u0915 \u0938\u0947 \u0938\u093e\u0907\u0928 \u0905\u092a \u0915\u0930\u0928\u0947 \u092a\u0930 \u0939\u092e\u0947\u0902 \u0915\u092e\u0940\u0936\u0928 \u092e\u093f\u0932 \u0938\u0915\u0924\u093e \u0939\u0948\u0964",
           "pm": {"cash": "\u092c\u094d\u0930\u093e\u0902\u091a \u092e\u0947\u0902 \u0915\u0948\u0936", "bank": "\u092c\u0948\u0902\u0915 \u091f\u094d\u0930\u093e\u0902\u0938\u092b\u0930", "debit": "\u0921\u0947\u092c\u093f\u091f \u0915\u093e\u0930\u094d\u0921",
                  "credit": "\u0915\u094d\u0930\u0947\u0921\u093f\u091f \u0915\u093e\u0930\u094d\u0921", "app": "\u0910\u092a / \u0935\u0949\u0932\u0947\u091f"},
           "rm": {"bank": "\u092c\u0948\u0902\u0915 \u0916\u093e\u0924\u0947 \u092e\u0947\u0902", "cash": "\u0915\u0948\u0936 \u092a\u093f\u0915\u0905\u092a", "wallet": "\u092e\u094b\u092c\u093e\u0907\u0932 \u0935\u0949\u0932\u0947\u091f"}},
    "ur": {"title": "\u062f\u0628\u0626\u06cc \u0633\u06d2 \u067e\u06cc\u0633\u06d2 \u0628\u06be\u06cc\u062c\u06cc\u06ba: \u0633\u0628 \u0633\u06d2 \u0632\u06cc\u0627\u062f\u06c1 \u06a9\u0648\u0646 \u062f\u06cc\u062a\u0627 \u06c1\u06d2\u061f",
           "amount": "\u0628\u06be\u06cc\u062c\u0646\u06d2 \u06a9\u06cc \u0631\u0642\u0645 (AED)", "country": "\u06a9\u06c1\u0627\u06ba \u0628\u06be\u06cc\u062c\u0646\u0627 \u06c1\u06d2",
           "pay": "\u0622\u067e \u06a9\u06cc\u0633\u06d2 \u0627\u062f\u0627\u0626\u06cc\u06af\u06cc \u06a9\u0631\u06cc\u06ba \u06af\u06d2\u061f", "recv": "\u0627\u0646\u06c1\u06cc\u06ba \u06a9\u06cc\u0633\u06d2 \u0645\u0644\u06d2 \u06af\u0627\u061f",
           "any": "\u0633\u0628", "go": "\u0645\u0648\u0627\u0632\u0646\u06c1 \u06a9\u0631\u06cc\u06ba",
           "best": "\u0622\u062c \u06a9\u0627 \u0628\u06c1\u062a\u0631\u06cc\u0646", "fee": "\u0641\u06cc\u0633", "rate": "\u0631\u06cc\u0679",
           "more": "\u0628\u062f\u062a\u0631\u06cc\u0646 \u0622\u067e\u0634\u0646 \u0633\u06d2 \u0632\u06cc\u0627\u062f\u06c1", "send": "\u0627\u0633 \u0633\u06d2 \u0628\u06be\u06cc\u062c\u06cc\u06ba",
           "choose": "\u0686\u06cc\u06a9 \u0622\u0624\u0679 \u067e\u0631 \u0645\u0646\u062a\u062e\u0628 \u06a9\u0631\u06cc\u06ba", "receives": "\u0627\u0646\u06c1\u06cc\u06ba \u0627\u0633 \u0637\u0631\u062d \u0645\u0644 \u0633\u06a9\u062a\u0627 \u06c1\u06d2",
           "mid": "\u0645\u0688 \u0645\u0627\u0631\u06a9\u06cc\u0679 \u0631\u06cc\u0679", "est": "\u0627\u0646\u062f\u0627\u0632\u06c1", "src": "\u0645\u0627\u062e\u0630",
           "updated": "\u0641\u06cc\u0633 \u0688\u06cc\u0679\u0627 \u0627\u067e \u0688\u06cc\u0679", "none": "\u0627\u0646 \u0627\u0646\u062a\u062e\u0627\u0628\u0627\u062a \u0633\u06d2 \u06a9\u0648\u0626\u06cc \u067e\u0631\u0648\u0627\u0626\u06cc\u0688\u0631 \u0646\u06c1\u06cc\u06ba \u0645\u0644\u0627\u06d4 '\u0633\u0628' \u0686\u0646\u06cc\u06ba\u06d4",
           "norate": "\u0627\u0633 \u0645\u0644\u06a9 \u06a9\u0627 \u0631\u06cc\u0679 \u0627\u0628\u06be\u06cc \u062f\u0633\u062a\u06cc\u0627\u0628 \u0646\u06c1\u06cc\u06ba\u06d4 \u0628\u0639\u062f \u0645\u06cc\u06ba \u06a9\u0648\u0634\u0634 \u06a9\u0631\u06cc\u06ba\u06d4",
           "sample": "\u0644\u0627\u0626\u06cc\u0648 \u0631\u06cc\u0679 \u062f\u0633\u062a\u06cc\u0627\u0628 \u0646\u06c1\u06cc\u06ba\u06d4 \u0646\u0645\u0648\u0646\u06c1 \u0631\u06cc\u0679 \u062f\u06a9\u06be\u0627\u0626\u06d2 \u062c\u0627 \u0631\u06c1\u06d2 \u06c1\u06cc\u06ba\u06d4",
           "note": "\u0631\u06cc\u0679 \u0627\u0648\u0631 \u0641\u06cc\u0633 \u0627\u0646\u062f\u0627\u0632\u06d2 \u06c1\u06cc\u06ba \u0627\u0648\u0631 \u0628\u062f\u0644\u062a\u06d2 \u0631\u06c1\u062a\u06d2 \u06c1\u06cc\u06ba\u06d4 \u0628\u06be\u06cc\u062c\u0646\u06d2 \u0633\u06d2 \u067e\u06c1\u0644\u06d2 \u067e\u0631\u0648\u0627\u0626\u06cc\u0688\u0631 \u0633\u06d2 \u062a\u0635\u062f\u06cc\u0642 \u06a9\u0631\u06cc\u06ba\u06d4 "
                   "\u06c1\u0645\u0627\u0631\u06d2 \u0644\u0646\u06a9 \u0633\u06d2 \u0633\u0627\u0626\u0646 \u0627\u067e \u067e\u0631 \u06c1\u0645\u06cc\u06ba \u06a9\u0645\u06cc\u0634\u0646 \u0645\u0644 \u0633\u06a9\u062a\u0627 \u06c1\u06d2\u06d4",
           "pm": {"cash": "\u0628\u0631\u0627\u0646\u0686 \u0645\u06cc\u06ba \u06a9\u06cc\u0634", "bank": "\u0628\u06cc\u0646\u06a9 \u0679\u0631\u0627\u0646\u0633\u0641\u0631", "debit": "\u0688\u06cc\u0628\u0679 \u06a9\u0627\u0631\u0688",
                  "credit": "\u06a9\u0631\u06cc\u0688\u0679 \u06a9\u0627\u0631\u0688", "app": "\u0627\u06cc\u067e / \u0648\u0627\u0644\u06cc\u0679"},
           "rm": {"bank": "\u0628\u06cc\u0646\u06a9 \u0627\u06a9\u0627\u0624\u0646\u0679 \u0645\u06cc\u06ba", "cash": "\u06a9\u06cc\u0634 \u067e\u06a9 \u0627\u067e", "wallet": "\u0645\u0648\u0628\u0627\u0626\u0644 \u0648\u0627\u0644\u06cc\u0679"}},
        "ar": {"title": "أرسل الأموال من دبي: من يمنحك أفضل قيمة؟",
           "amount": "المبلغ المراد إرساله (درهم إماراتي)", "country": "إلى أين تريد الإرسال؟",
           "pay": "كيف ستدفع؟", "recv": "كيف سيستلم المستفيد؟", "any": "الكل", "go": "قارن الأسعار",
           "best": "الأفضل اليوم", "fee": "الرسوم", "rate": "سعر الصرف", "more": "أكثر من الخيار الأقل قيمة",
           "send": "أرسل عبر", "choose": "اختر عند الدفع", "receives": "طرق الاستلام المتاحة",
           "mid": "سعر السوق المتوسط", "est": "تقديري", "src": "المصدر",
           "updated": "تاريخ تحديث بيانات الرسوم",
           "none": "لا يوجد مزود يطابق هذه الخيارات. جرّب اختيار الكل.",
           "norate": "سعر الصرف لهذه الدولة غير متاح حالياً. يرجى المحاولة لاحقاً.",
           "sample": "الأسعار المباشرة غير متاحة. يتم عرض أسعار تجريبية.",
           "note": "الأسعار والرسوم تقديرية وقد تتغير. تحقق من المزود قبل إرسال الأموال. قد نحصل على عمولة عند التسجيل عبر روابطنا.",
           "pm": {"cash": "نقداً من الفرع", "bank": "تحويل بنكي", "debit": "بطاقة خصم",
                  "credit": "بطاقة ائتمان", "app": "تطبيق / محفظة"},
           "rm": {"bank": "إيداع في حساب بنكي", "cash": "استلام نقدي", "wallet": "محفظة إلكترونية"}},
"tl": {"title": "Magpadala mula Dubai: sino ang pinakamalaki magbigay?",
           "amount": "Halagang ipapadala (AED)", "country": "Ipapadala sa",
           "pay": "Paano ka magbabayad?", "recv": "Paano nila tatanggapin?",
           "any": "Lahat", "go": "Ihambing",
           "best": "Pinakamahusay ngayon", "fee": "Bayad", "rate": "Rate",
           "more": "higit sa pinakamasamang opsyon", "send": "Magpadala gamit ang",
           "choose": "Sa checkout piliin ang", "receives": "Puwede nilang matanggap sa",
           "mid": "Mid-market rate", "est": "Tantiya", "src": "Pinagmulan",
           "updated": "Na-update ang data ng bayad", "none": "Walang provider na tumutugma. Piliin ang 'Lahat'.",
           "norate": "Walang rate para sa bansang ito ngayon. Subukan ulit mamaya.",
           "sample": "Walang live rate. Sample rates ang ipinapakita.",
           "note": "Tantiya lang ang mga rate at bayad at nagbabago. Kumpirmahin sa provider bago magpadala. "
                   "Maaari kaming kumita ng komisyon kung mag-sign up ka sa aming mga link.",
           "pm": {"cash": "Cash sa branch", "bank": "Bank transfer", "debit": "Debit card",
                  "credit": "Credit card", "app": "App / wallet"},
           "rm": {"bank": "Bank deposit", "cash": "Cash pickup", "wallet": "Mobile wallet"}},
}

# Extra words (sign-in, account, menu). Missing translations fall back to English.
TX = {
    "en": {"tagline": "Find the best rate to send money home",
           "signin": "Sign in", "account": "My account", "signout": "Sign out",
           "install": "Install app", "ios_hint": "On iPhone: tap Share, then Add to Home Screen.",
           "privacy": "Privacy", "terms": "Terms", "contact": "Contact",
           "rates_upd": "Exchange rates updated",
           "rates_note": "Exchange rates come from public sources and update about once a day. "
                         "Provider fees and margins are our own data and may be out of date.",
           "login_title": "Sign in",
           "login_intro": "You do not need an account to compare rates. Sign in only if you want "
                          "to save your country, amount and language.",
           "ident_label": "Email or phone number",
           "ident_ph": "name@email.com or +971 50 123 4567",
           "send_code": "Send code", "code_title": "Enter your code", "code_label": "6-digit code",
           "code_sent": "We sent a code to", "dev_note": "Test mode: the code is shown in the terminal where the app runs.",
           "verify": "Verify", "other_id": "Use a different email or number",
           "bad_code": "Wrong or expired code. Try again or ask for a new one.",
           "invalid_id": "Enter a valid email, or a phone number with country code (for example +971501234567).",
           "too_many": "Too many tries. Please wait 10 minutes.",
           "send_failed": "We could not send the code. Try again later.",
           "unavailable": "Sign-in by this method is not available yet. Try the other one.",
           "agree": "By continuing you agree to the Terms and the Privacy Policy.",
           "acc_title": "My account", "signed_as": "Signed in as",
           "acc_intro": "These choices are used when you open the app.",
           "d_country": "Default country", "d_amount": "Default amount (AED)",
           "d_pay": "Default way to pay", "d_recv": "Default way to receive", "d_lang": "Language",
           "save": "Save", "saved": "Saved.", "back": "Back to compare",
           "delete_title": "Delete my account",
           "delete_warn": "This removes your email or phone number and your saved choices. It cannot be undone.",
           "delete_btn": "Delete account", "deleted": "Your account was deleted."},
    "hi": {"tagline": "\u0918\u0930 \u092a\u0948\u0938\u0947 \u092d\u0947\u091c\u0928\u0947 \u0915\u093e \u0938\u092c\u0938\u0947 \u0905\u091a\u094d\u091b\u093e \u0930\u0947\u091f \u0916\u094b\u091c\u0947\u0902",
           "signin": "\u0938\u093e\u0907\u0928 \u0907\u0928", "account": "\u092e\u0947\u0930\u093e \u0905\u0915\u093e\u0909\u0902\u091f", "signout": "\u0938\u093e\u0907\u0928 \u0906\u0909\u091f",
           "install": "\u0910\u092a \u0907\u0902\u0938\u094d\u091f\u0949\u0932 \u0915\u0930\u0947\u0902",
           "ios_hint": "iPhone \u092a\u0930: Share \u0926\u092c\u093e\u090f\u0901, \u092b\u093f\u0930 Add to Home Screen\u0964",
           "privacy": "\u092a\u094d\u0930\u093e\u0907\u0935\u0947\u0938\u0940", "terms": "\u0936\u0930\u094d\u0924\u0947\u0902", "contact": "\u0938\u0902\u092a\u0930\u094d\u0915",
           "rates_upd": "\u090f\u0915\u094d\u0938\u091a\u0947\u0902\u091c \u0930\u0947\u091f \u0905\u092a\u0921\u0947\u091f",
           "rates_note": "\u090f\u0915\u094d\u0938\u091a\u0947\u0902\u091c \u0930\u0947\u091f \u0938\u093e\u0930\u094d\u0935\u091c\u0928\u093f\u0915 \u0938\u094d\u0930\u094b\u0924\u094b\u0902 \u0938\u0947 \u0906\u0924\u0947 \u0939\u0948\u0902 \u0914\u0930 \u0926\u093f\u0928 \u092e\u0947\u0902 \u0932\u0917\u092d\u0917 \u090f\u0915 \u092c\u093e\u0930 \u0905\u092a\u0921\u0947\u091f \u0939\u094b\u0924\u0947 \u0939\u0948\u0902\u0964 "
                         "\u092b\u0940\u0938 \u0914\u0930 \u092e\u093e\u0930\u094d\u091c\u093f\u0928 \u0939\u092e\u093e\u0930\u093e \u0905\u092a\u0928\u093e \u0921\u0947\u091f\u093e \u0939\u0948 \u0914\u0930 \u092a\u0941\u0930\u093e\u0928\u093e \u0939\u094b \u0938\u0915\u0924\u093e \u0939\u0948\u0964",
           "login_title": "\u0938\u093e\u0907\u0928 \u0907\u0928",
           "login_intro": "\u0930\u0947\u091f \u0915\u0940 \u0924\u0941\u0932\u0928\u093e \u0915\u0947 \u0932\u093f\u090f \u0905\u0915\u093e\u0909\u0902\u091f \u091c\u093c\u0930\u0942\u0930\u0940 \u0928\u0939\u0940\u0902 \u0939\u0948\u0964 \u0905\u092a\u0928\u093e \u0926\u0947\u0936, \u0930\u0915\u092e \u0914\u0930 \u092d\u093e\u0937\u093e \u0938\u0947\u0935 \u0915\u0930\u0928\u093e \u0939\u094b \u0924\u092d\u0940 \u0938\u093e\u0907\u0928 \u0907\u0928 \u0915\u0930\u0947\u0902\u0964",
           "ident_label": "\u0908\u092e\u0947\u0932 \u092f\u093e \u092b\u093c\u094b\u0928 \u0928\u0902\u092c\u0930", "send_code": "\u0915\u094b\u0921 \u092d\u0947\u091c\u0947\u0902",
           "code_title": "\u0905\u092a\u0928\u093e \u0915\u094b\u0921 \u0921\u093e\u0932\u0947\u0902", "code_label": "6 \u0905\u0902\u0915\u094b\u0902 \u0915\u093e \u0915\u094b\u0921",
           "code_sent": "\u0939\u092e\u0928\u0947 \u0915\u094b\u0921 \u092d\u0947\u091c\u093e \u0939\u0948:", "verify": "\u091c\u093e\u0901\u091a\u0947\u0902",
           "other_id": "\u0926\u0942\u0938\u0930\u093e \u0908\u092e\u0947\u0932 \u092f\u093e \u0928\u0902\u092c\u0930 \u0907\u0938\u094d\u0924\u0947\u092e\u093e\u0932 \u0915\u0930\u0947\u0902",
           "bad_code": "\u0915\u094b\u0921 \u0917\u0932\u0924 \u0939\u0948 \u092f\u093e \u092a\u0941\u0930\u093e\u0928\u093e \u0939\u094b \u0917\u092f\u093e\u0964 \u092b\u093f\u0930 \u0915\u094b\u0936\u093f\u0936 \u0915\u0930\u0947\u0902 \u092f\u093e \u0928\u092f\u093e \u0915\u094b\u0921 \u092e\u093e\u0901\u0917\u0947\u0902\u0964",
           "invalid_id": "\u0938\u0939\u0940 \u0908\u092e\u0947\u0932, \u092f\u093e \u0926\u0947\u0936 \u0915\u094b\u0921 \u0935\u093e\u0932\u093e \u092b\u093c\u094b\u0928 \u0928\u0902\u092c\u0930 \u0921\u093e\u0932\u0947\u0902 (\u091c\u0948\u0938\u0947 +971501234567)\u0964",
           "too_many": "\u092c\u0939\u0941\u0924 \u091c\u093c\u094d\u092f\u093e\u0926\u093e \u0915\u094b\u0936\u093f\u0936\u0947\u0902\u0964 10 \u092e\u093f\u0928\u091f \u0930\u0941\u0915\u0947\u0902\u0964",
           "send_failed": "\u0915\u094b\u0921 \u0928\u0939\u0940\u0902 \u092d\u0947\u091c \u0938\u0915\u0947\u0964 \u092c\u093e\u0926 \u092e\u0947\u0902 \u0915\u094b\u0936\u093f\u0936 \u0915\u0930\u0947\u0902\u0964",
           "agree": "\u0906\u0917\u0947 \u092c\u0922\u093c\u0928\u0947 \u092a\u0930 \u0906\u092a \u0936\u0930\u094d\u0924\u094b\u0902 \u0914\u0930 \u092a\u094d\u0930\u093e\u0907\u0935\u0947\u0938\u0940 \u092a\u0949\u0932\u093f\u0938\u0940 \u0938\u0947 \u0938\u0939\u092e\u0924 \u0939\u0948\u0902\u0964",
           "acc_title": "\u092e\u0947\u0930\u093e \u0905\u0915\u093e\u0909\u0902\u091f", "signed_as": "\u0938\u093e\u0907\u0928 \u0907\u0928:",
           "acc_intro": "\u0910\u092a \u0916\u094b\u0932\u0928\u0947 \u092a\u0930 \u092f\u0947 \u091a\u0941\u0928\u093e\u0935 \u0907\u0938\u094d\u0924\u0947\u092e\u093e\u0932 \u0939\u094b\u0902\u0917\u0947\u0964",
           "d_country": "\u0921\u093f\u092b\u093c\u0949\u0932\u094d\u091f \u0926\u0947\u0936", "d_amount": "\u0921\u093f\u092b\u093c\u0949\u0932\u094d\u091f \u0930\u0915\u092e (AED)",
           "d_pay": "\u092d\u0941\u0917\u0924\u093e\u0928 \u0915\u093e \u0924\u0930\u0940\u0915\u093e", "d_recv": "\u092a\u093e\u0928\u0947 \u0915\u093e \u0924\u0930\u0940\u0915\u093e", "d_lang": "\u092d\u093e\u0937\u093e",
           "save": "\u0938\u0947\u0935 \u0915\u0930\u0947\u0902", "saved": "\u0938\u0947\u0935 \u0939\u094b \u0917\u092f\u093e\u0964", "back": "\u0924\u0941\u0932\u0928\u093e \u092a\u0930 \u0935\u093e\u092a\u0938",
           "delete_title": "\u092e\u0947\u0930\u093e \u0905\u0915\u093e\u0909\u0902\u091f \u0939\u091f\u093e\u090f\u0901",
           "delete_warn": "\u0907\u0938\u0938\u0947 \u0906\u092a\u0915\u093e \u0908\u092e\u0947\u0932 \u092f\u093e \u092b\u093c\u094b\u0928 \u0928\u0902\u092c\u0930 \u0914\u0930 \u0938\u0947\u0935 \u0915\u093f\u090f \u091a\u0941\u0928\u093e\u0935 \u0939\u091f \u091c\u093e\u090f\u0901\u0917\u0947\u0964 \u092f\u0939 \u0935\u093e\u092a\u0938 \u0928\u0939\u0940\u0902 \u0939\u094b\u0917\u093e\u0964",
           "delete_btn": "\u0905\u0915\u093e\u0909\u0902\u091f \u0939\u091f\u093e\u090f\u0901", "deleted": "\u0906\u092a\u0915\u093e \u0905\u0915\u093e\u0909\u0902\u091f \u0939\u091f\u093e \u0926\u093f\u092f\u093e \u0917\u092f\u093e\u0964"},
    "ur": {"tagline": "\u06af\u06be\u0631 \u067e\u06cc\u0633\u06d2 \u0628\u06be\u06cc\u062c\u0646\u06d2 \u06a9\u0627 \u0628\u06c1\u062a\u0631\u06cc\u0646 \u0631\u06cc\u0679 \u062a\u0644\u0627\u0634 \u06a9\u0631\u06cc\u06ba",
           "signin": "\u0633\u0627\u0626\u0646 \u0627\u0646", "account": "\u0645\u06cc\u0631\u0627 \u0627\u06a9\u0627\u0624\u0646\u0679", "signout": "\u0633\u0627\u0626\u0646 \u0622\u0624\u0679",
           "install": "\u0627\u06cc\u067e \u0627\u0646\u0633\u0679\u0627\u0644 \u06a9\u0631\u06cc\u06ba",
           "ios_hint": "iPhone \u067e\u0631: Share \u062f\u0628\u0627\u0626\u06cc\u06ba\u060c \u067e\u06be\u0631 Add to Home Screen\u06d4",
           "privacy": "\u067e\u0631\u0627\u0626\u06cc\u0648\u06cc\u0633\u06cc", "terms": "\u0634\u0631\u0627\u0626\u0637", "contact": "\u0631\u0627\u0628\u0637\u06c1",
           "rates_upd": "\u0627\u06cc\u06a9\u0633\u0686\u06cc\u0646\u062c \u0631\u06cc\u0679 \u0627\u067e \u0688\u06cc\u0679",
           "rates_note": "\u0627\u06cc\u06a9\u0633\u0686\u06cc\u0646\u062c \u0631\u06cc\u0679 \u0639\u0648\u0627\u0645\u06cc \u0630\u0631\u0627\u0626\u0639 \u0633\u06d2 \u0622\u062a\u06d2 \u06c1\u06cc\u06ba \u0627\u0648\u0631 \u062f\u0646 \u0645\u06cc\u06ba \u062a\u0642\u0631\u06cc\u0628\u0627\u064b \u0627\u06cc\u06a9 \u0628\u0627\u0631 \u0627\u067e \u0688\u06cc\u0679 \u06c1\u0648\u062a\u06d2 \u06c1\u06cc\u06ba\u06d4 "
                         "\u0641\u06cc\u0633 \u0627\u0648\u0631 \u0645\u0627\u0631\u062c\u0646 \u06c1\u0645\u0627\u0631\u0627 \u0627\u067e\u0646\u0627 \u0688\u06cc\u0679\u0627 \u06c1\u06d2 \u0627\u0648\u0631 \u067e\u0631\u0627\u0646\u0627 \u06c1\u0648 \u0633\u06a9\u062a\u0627 \u06c1\u06d2\u06d4",
           "login_title": "\u0633\u0627\u0626\u0646 \u0627\u0646",
           "login_intro": "\u0631\u06cc\u0679 \u06a9\u06d2 \u0645\u0648\u0627\u0632\u0646\u06d2 \u06a9\u06d2 \u0644\u06cc\u06d2 \u0627\u06a9\u0627\u0624\u0646\u0679 \u0636\u0631\u0648\u0631\u06cc \u0646\u06c1\u06cc\u06ba\u06d4 \u0627\u067e\u0646\u0627 \u0645\u0644\u06a9\u060c \u0631\u0642\u0645 \u0627\u0648\u0631 \u0632\u0628\u0627\u0646 \u0645\u062d\u0641\u0648\u0638 \u06a9\u0631\u0646\u0627 \u06c1\u0648 \u062a\u0648 \u0633\u0627\u0626\u0646 \u0627\u0646 \u06a9\u0631\u06cc\u06ba\u06d4",
           "ident_label": "\u0627\u06cc \u0645\u06cc\u0644 \u06cc\u0627 \u0641\u0648\u0646 \u0646\u0645\u0628\u0631", "send_code": "\u06a9\u0648\u0688 \u0628\u06be\u06cc\u062c\u06cc\u06ba",
           "code_title": "\u0627\u067e\u0646\u0627 \u06a9\u0648\u0688 \u062f\u0631\u062c \u06a9\u0631\u06cc\u06ba", "code_label": "6 \u06c1\u0646\u062f\u0633\u0648\u06ba \u06a9\u0627 \u06a9\u0648\u0688",
           "code_sent": "\u06c1\u0645 \u0646\u06d2 \u06a9\u0648\u0688 \u0628\u06be\u06cc\u062c\u0627 \u06c1\u06d2:", "verify": "\u062a\u0635\u062f\u06cc\u0642 \u06a9\u0631\u06cc\u06ba",
           "other_id": "\u062f\u0648\u0633\u0631\u0627 \u0627\u06cc \u0645\u06cc\u0644 \u06cc\u0627 \u0646\u0645\u0628\u0631 \u0627\u0633\u062a\u0639\u0645\u0627\u0644 \u06a9\u0631\u06cc\u06ba",
           "bad_code": "\u06a9\u0648\u0688 \u063a\u0644\u0637 \u06c1\u06d2 \u06cc\u0627 \u067e\u0631\u0627\u0646\u0627 \u06c1\u0648 \u06af\u06cc\u0627\u06d4 \u062f\u0648\u0628\u0627\u0631\u06c1 \u06a9\u0648\u0634\u0634 \u06a9\u0631\u06cc\u06ba \u06cc\u0627 \u0646\u06cc\u0627 \u06a9\u0648\u0688 \u0645\u0646\u06af\u0648\u0627\u0626\u06cc\u06ba\u06d4",
           "invalid_id": "\u062f\u0631\u0633\u062a \u0627\u06cc \u0645\u06cc\u0644\u060c \u06cc\u0627 \u0645\u0644\u06a9 \u06a9\u0648\u0688 \u06a9\u06d2 \u0633\u0627\u062a\u06be \u0641\u0648\u0646 \u0646\u0645\u0628\u0631 \u062f\u0631\u062c \u06a9\u0631\u06cc\u06ba (\u0645\u062b\u0644\u0627\u064b +971501234567)\u06d4",
           "too_many": "\u0628\u06c1\u062a \u0632\u06cc\u0627\u062f\u06c1 \u06a9\u0648\u0634\u0634\u06cc\u06ba\u06d4 10 \u0645\u0646\u0679 \u0627\u0646\u062a\u0638\u0627\u0631 \u06a9\u0631\u06cc\u06ba\u06d4",
           "send_failed": "\u06a9\u0648\u0688 \u0646\u06c1\u06cc\u06ba \u0628\u06be\u06cc\u062c \u0633\u06a9\u06d2\u06d4 \u0628\u0639\u062f \u0645\u06cc\u06ba \u06a9\u0648\u0634\u0634 \u06a9\u0631\u06cc\u06ba\u06d4",
           "agree": "\u0622\u06af\u06d2 \u0628\u0691\u06be\u0646\u06d2 \u067e\u0631 \u0622\u067e \u0634\u0631\u0627\u0626\u0637 \u0627\u0648\u0631 \u067e\u0631\u0627\u0626\u06cc\u0648\u06cc\u0633\u06cc \u067e\u0627\u0644\u06cc\u0633\u06cc \u0633\u06d2 \u0645\u062a\u0641\u0642 \u06c1\u06cc\u06ba\u06d4",
           "acc_title": "\u0645\u06cc\u0631\u0627 \u0627\u06a9\u0627\u0624\u0646\u0679", "signed_as": "\u0633\u0627\u0626\u0646 \u0627\u0646:",
           "acc_intro": "\u0627\u06cc\u067e \u06a9\u06be\u0648\u0644\u0646\u06d2 \u067e\u0631 \u06cc\u06c1 \u0627\u0646\u062a\u062e\u0627\u0628 \u0627\u0633\u062a\u0639\u0645\u0627\u0644 \u06c1\u0648\u06ba \u06af\u06d2\u06d4",
           "d_country": "\u0688\u06cc\u0641\u0627\u0644\u0679 \u0645\u0644\u06a9", "d_amount": "\u0688\u06cc\u0641\u0627\u0644\u0679 \u0631\u0642\u0645 (AED)",
           "d_pay": "\u0627\u062f\u0627\u0626\u06cc\u06af\u06cc \u06a9\u0627 \u0637\u0631\u06cc\u0642\u06c1", "d_recv": "\u0648\u0635\u0648\u0644\u06cc \u06a9\u0627 \u0637\u0631\u06cc\u0642\u06c1", "d_lang": "\u0632\u0628\u0627\u0646",
           "save": "\u0645\u062d\u0641\u0648\u0638 \u06a9\u0631\u06cc\u06ba", "saved": "\u0645\u062d\u0641\u0648\u0638 \u06c1\u0648 \u06af\u06cc\u0627\u06d4", "back": "\u0645\u0648\u0627\u0632\u0646\u06d2 \u067e\u0631 \u0648\u0627\u067e\u0633",
           "delete_title": "\u0645\u06cc\u0631\u0627 \u0627\u06a9\u0627\u0624\u0646\u0679 \u062d\u0630\u0641 \u06a9\u0631\u06cc\u06ba",
           "delete_warn": "\u0627\u0633 \u0633\u06d2 \u0622\u067e \u06a9\u0627 \u0627\u06cc \u0645\u06cc\u0644 \u06cc\u0627 \u0641\u0648\u0646 \u0646\u0645\u0628\u0631 \u0627\u0648\u0631 \u0645\u062d\u0641\u0648\u0638 \u0627\u0646\u062a\u062e\u0627\u0628 \u06c1\u0679 \u062c\u0627\u0626\u06cc\u06ba \u06af\u06d2\u06d4 \u06cc\u06c1 \u0648\u0627\u067e\u0633 \u0646\u06c1\u06cc\u06ba \u06c1\u0648 \u06af\u0627\u06d4",
           "delete_btn": "\u0627\u06a9\u0627\u0624\u0646\u0679 \u062d\u0630\u0641 \u06a9\u0631\u06cc\u06ba", "deleted": "\u0622\u067e \u06a9\u0627 \u0627\u06a9\u0627\u0624\u0646\u0679 \u062d\u0630\u0641 \u06a9\u0631 \u062f\u06cc\u0627 \u06af\u06cc\u0627\u06d4"},
        "ar": {"tagline": "قارن أسعار تحويل الأموال واختر الأفضل",
           "signin": "تسجيل الدخول", "account": "حسابي", "signout": "تسجيل الخروج",
           "install": "تثبيت التطبيق", "ios_hint": "على iPhone: اضغط على مشاركة، ثم إضافة إلى الشاشة الرئيسية.",
           "privacy": "الخصوصية", "terms": "الشروط", "contact": "اتصل بنا",
           "rates_upd": "آخر تحديث لأسعار الصرف",
           "rates_note": "تُستمد أسعار الصرف من مصادر عامة ويتم تحديثها تقريباً مرة يومياً. بيانات رسوم وهوامش مزودي الخدمة خاصة بنا وقد تصبح قديمة.",
           "login_title": "تسجيل الدخول",
           "login_intro": "لا تحتاج إلى حساب لمقارنة الأسعار. سجّل الدخول فقط إذا أردت حفظ الدولة والمبلغ واللغة.",
           "ident_label": "البريد الإلكتروني أو رقم الهاتف", "ident_ph": "name@email.com أو ‎+971 50 123 4567",
           "send_code": "إرسال الرمز", "code_title": "أدخل رمز التحقق", "code_label": "رمز من 6 أرقام",
           "code_sent": "أرسلنا رمزاً إلى", "dev_note": "وضع الاختبار: يظهر الرمز في نافذة الطرفية التي تشغّل التطبيق.",
           "verify": "تحقق", "other_id": "استخدم بريداً إلكترونياً أو رقماً آخر",
           "bad_code": "الرمز غير صحيح أو انتهت صلاحيته. حاول مرة أخرى أو اطلب رمزاً جديداً.",
           "invalid_id": "أدخل بريداً إلكترونياً صحيحاً أو رقم هاتف مع رمز الدولة (مثال: ‎+971501234567).",
           "too_many": "محاولات كثيرة. يرجى الانتظار 10 دقائق.", "send_failed": "تعذر إرسال الرمز. حاول مرة أخرى لاحقاً.",
           "unavailable": "تسجيل الدخول بهذه الطريقة غير متاح حالياً. جرّب طريقة أخرى.",
           "agree": "بالمتابعة، فإنك توافق على الشروط وسياسة الخصوصية.",
           "acc_title": "حسابي", "signed_as": "تم تسجيل الدخول باسم",
           "acc_intro": "سيتم استخدام هذه التفضيلات عند فتح التطبيق.",
           "d_country": "الدولة الافتراضية", "d_amount": "المبلغ الافتراضي (درهم إماراتي)",
           "d_pay": "طريقة الدفع الافتراضية", "d_recv": "طريقة الاستلام الافتراضية", "d_lang": "اللغة",
           "save": "حفظ", "saved": "تم الحفظ.", "back": "العودة إلى مقارنة الأسعار",
           "delete_title": "حذف حسابي",
           "delete_warn": "سيؤدي ذلك إلى حذف بريدك الإلكتروني أو رقم هاتفك والتفضيلات المحفوظة. لا يمكن التراجع عن هذا الإجراء.",
           "delete_btn": "حذف الحساب", "deleted": "تم حذف حسابك."},
"tl": {"tagline": "Hanapin ang pinakamagandang rate pauwi ng pera",
           "signin": "Mag-sign in", "account": "Aking account", "signout": "Mag-sign out",
           "install": "I-install ang app",
           "ios_hint": "Sa iPhone: pindutin ang Share, tapos Add to Home Screen.",
           "privacy": "Privacy", "terms": "Mga Tuntunin", "contact": "Contact",
           "rates_upd": "Na-update ang exchange rate",
           "login_title": "Mag-sign in",
           "login_intro": "Hindi mo kailangan ng account para maghambing. Mag-sign in lang kung gusto mong "
                          "i-save ang bansa, halaga at wika mo.",
           "ident_label": "Email o numero ng telepono", "send_code": "Ipadala ang code",
           "code_title": "Ilagay ang code", "code_label": "6-digit na code",
           "code_sent": "Nagpadala kami ng code sa", "verify": "I-verify",
           "other_id": "Gumamit ng ibang email o numero",
           "bad_code": "Mali o expired na ang code. Subukan ulit o humingi ng bago.",
           "too_many": "Napakaraming subok. Maghintay ng 10 minuto.",
           "acc_title": "Aking account", "signed_as": "Naka-sign in bilang",
           "d_country": "Default na bansa", "d_amount": "Default na halaga (AED)",
           "d_lang": "Wika", "save": "I-save", "saved": "Na-save.", "back": "Balik sa paghahambing",
           "delete_btn": "Burahin ang account", "deleted": "Nabura na ang account mo."},
}


def texts(lang):
    t = {**T["en"], **TX["en"]}
    t.update(T.get(lang, {}))
    t.update(TX.get(lang, {}))
    return t


# ===========================================================================
# PAGE TEMPLATES (look: navy + gold, works in light and dark mode)
# ===========================================================================
BASE = """<!doctype html>
<html lang="{{ lang }}" dir="{{ 'rtl' if lang in ('ur', 'ar') else 'ltr' }}">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{% block title %}{{ app_name }}{% endblock %}</title>
<meta name="description" content="{{ t.tagline }}">
<link rel="manifest" href="/manifest.webmanifest">
<meta name="theme-color" content="#0b2545">
<meta name="mobile-web-app-capable" content="yes">
<meta name="apple-mobile-web-app-capable" content="yes">
<meta name="apple-mobile-web-app-title" content="{{ app_name }}">
{% if adsense_client|default('') %}<script async src="https://pagead2.googlesyndication.com/pagead/js/adsbygoogle.js?client={{ adsense_client }}" crossorigin="anonymous"></script>{% endif %}
<link rel="icon" href="/icon-192.png">
<link rel="apple-touch-icon" href="/icon-180.png">
<style>
  :root{color-scheme:dark;--bg:#07111f;--card:#101f31;--ink:#f3f7fb;--muted:#9eafbf;--line:#20374b;
        --btn:#13c6a2;--btn-ink:#041b1a;--gold:#36e0bd;--good:#13c6a2;
        --chip:#163348;--chip-ink:#c8fff2;--est:#423a20;--est-ink:#ffe5a2;--warn:#3a2d1d}
  *{box-sizing:border-box}
  [hidden]{display:none!important}
  body{font-family:Inter,system-ui,-apple-system,"Segoe UI",Roboto,sans-serif;margin:0;
       background:radial-gradient(ellipse at 80% -10%,rgba(19,198,162,.13),transparent 38%),var(--bg);
       color:var(--ink);line-height:1.55;min-height:100vh}
  .wrap{max-width:1080px;margin:0 auto;padding:24px 24px 56px}
  @media(max-width:640px){.wrap{padding:16px 14px 36px}}
  header{display:flex;align-items:center;justify-content:space-between;gap:14px;padding:8px 0 20px;border-bottom:1px solid var(--line)}
  .brand{display:flex;align-items:center;gap:11px;text-decoration:none;color:var(--ink);font-weight:850;font-size:1.3rem;letter-spacing:.01em}
  .brand svg{filter:drop-shadow(0 5px 16px rgba(19,198,162,.18))}
  .tagline{margin-top:20px!important;color:#55d9bf!important;font-weight:650!important;letter-spacing:.02em}
  h1{font-size:clamp(1.65rem,3vw,2.5rem)!important;line-height:1.16!important;letter-spacing:-.035em;margin:12px 0 22px!important;max-width:760px}
  .nav a{color:var(--ink);font-weight:650;text-decoration:none;font-size:.9rem;
         border:1px solid var(--line);padding:9px 16px;border-radius:99px;background:var(--card)}
  .tagline{color:var(--muted);margin:0 0 6px;font-size:.92rem}
  .langs{display:flex;flex-wrap:wrap;gap:8px;margin:14px 0 22px}
  .langs a{margin:0;text-decoration:none;color:var(--muted);font-size:.86rem;padding:7px 12px;border:1px solid var(--line);border-radius:99px;background:#0c1928}
  .langs a.on{font-weight:800;color:#06231e;background:var(--btn);border-color:var(--btn)}
  h1{font-size:1.35rem;line-height:1.3;margin:10px 0}
  h2{font-size:1.1rem;margin:20px 0 8px}
  form,.panel{background:linear-gradient(145deg,rgba(18,37,55,.98),rgba(12,27,43,.98));padding:22px;border-radius:22px;margin:18px 0;border:1px solid #234358;box-shadow:0 18px 50px rgba(0,0,0,.18)}
  label{display:block;font-size:.88rem;margin:14px 0 7px;color:#b3c3d0;font-weight:650}
  input,select{width:100%;padding:14px 15px;font-size:1rem;border-radius:12px;border:1px solid #2a4559;background:#091725;color:var(--ink);outline:none}
  input:focus,select:focus{border-color:var(--btn);box-shadow:0 0 0 3px rgba(19,198,162,.18)}
  button,.btn{display:block;width:100%;padding:14px 18px;font-size:1rem;border-radius:12px;border:0;margin-top:18px;
              background:linear-gradient(120deg,#16d6ae,#08aa91);color:#03231e;font-weight:800;cursor:pointer;text-align:center;text-decoration:none;box-shadow:0 8px 24px rgba(19,198,162,.17);transition:transform .18s,filter .18s}
  button:hover,.btn:hover{filter:brightness(1.08);transform:translateY(-1px)}
  button.ghost{background:transparent;color:var(--ink);border:1px solid var(--line)}
  button.danger{background:#b3261e;color:#fff}
  .card{background:linear-gradient(145deg,#112337,#0c1b2a);border-radius:20px;padding:20px;margin:14px 0;border:1px solid #244357;box-shadow:0 12px 34px rgba(0,0,0,.15)}
  .card.best{border:1px solid #19c9a6;box-shadow:0 0 0 1px rgba(19,198,162,.16),0 14px 40px rgba(0,0,0,.22)}
  .tag{background:var(--good);color:#fff;font-size:.75rem;padding:2px 9px;border-radius:99px;font-weight:700}
  .est{background:var(--est);color:var(--est-ink);font-size:.72rem;padding:2px 9px;border-radius:99px}
  .pm{background:var(--chip);color:var(--chip-ink);font-size:.75rem;padding:2px 9px;border-radius:99px}
  .big{font-size:clamp(1.7rem,4vw,2.15rem);font-weight:850;letter-spacing:-.025em;margin:10px 0;color:#60e6c8;font-variant-numeric:tabular-nums}
  .muted{color:var(--muted);font-size:.85rem}
  .warn{background:var(--warn);padding:9px 12px;border-radius:10px;font-size:.88rem;margin:10px 0}
  .ok{background:#d9f3e4;color:#0b4a2a;padding:9px 12px;border-radius:10px;font-size:.9rem;margin:10px 0}
  .go{display:block;text-align:center;margin-top:10px;padding:12px;border-radius:10px;
      background:var(--btn);color:var(--btn-ink);font-weight:700;text-decoration:none}
  .installbtn{width:auto;display:inline-block;padding:8px 14px;margin:6px 0;font-size:.9rem}
  footer{margin-top:38px;padding-top:22px;border-top:1px solid var(--line);color:var(--muted);font-size:.82rem}
  footer a{color:var(--muted);margin-inline-end:14px}
  .code{font-size:1.6rem;letter-spacing:.3em;text-align:center}
  .go{border-radius:12px;background:linear-gradient(120deg,#16d6ae,#08aa91)!important;color:#03231e!important}
  .warn{border:1px solid #66502d;color:#ffe8b6}
  .ok{border:1px solid #1a795f;background:#123b34;color:#c7fff0}
  [dir="rtl"] body{font-family:"Noto Sans Arabic",Tahoma,system-ui,sans-serif}
  [dir="rtl"] .code{letter-spacing:0}
  @media(min-width:850px){.card{display:inline-block;width:calc(50% - 10px);vertical-align:top;margin-inline-end:8px}.card.best{width:100%}}

  .mainnav{display:flex;gap:8px;flex-wrap:wrap;margin:14px 0 18px}
  .mainnav a{color:#dffbf5;text-decoration:none;border:1px solid #245166;background:#0d2436;padding:9px 13px;border-radius:999px;font-size:.86rem;font-weight:700}
  .mainnav a:hover{border-color:var(--btn);color:#6cf1d5}
  .feature-strip{display:grid;grid-template-columns:repeat(3,minmax(0,1fr));gap:12px;margin:24px 0}
  .feature-strip a,.service-tile{display:block;text-decoration:none;color:var(--ink);padding:17px;border:1px solid #245166;border-radius:16px;background:linear-gradient(145deg,#102c43,#0b1b2b)}
  .feature-strip span{display:block;color:var(--muted);font-size:.82rem;margin-top:5px}
  .service-grid{display:grid;grid-template-columns:repeat(3,minmax(0,1fr));gap:14px}
  .service-tile h3{margin:0 0 6px;color:#67e8cf}.service-tile p{color:var(--muted);font-size:.9rem;min-height:48px}
  .service-tile .go{margin-top:12px}
  .sponsored{display:inline-block;background:#f3c94f;color:#302500;padding:3px 9px;border-radius:99px;font-size:.72rem;font-weight:900;margin:0 0 8px}
  .ad-slot{border:1px dashed #416176;border-radius:14px;padding:16px;margin:18px 0;text-align:center;color:var(--muted);background:#0b1b2a}
  .form-row{display:grid;grid-template-columns:1fr 1fr;gap:12px}
  .history-list{list-style:none;padding:0}.history-list li{padding:10px 0;border-bottom:1px solid var(--line)}
  .pill{display:inline-block;padding:4px 10px;border-radius:99px;background:#143b43;color:#76f0d7;font-size:.78rem}
  @media(max-width:760px){.feature-strip,.service-grid{grid-template-columns:1fr}.form-row{grid-template-columns:1fr}}
  /* FlashRemit midnight navy + royal blue visual refresh */
  :root{--bg:#06152f;--card:#0d2850;--ink:#f5f8ff;--muted:#b4c5df;--line:#244a78;--btn:#20d9c2;--btn-ink:#05233b;--gold:#b8f36b;--good:#20d9c2;--chip:#173d68;--chip-ink:#e0f5ff;--est:#3d3a28;--est-ink:#ffe5a2;--warn:#3c3025}
  body{background:radial-gradient(ellipse at 82% 0%,rgba(24,105,205,.38),transparent 42%),radial-gradient(ellipse at 8% 45%,rgba(32,217,194,.10),transparent 35%),linear-gradient(135deg,#06152f 0%,#0a2d5c 52%,#071b3a 100%);}
  form,.panel{background:linear-gradient(145deg,rgba(16,48,88,.97),rgba(8,30,61,.98));border-color:#28619a;box-shadow:0 22px 60px rgba(0,0,0,.28)}
  input,select{background:#081d3b;border-color:#315b89}
  .card{background:linear-gradient(145deg,#123663,#0a2346);border-color:#2c5684}
  .card.best{border-color:#20d9c2;box-shadow:0 0 0 1px rgba(32,217,194,.2),0 18px 48px rgba(0,0,0,.3)}
  .big{color:#45e7d2}
  .mainnav a{background:linear-gradient(145deg,#123762,#0b2548);border-color:#2b5d91}
  .feature-strip a,.service-tile{background:linear-gradient(145deg,#123762,#0b2548);border-color:#2a5687}
  button,.btn,.go{background:linear-gradient(115deg,#20d9c2,#38a8ff)!important;color:#041b35!important;box-shadow:0 9px 28px rgba(32,217,194,.2)}
  .tagline{color:#65eadb!important}
  .hero-intro{display:grid;grid-template-columns:minmax(0,1.15fr) minmax(230px,.85fr);align-items:center;gap:22px;margin:10px 0 4px}
  .hero-copy h1{font-size:clamp(2rem,4.2vw,3.25rem)!important;line-height:1.08!important;max-width:650px;margin:10px 0 12px!important}
  .hero-copy h1 span{display:block;color:#48e5df}
  .hero-copy .hero-sub{color:#c0d5f2;font-size:1rem;max-width:540px;margin:0 0 12px}
  .hero-visual{display:flex;justify-content:center;align-items:center;margin:0 auto;max-width:340px;overflow:visible}
  .nav a:focus-visible,.mainnav a:focus-visible,.langs a:focus-visible,button:focus-visible,.btn:focus-visible{outline:3px solid #b8f36b;outline-offset:3px}
  .flash-wheel{width:min(100%,330px);height:auto;display:block;margin:0 auto;filter:drop-shadow(0 18px 42px rgba(32,217,194,.18)) drop-shadow(0 12px 34px rgba(24,105,205,.24));}
  .flash-wheel .sweep{transform-origin:220px 220px;animation:flashSweep 7s linear infinite}
  .flash-wheel .orbit{transform-origin:220px 220px;animation:flashOrbit 28s linear infinite}
  @keyframes flashSweep{to{transform:rotate(360deg)}}
  @keyframes flashOrbit{to{transform:rotate(-360deg)}}
  .compare-form{margin:14px 0 22px;padding:22px 24px;border-radius:24px}
  .compare-tabs{display:flex;gap:10px;flex-wrap:wrap;padding-bottom:14px;margin-bottom:10px;border-bottom:1px solid rgba(119,174,225,.22)}
  .compare-tabs span{display:inline-flex;align-items:center;padding:9px 15px;border-radius:12px;color:#c6d9f2;font-weight:750;font-size:.9rem;background:rgba(21,61,105,.7);border:1px solid rgba(104,157,211,.2)}
  .compare-tabs .active{color:#06233c;background:linear-gradient(115deg,#20d9c2,#38a8ff);border-color:transparent}
  .compare-grid{display:grid;grid-template-columns:1.05fr 1.05fr 1fr auto;gap:12px;align-items:end}
  .compare-grid .field label{margin:8px 0 7px}
  .compare-grid input,.compare-grid select{min-height:54px}
  .compare-grid .submit-wrap button{min-width:170px;min-height:54px;margin:0;white-space:nowrap}
  .compare-extra{display:grid;grid-template-columns:1fr 1fr;gap:12px;max-width:calc(50% - 6px);margin-top:12px}
  .compare-extra label{margin-top:5px}
  .compare-form .form-note{color:#a9c2e1;font-size:.82rem;margin:12px 0 0}
  .brand-mark{width:40px;height:40px;flex:0 0 40px;filter:drop-shadow(0 5px 18px rgba(32,217,194,.3))}
  .brand-word{font-weight:900;letter-spacing:-.035em;font-size:1.42rem}
  .brand-word span{color:#42e5d4}
  @media(prefers-reduced-motion:reduce){.flash-wheel .sweep,.flash-wheel .orbit{animation:none}}
  @media(max-width:760px){
    .hero-intro{grid-template-columns:1fr;gap:2px}
    .hero-copy h1{font-size:2.15rem!important}
    .hero-visual{max-width:230px;margin:0 auto}
    .flash-wheel{width:min(62vw,230px)}
    .compare-grid{grid-template-columns:1fr 1fr}
    .compare-grid .submit-wrap{grid-column:1/-1}
    .compare-grid .submit-wrap button{width:100%}
    .compare-extra{max-width:none}
  }
  @media(max-width:480px){.compare-form{padding:16px}.compare-grid,.compare-extra{grid-template-columns:1fr}.compare-extra{max-width:none}.compare-tabs span{font-size:.8rem;padding:8px 10px}}
  body{background:radial-gradient(ellipse at 80% 0,#0d4a78,transparent 55%),linear-gradient(180deg,#0a2747,#07162b) fixed}
  .hero-intro{position:relative;overflow:hidden;border:1px solid #1d5578;border-radius:24px;padding:30px 28px 90px;
    background:url("__SKYLINE__") bottom/100% 170px no-repeat,linear-gradient(150deg,#081d39,#0b2f55)}
  .compare-form{position:relative;margin-top:-56px}
  .compare-tabs a{color:inherit;text-decoration:none;padding:10px 14px;border-radius:10px}
  .compare-tabs a.active{background:linear-gradient(90deg,#17d8c4,#36e8a0);color:#041b1a}
  html{scroll-behavior:smooth}
  .langs select{width:auto;padding:8px 14px;border-radius:99px}.mainnav{gap:6px;flex-wrap:nowrap;overflow-x:auto}.mainnav a{white-space:nowrap}.mainnav a{padding:6px 10px;font-size:.78rem}
</style>
</head>
<body><div class="wrap">
<header>
  <a class="brand" href="/?lang={{ lang }}" aria-label="{{ app_name }} home">
    <svg class="brand-mark" viewBox="0 0 48 48" aria-hidden="true">
      <defs><linearGradient id="brandGlow" x1="0" y1="0" x2="1" y2="1"><stop stop-color="#39f4cf"/><stop offset="1" stop-color="#398cff"/></linearGradient></defs>
      <path d="M24 2.8 43 10v13.1c0 11.1-7.6 18.4-19 22.1C12.6 41.5 5 34.2 5 23.1V10L24 2.8Z" fill="#0a2348" stroke="url(#brandGlow)" stroke-width="2"/>
      <path d="m27.6 8.8-13 17.1h8.2l-2.4 13.3 13.2-18h-8.3l2.3-12.4Z" fill="url(#brandGlow)" stroke="#d9fff8" stroke-width=".7" stroke-linejoin="round"/>
      <circle cx="36.8" cy="11.5" r="2" fill="#b8f36b"/>
    </svg><span class="brand-word">Flash<span>Remit</span></span>
  </a>
  <div class="nav">
    {% if user %}<a href="/account?lang={{ lang }}">{{ t.account }}</a>
    {% elif login_on %}<a href="/login?lang={{ lang }}">{{ t.signin }}</a>{% endif %}
  </div>
</header>
<p class="tagline">{{ t.tagline }}</p>
<nav class="mainnav" aria-label="Main navigation">
  <a href="/?lang={{ lang }}">Compare</a><a href="/services?lang={{ lang }}">UAE services</a>
  <a href="/alerts?lang={{ lang }}">Rate alerts</a><a href="/history?lang={{ lang }}">Rate history</a>
  <a href="/saved?lang={{ lang }}">Saved corridors</a><a href="/premium?lang={{ lang }}">Premium</a>
  <a href="/pakistan">Pakistan banks &amp; wallets</a><a href="/send-to/india">India banks &amp; wallets</a><a href="/send-to/uk">UK banks &amp; wallets</a><a href="/send-to/europe">Europe banks &amp; wallets</a><a href="/send/uk">From UK</a><a href="/send/europe">From Europe</a><a href="/send/pakistan">From Pakistan</a>
  <a href="/about?lang={{ lang }}">About</a><a href="/contact?lang={{ lang }}">Contact</a>
  <a href="/tools">Calculators</a><a href="/banks">Banks</a>
</nav>
<div class="langs"><select aria-label="Language" onchange="location.href=this.value">
  {% for code, label in [('en','English'),('ar','العربية'),('hi','\u0939\u093f\u0928\u094d\u0926\u0940'),('ur','\u0627\u0631\u062f\u0648'),('tl','Tagalog')] %}
    <option value="{{ lang_href(code) }}" {{ 'selected' if code == lang }}>{{ label }}</option>
  {% endfor %}
</select></div>
<button id="install" class="installbtn" hidden>{{ t.install }}</button>
<div id="ios" class="muted" hidden>{{ t.ios_hint }}</div>

{% block body %}{% endblock %}

<footer>
  <a href="/privacy?lang={{ lang }}">{{ t.privacy }}</a>
  <a href="/terms?lang={{ lang }}">{{ t.terms }}</a>
  <a href="mailto:{{ contact }}">{{ t.contact }}</a>
</footer>
</div>
<script>
  if ("serviceWorker" in navigator) {
    navigator.serviceWorker.register("/sw.js").catch(function () {});
  }
  var dp = null, btn = document.getElementById("install");
  window.addEventListener("beforeinstallprompt", function (e) {
    e.preventDefault(); dp = e; btn.hidden = false;
  });
  btn.addEventListener("click", function () {
    if (!dp) return; dp.prompt(); dp.userChoice.then(function () { dp = null; btn.hidden = true; });
  });
  var ios = /iphone|ipad|ipod/i.test(navigator.userAgent);
  var standalone = window.matchMedia("(display-mode: standalone)").matches || navigator.standalone;
  if (ios && !standalone) document.getElementById("ios").hidden = false;
</script>
</body></html>"""

def make_skyline():
    """Night skyline with lit windows, drawn as SVG (no image file needed)."""
    r = __import__("random").Random(7)
    out, x = [], 0
    while x < 1200:
        w, h = r.randint(36, 66), r.randint(50, 150)
        out.append(f"<rect x='{x}' y='{220-h}' width='{w}' height='{h}' fill='#134a78'/>")
        for wx in range(x + 7, x + w - 7, 12):
            for wy in range(228 - h, 212, 15):
                if r.random() < .35:
                    out.append(f"<rect x='{wx}' y='{wy}' width='4' height='6' fill='{r.choice(['#ffd27a', '#7ff5e1'])}'/>")
        x += w + r.choice([2, 4, 30])
    out.append("<path d='M850 220L866 70L870 8L874 70L890 220Z' fill='#1b639c'/>")
    svg = "<svg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 1200 220' preserveAspectRatio='xMidYMax slice'>" + "".join(out) + "</svg>"
    return "data:image/svg+xml," + urllib.parse.quote(svg)


HOME = """{% extends "base.html" %}
{% block title %}{{ app_name }} - {{ t.title }}{% endblock %}
{% block body %}
<section class="hero-intro">
  <div class="hero-copy">
    <h1>{{ t.title }}</h1>
    <p class="hero-sub">{{ t.tagline }}</p>
  </div>
  <div class="hero-visual" aria-hidden="true">
    <svg class="flash-wheel" viewBox="0 0 440 440" role="img" aria-label="Animated global currency radar">
 <defs><linearGradient id="fwLine" x1="0" y1="0" x2="1" y2="1"><stop stop-color="#20d9c2"/><stop offset="1" stop-color="#38a8ff"/></linearGradient><radialGradient id="fwGlow"><stop stop-color="#20d9c2" stop-opacity=".20"/><stop offset="1" stop-color="#1675d5" stop-opacity="0"/></radialGradient></defs>
 <circle cx="220" cy="220" r="205" fill="url(#fwGlow)"/>
 <circle cx="220" cy="220" r="165" fill="#09264b" fill-opacity=".58" stroke="url(#fwLine)" stroke-width="6"/>
 <g fill="none" stroke="#2d8db5" stroke-opacity=".58"><circle cx="220" cy="220" r="125"/><circle cx="220" cy="220" r="82"/><circle cx="220" cy="220" r="42"/><path d="M55 220H385M220 55V385M103 103L337 337M337 103L103 337"/></g>
 <path id="fwTextPath" d="M 220,18 A 202,202 0 1 1 219.9,18" fill="none"/>
 <text fill="#b8f36b" font-family="Arial,sans-serif" font-size="10.5" font-weight="800" letter-spacing="2.2"><textPath href="#fwTextPath" startOffset="1%">SEND MONEY FROM ANYWHERE AROUND THE WORLD • SEND MONEY FROM ANYWHERE AROUND THE WORLD • </textPath></text>
 <g class="sweep"><path d="M220 220L220 58A162 162 0 0 1 345 117Z" fill="#20d9c2" fill-opacity=".16"/><path d="M220 220L220 58" stroke="#20d9c2" stroke-width="5" stroke-linecap="round"/><path d="M220 220L345 117" stroke="#38a8ff" stroke-opacity=".45" stroke-width="2"/></g>
 <circle cx="220" cy="220" r="10" fill="#20d9c2" stroke="#08264b" stroke-width="5"/>
 <g class="orbit"><g fill="#0b2a52" stroke="#20d9c2" stroke-width="3"><circle cx="220" cy="55" r="30"/><circle cx="360" cy="125" r="30"/><circle cx="330" cy="355" r="30"/><circle cx="110" cy="355" r="30"/><circle cx="80" cy="125" r="30"/></g>
 <g fill="#f5f8ff" font-family="Arial,sans-serif" font-size="27" font-weight="700" text-anchor="middle" dominant-baseline="central"><text x="220" y="55">$</text><text x="360" y="125">£</text><text x="330" y="355">¥</text><text x="110" y="355">₹</text><text x="80" y="125">€</text></g></g>
</svg>
  </div>
</section>

<form method="get" class="compare-form">
  <input type="hidden" name="lang" value="{{ lang }}">
  <div class="compare-tabs" aria-label="Money transfer tools">
    <a class="active" href="#send-amount">➤ Send Money</a>
    <a href="#results">☷ Compare Rates</a>
    <a href="#best">✦ Find the Best Deal</a>
  </div>
  <div class="compare-grid">
    <div class="field">
      <label for="send-from">Send from</label>
      <select id="send-from" name="from" aria-label="Send from">
        <option value="AE" selected>🇦🇪 UAE (Dubai) (AED)</option>
        <option value="uk">🇬🇧 United Kingdom (GBP)</option><option value="europe">🇪🇺 Europe (EUR)</option><option value="pakistan">🇵🇰 Pakistan (PKR)</option>
        {% for k, c in countries.items() %}<option value="{{ k }}">{{ c.name.get(lang, c.name['en']) }} ({{ c.code }})</option>{% endfor %}
      </select>
    </div>
    <div class="field">
      <label for="send-to">{{ t.country }}</label>
      <select id="send-to" name="country">
        {% for k, c in countries.items() %}
          <option value="{{ k }}" {{ 'selected' if k == country }}>{{ c.name.get(lang, c.name['en']) }} ({{ c.code }})</option>
        {% endfor %}
      </select>
    </div>
    <div class="field">
      <label for="send-amount">{{ t.amount }}</label>
      <input id="send-amount" type="number" name="amount" min="1" step="any" value="{{ amount }}" inputmode="decimal">
    </div>
    <div class="submit-wrap">
      <button type="submit">🔎 {{ t.go }}</button>
    </div>
  </div>
  <div class="compare-extra">
    <div class="field">
      <label for="pay-method">{{ t.pay }}</label>
      <select id="pay-method" name="pay">
        <option value="all" {{ 'selected' if pay == 'all' }}>{{ t.any }}</option>
        {% for k in pay_keys %}<option value="{{ k }}" {{ 'selected' if pay == k }}>{{ t.pm[k] }}</option>{% endfor %}
      </select>
    </div>
    <div class="field">
      <label for="receive-method">{{ t.recv }}</label>
      <select id="receive-method" name="recv">
        <option value="all" {{ 'selected' if recv == 'all' }}>{{ t.any }}</option>
        {% for k in recv_keys %}<option value="{{ k }}" {{ 'selected' if recv == k }}>{{ t.rm[k] }}</option>{% endfor %}
      </select>
    </div>
  </div>
  <p class="form-note">Choose your destination, enter the amount, and compare available transfer options.</p>
</form>

<div id="results"></div>
{% if not live %}<div class="warn">{{ t.sample }}</div>{% endif %}

{% if mid is none %}
  <div class="warn">{{ t.norate }}</div>
{% else %}
  <p class="muted">{{ t.mid }}: 1 AED = {{ '%.4f' % mid }} {{ cur }}
    {% if rates_date %}&middot; {{ t.rates_upd }}: {{ rates_date }}{% endif %}</p>
  {% if not rows %}<div class="warn">{{ t.none }}</div>{% endif %}

  {% for r in rows %}
  <div class="card {{ 'best' if loop.first }}" {% if loop.first %}id="best"{% endif %}>
    {% if loop.first %}<span class="tag">{{ t.best }}</span>{% endif %}
    {% if r.name.lower() in sponsored_names %}<span class="sponsored">Sponsored</span><br>{% endif %}
    <strong>{{ r.name }}</strong>
    <span class="pm">{{ t.pm[r.pay] }}</span>
    {% if r.est %}<span class="est">{{ t.est }}</span>{% endif %}
    <div class="big">{{ '{:,.0f}'.format(r.received) }} {{ cur }}</div>
    <div class="muted">{{ t.fee }}: {{ '%.2f' % r.fee_aed }} AED &middot; {{ t.rate }}: {{ '%.4f' % r.rate }}</div>
    {% if not r.est %}<div class="muted">{{ t.src }}: {{ r.src }}</div>{% endif %}
    <div class="muted">{{ t.receives }}:
      {% for m in r.recv %}{{ t.rm[m] }}{% if m == 'wallet' and wallet %} ({{ wallet }}){% endif %}{% if not loop.last %}, {% endif %}{% endfor %}
    </div>
    {% if loop.first and diff > 0 %}
      <div class="muted">+{{ '{:,.0f}'.format(diff) }} {{ cur }} {{ t.more }}</div>
    {% endif %}
    {% if loop.first %}<a class="go" target="_blank" rel="noopener" href="https://wa.me/?text={{ ('{} AED via {}: about {:,.0f} {}. Check the final rate at https://flash-remit.org'.format(amount, r.name, r.received, cur))|urlencode }}">Share on WhatsApp</a>{% endif %}
    <a class="go" href="{{ r.link }}" target="_blank" rel="sponsored noopener">{{ t.send }} {{ r.name }} &rarr;</a>
    <div class="muted" style="text-align:center;margin-top:4px">{{ t.choose }}: <b>{{ t.pm[r.pay] }}</b></div>
  </div>
  {% endfor %}
  {% if adsense_client and adsense_slot %}<div class="ad-slot"><ins class="adsbygoogle" style="display:block" data-ad-client="{{ adsense_client }}" data-ad-slot="{{ adsense_slot }}" data-ad-format="auto" data-full-width-responsive="true"></ins><script>(adsbygoogle=window.adsbygoogle||[]).push({});</script></div>{% else %}<div class="ad-slot">Ad space · connect your approved Google AdSense account to display ads.</div>{% endif %}
{% endif %}

<section class="feature-strip">
  <a href="/services?lang={{ lang }}"><b>Explore UAE services</b><span>Bank accounts · Forex cards · SIM & eSIM · Insurance · Calling apps</span></a>
  <a href="/alerts?lang={{ lang }}"><b>Get a better-rate alert</b><span>Set your target and get notified by email</span></a>
  <a href="/premium?lang={{ lang }}"><b>FlashRemit Premium</b><span>Ad-free experience and expanded rate tools</span></a>
  <a href="https://wa.me/?text={{ (app_name ~ ' - compare AED to ' ~ cur ~ ' rates at https://flash-remit.org')|urlencode }}" target="_blank" rel="noopener"><b>Share on WhatsApp</b><span>Share FlashRemit with friends and family</span></a>
</section>
<p class="muted">{{ t.updated }}: {{ updated }}</p>
<p class="muted">{{ t.rates_note }}</p>
<p class="muted">{{ t.note }}</p>
{% endblock %}"""

LOGIN = """{% extends "base.html" %}
{% block title %}{{ t.login_title }} - {{ app_name }}{% endblock %}
{% block body %}
<h1>{{ t.login_title }}</h1>
<p class="muted">{{ t.login_intro }}</p>
{% if error %}<div class="warn">{{ t[error] }}</div>{% endif %}
<form method="post" action="/code-login?lang={{ lang }}">
  <input type="hidden" name="csrf" value="{{ csrf }}">
  <label>{{ t.ident_label }}</label>
  <input name="ident" required maxlength="254" autocomplete="username" inputmode="email"
         placeholder="{{ t.ident_ph }}" value="{{ ident or '' }}" dir="ltr">
  <button type="submit">{{ t.send_code }}</button>
  <p class="muted">{{ t.agree }}</p>
</form>
{% endblock %}"""

VERIFY = """{% extends "base.html" %}
{% block title %}{{ t.code_title }} - {{ app_name }}{% endblock %}
{% block body %}
<h1>{{ t.code_title }}</h1>
<p class="muted">{{ t.code_sent }} <b dir="ltr">{{ ident }}</b></p>
{% if dev %}<div class="warn">{{ t.dev_note }}</div>{% endif %}
{% if error %}<div class="warn">{{ t[error] }}</div>{% endif %}
<form method="post" action="/verify?lang={{ lang }}">
  <input type="hidden" name="csrf" value="{{ csrf }}">
  <label>{{ t.code_label }}</label>
  <input class="code" name="code" required maxlength="6" minlength="6" inputmode="numeric"
         autocomplete="one-time-code" pattern="[0-9]{6}" dir="ltr">
  <button type="submit">{{ t.verify }}</button>
</form>
<p><a class="muted" href="/login?lang={{ lang }}">{{ t.other_id }}</a></p>
{% endblock %}"""

ACCOUNT = """{% extends "base.html" %}
{% block title %}{{ t.acc_title }} - {{ app_name }}{% endblock %}
{% block body %}
<h1>{{ t.acc_title }}</h1>
<p class="muted">{{ t.signed_as }} <b dir="ltr">{{ user['email'] or user['phone'] }}</b></p>
{% if saved %}<div class="ok">{{ t.saved }}</div>{% endif %}
<form method="post" action="/account?lang={{ lang }}">
  <input type="hidden" name="csrf" value="{{ csrf }}">
  <p class="muted">{{ t.acc_intro }}</p>
  <label>{{ t.d_country }}</label>
  <select name="country">
    {% for k, c in countries.items() %}
      <option value="{{ k }}" {{ 'selected' if k == prefs.get('country', 'IN') }}>{{ c.name.get(lang, c.name['en']) }} ({{ c.code }})</option>
    {% endfor %}
  </select>
  <label>{{ t.d_amount }}</label>
  <input type="number" name="amount" min="1" step="any" value="{{ prefs.get('amount', 1000) }}" inputmode="decimal">
  <label>{{ t.d_pay }}</label>
  <select name="pay">
    <option value="all">{{ t.any }}</option>
    {% for k in pay_keys %}<option value="{{ k }}" {{ 'selected' if prefs.get('pay') == k }}>{{ t.pm[k] }}</option>{% endfor %}
  </select>
  <label>{{ t.d_recv }}</label>
  <select name="recv">
    <option value="all">{{ t.any }}</option>
    {% for k in recv_keys %}<option value="{{ k }}" {{ 'selected' if prefs.get('recv') == k }}>{{ t.rm[k] }}</option>{% endfor %}
  </select>
  <label>{{ t.d_lang }}</label>
  <select name="plang">
    {% for code, label in [('en','English'),('ar','العربية'),('hi','\u0939\u093f\u0928\u094d\u0926\u0940'),('ur','\u0627\u0631\u062f\u0648'),('tl','Tagalog')] %}
      <option value="{{ code }}" {{ 'selected' if prefs.get('lang', lang) == code }}>{{ label }}</option>
    {% endfor %}
  </select>
  <label>New password (optional, 8 or more characters)</label>
  <input type="password" name="password" minlength="8" maxlength="128" autocomplete="new-password">
  <button type="submit">{{ t.save }}</button>
</form>
<a class="btn" href="/?lang={{ lang }}">{{ t.back }}</a>

<form method="post" action="/logout">
  <input type="hidden" name="csrf" value="{{ csrf }}">
  <button class="ghost" type="submit">{{ t.signout }}</button>
</form>

<form method="post" action="/account/delete">
  <input type="hidden" name="csrf" value="{{ csrf }}">
  <h2>{{ t.delete_title }}</h2>
  <p class="muted">{{ t.delete_warn }}</p>
  <button class="danger" type="submit">{{ t.delete_btn }}</button>
</form>
{% endblock %}"""

PRIVACY = """{% extends "base.html" %}
{% block title %}{{ t.privacy }} - {{ app_name }}{% endblock %}
{% block body %}
<h1>{{ t.privacy }}</h1>
<p class="muted">Last updated: {{ updated }}</p>
{% if lang == 'ar' %}
<h2>البيانات التي نجمعها</h2>
<p>يمكنك استخدام {{ app_name }} دون حساب. إذا سجلت الدخول، نحتفظ ببريدك الإلكتروني أو رقم هاتفك والتفضيلات التي تحفظها، مثل الدولة والمبلغ وطريقة الدفع واللغة. كما نحتفظ برموز تسجيل الدخول المؤقتة وعدد محاولات الدخول للحد من إساءة الاستخدام.</p>
<h2>سبب استخدام البيانات</h2>
<p>نستخدم البيانات للسماح لك بتسجيل الدخول وتذكر تفضيلاتك فقط. لا نبيع معلوماتك ولا نرسل رسائل تسويقية.</p>
<h2>ملفات تعريف الارتباط</h2>
<p>نستخدم ملف تعريف ارتباط واحداً لإبقائك مسجلاً للدخول. لا نستخدم ملفات تعريف ارتباط إعلانية. تفتح روابط المزودين مواقع أخرى لها سياسات خصوصية خاصة بها.</p>
<h2>مشاركة البيانات</h2>
<p>إذا أرسلنا رمز الدخول عبر البريد الإلكتروني أو الرسائل النصية، فستتلقى خدمة البريد أو الرسائل عنوانك أو رقمك لهذا الغرض.</p>
<h2>خياراتك</h2>
<p>يمكنك حذف حسابك في أي وقت من صفحة حسابي. سيؤدي ذلك إلى حذف بريدك الإلكتروني أو رقم هاتفك والتفضيلات المحفوظة. ويمكنك أيضاً مراسلتنا عبر <a href="mailto:{{ contact }}">{{ contact }}</a>.</p>
<h2>الأموال والروابط</h2>
<p>لا يحتفظ {{ app_name }} بأموالك ولا يحولها. بعض روابط المزودين تسويقية بالعمولة وقد نحصل على عمولة إذا سجلت من خلالها دون تكلفة إضافية عليك.</p>
{% else %}
<h2>What we collect</h2>
<p>You can use {{ app_name }} without an account. If you sign in we keep your email address or phone number,
and the choices you save (country, amount, payment method, language). We also keep short-lived sign-in
codes and a count of sign-in attempts, to stop abuse.</p>
<h2>Why</h2>
<p>Only to let you sign in and to remember your choices. We do not sell your information and we do not send
marketing messages.</p>
<h2>Cookies</h2>
<p>We use one cookie that keeps you signed in. We do not use advertising cookies. Links to providers open
other websites, which have their own privacy policies.</p>
<h2>Sharing</h2>
<p>If we send your sign-in code by email or SMS, the email or SMS service we use receives your address or
number for that purpose.</p>
<h2>Your choices</h2>
<p>You can delete your account at any time on the My account page. This removes your email or phone number and
saved choices. You can also write to <a href="mailto:{{ contact }}">{{ contact }}</a>.</p>
<h2>Money and links</h2>
<p>{{ app_name }} does not hold or move your money. Some links to providers are affiliate links: we may earn a
commission if you sign up, at no extra cost to you.</p>
{% endif %}
{% endblock %}"""

TERMS = """{% extends "base.html" %}
{% block title %}{{ t.terms }} - {{ app_name }}{% endblock %}
{% block body %}
<h1>{{ t.terms }}</h1>
<p class="muted">Last updated: {{ updated }}</p>
{% if lang == 'ar' %}
<h2>طبيعة الخدمة</h2>
<p>{{ app_name }} أداة معلوماتية لمقارنة طرق إرسال الأموال. نحن لسنا بنكاً أو شركة صرافة أو مزود تحويل أموال، ولا نقدم استشارات مالية.</p>
<h2>الأرقام تقديرية</h2>
<p>أسعار الصرف والرسوم وهوامش الربح تقديرية وقد تتغير باستمرار. النتائج التي تحمل علامة «تقديري» لم يتم التحقق منها. تأكد دائماً من المبلغ النهائي والرسوم وسعر الصرف لدى المزود قبل إرسال الأموال.</p>
<h2>الروابط والعمولات</h2>
<p>عند استخدامك لخدمات أحد المزودين، فإنك تتعامل معه مباشرة وفق شروطه الخاصة. وقد نحصل على عمولة من بعض المزودين.</p>
<h2>عدم تقديم ضمان</h2>
<p>نبذل قصارى جهدنا، لكننا لا نضمن اكتمال المعلومات أو دقتها، ولسنا مسؤولين عن أي خسائر ناتجة عن استخدامها.</p>
<h2>اتصل بنا</h2>
<p><a href="mailto:{{ contact }}">{{ contact }}</a></p>
{% else %}
<h2>What this is</h2>
<p>{{ app_name }} is an information tool that compares ways to send money. It is not a bank, an exchange house
or a money transfer provider, and it does not give financial advice.</p>
<h2>Numbers are estimates</h2>
<p>Exchange rates, fees and margins are estimates and change often. Results marked "Estimate" are not checked.
Always confirm the final amount, fee and rate with the provider before you send money.</p>
<h2>Links and commissions</h2>
<p>When you use a provider you deal with that provider directly, under its own terms. We may earn a commission
from some providers.</p>
<h2>No guarantee</h2>
<p>We do our best, but we cannot promise the information is complete or correct, and we are not responsible for
losses from using it.</p>
<h2>Contact</h2>
<p><a href="mailto:{{ contact }}">{{ contact }}</a></p>
{% endif %}
{% endblock %}"""


SERVICES = """{% extends 'base.html' %}{% block title %}UAE services - {{ app_name }}{% endblock %}{% block body %}
<h1>Your UAE money and travel hub</h1><p class="muted">Explore services for life in the UAE. Provider availability and eligibility vary; confirm terms on the provider website.</p>
<div class="service-grid">
{% for x in services %}<article class="service-tile"><div style="font-size:1.8rem">{{ x.icon }}</div><h3>{{ x.name }}</h3><p>{{ x.description }}</p>{% if x.sponsored %}<span class="sponsored">Sponsored</span>{% endif %}<a class="go" href="/out/{{ x.key }}" rel="sponsored noopener">Visit provider ↗</a></article>{% endfor %}
</div>
{% if adsense_client and adsense_slot %}<div class="ad-slot"><ins class="adsbygoogle" style="display:block" data-ad-client="{{ adsense_client }}" data-ad-slot="{{ adsense_slot }}" data-ad-format="auto" data-full-width-responsive="true"></ins><script>(adsbygoogle=window.adsbygoogle||[]).push({});</script></div>{% else %}<div class="ad-slot">Advertisement space · connect your approved Google AdSense account to display ads.</div>{% endif %}
<p class="muted">Some provider links may be affiliate links. FlashRemit may earn a commission at no extra cost to you. Sponsored placements are labelled.</p>
{% endblock %}"""

ALERTS = """{% extends 'base.html' %}{% block title %}Rate alerts - {{ app_name }}{% endblock %}{% block body %}
<h1>Get notified when the rate is good</h1><p class="muted">Create an email alert for a destination. Example: notify me when 1 AED reaches 25.50 INR.</p>
{% if message %}<div class="ok">{{ message }}</div>{% endif %}{% if error %}<div class="warn">{{ error }}</div>{% endif %}
<form method="post"><input type="hidden" name="csrf" value="{{ csrf }}"><label>Email address</label><input type="email" name="email" required maxlength="254" placeholder="you@example.com"><label>Send to</label><select name="country">{% for k,c in countries.items() %}<option value="{{ k }}">{{ c.name.get(lang,c.name['en']) }} ({{ c.code }})</option>{% endfor %}</select><label>Target rate (1 AED =)</label><input type="number" name="target" min="0.000001" step="any" required placeholder="25.50"><button type="submit">Create rate alert</button></form>
<div class="panel"><h2>Your active alerts</h2>{% if alerts %}{% for a in alerts %}<p>{{ a.email }} · {{ countries[a.country].name['en'] }} · target {{ '%.4f'|format(a.target) }} {% if a.sent %}<span class="pill">Notified</span>{% else %}<span class="pill">Watching</span>{% endif %}</p>{% endfor %}{% else %}<p class="muted">No alerts yet.</p>{% endif %}</div>
<p><a class="go" href="/push/enable">Enable browser push notifications</a></p>
<p class="muted">Email delivery requires EMAIL_FROM plus BREVO_API_KEY or RESEND_API_KEY, or SMTP settings. Configure a scheduled request to /alerts/check using ALERT_CRON_TOKEN to check targets automatically. Browser push also needs VAPID keys and pywebpush.</p>
{% endblock %}"""

HISTORY = """{% extends 'base.html' %}{% block title %}Rate history - {{ app_name }}{% endblock %}{% block body %}
<h1>Rate history</h1><p class="muted">Daily snapshots are recorded when the app is visited. Historical data starts after this feature is deployed; it is not backfilled.</p>
<form method="get"><input type="hidden" name="lang" value="{{ lang }}"><label>Destination</label><select name="country">{% for k,c in countries.items() %}<option value="{{ k }}" {{ 'selected' if k==selected }}>{{ c.name['en'] }} ({{ c.code }})</option>{% endfor %}</select><button>Show history</button></form>
<div class="panel"><h2>{{ countries[selected].name['en'] }}</h2>{% if history|length > 1 %}{% set v = history|map(attribute='rate')|list|reverse|list %}{% set lo = v|min %}{% set span = (v|max - lo) or 1 %}<svg viewBox="0 0 300 100" style="width:100%" role="img" aria-label="Rate chart, oldest to newest"><polyline fill="none" stroke="#36e0bd" stroke-width="2" points="{% for y in v %}{{ loop.index0 * 300 / (v|length - 1) }},{{ 95 - (y - lo) / span * 90 }} {% endfor %}"/></svg>{% else %}<p class="muted">The chart appears after two days of rates.</p>{% endif %}{% if history %}<ul class="history-list">{% for h in history %}<li><b>{{ '%.4f'|format(h.rate) }} {{ countries[selected].code }}</b><span class="muted"> · {{ h.day }}</span></li>{% endfor %}</ul>{% else %}<p class="muted">No snapshots have been collected yet. Visit this page again later.</p>{% endif %}</div>
{% endblock %}"""

SAVED = """{% extends 'base.html' %}{% block title %}Saved corridors - {{ app_name }}{% endblock %}{% block body %}
<h1>Saved corridors</h1><p class="muted">Save common destinations and amounts for quicker comparisons. They are remembered on this browser.</p>
{% if false %}<div class="panel"><p>Sign in to save your frequent corridors.</p><a class="go" href="/login?lang={{ lang }}">Sign in</a></div>{% else %}
{% if message %}<div class="ok">{{ message }}</div>{% endif %}<form method="post"><input type="hidden" name="csrf" value="{{ csrf }}"><label>Destination</label><select name="country">{% for k,c in countries.items() %}<option value="{{ k }}">{{ c.name['en'] }}</option>{% endfor %}</select><label>Label</label><input name="label" maxlength="60" placeholder="Family in India" required><label>Usual amount (AED)</label><input name="amount" type="number" min="1" step="any" value="1000"><button>Save corridor</button></form>
{% for x in saved %}<div class="card"><b>{{ x.label }}</b><p class="muted">UAE → {{ countries[x.country].name['en'] }} · {{ '%.2f'|format(x.amount) }} AED</p><a class="go" href="/?country={{ x.country }}&amount={{ x.amount }}&lang={{ lang }}">Compare this corridor</a><form method="post" action="/saved/{{ x.id }}/delete"><input type="hidden" name="csrf" value="{{ csrf }}"><button class="ghost">Delete</button></form></div>{% else %}<p class="muted">No saved corridors yet.</p>{% endfor %}{% endif %}
{% endblock %}"""

PREMIUM = """{% extends 'base.html' %}{% block title %}Premium - {{ app_name }}{% endblock %}{% block body %}
<h1>FlashRemit Premium</h1><p class="muted">A cleaner experience for people who compare rates regularly.</p><div class="panel"><span class="sponsored">OPTIONAL MEMBERSHIP</span><h2>Premium includes</h2><ul><li>Ad-free browsing</li><li>Expanded rate history and charts</li><li>More saved corridors and rate alerts</li><li>Priority access to new comparison tools</li></ul>{% if payment_link %}<a class="go" href="{{ payment_link }}" rel="noopener">Continue to secure checkout ↗</a>{% else %}<div class="warn">Premium checkout is not active yet. Add a verified Stripe Payment Link in the PREMIUM_PAYMENT_LINK environment variable before accepting payments.</div>{% endif %}</div><p class="muted">Do not advertise paid benefits as active until billing, entitlement checks, cancellation and refunds are configured.</p>
{% endblock %}"""

BASE = BASE.replace("__SKYLINE__", make_skyline())

app.jinja_env.loader = DictLoader({
    "send.html": """{% extends 'base.html' %}{% block body %}<h1>Send money from {{ place }}</h1>
<form method="get"><label>Amount ({{ base }})</label><input type="number" name="amount" min="1" step="any" value="{{ amount }}">
<label>Receiving currency</label><select name="to">{% for c in targets %}<option {{ 'selected' if c==to }}>{{ c }}</option>{% endfor %}</select>
<button type="submit">Convert</button></form>
{% if result is not none %}<div class="card best"><div class="big">{{ '{:,.2f}'.format(result) }} {{ to }}</div><div class="muted">Mid-market rate, before fees. Providers usually give less.</div><a class="go" target="_blank" rel="noopener" href="https://wa.me/?text={{ ('{:,.2f} {} is about {:,.2f} {} at mid-market rate, before fees. https://flash-remit.org'.format(amount, base, result, to))|urlencode }}">Share on WhatsApp</a></div>{% else %}<div class="warn">Live rate is unavailable. Try again in a minute.</div>{% endif %}
{% if pk %}<div class="warn">Pakistan limits money sent abroad. It is generally for approved purposes, such as education or medical costs, through a bank with documents. Ask your bank about current limits. JazzCash and Easypaisa are widely used at home and to receive money; do not assume they can send abroad.</div><h2>Ask a bank</h2>{% else %}<h2>Compare real offers</h2><p class="muted">Type the fee and rate each provider shows you. Leave the others empty.</p>
<form method="get"><input type="hidden" name="amount" value="{{ amount }}"><input type="hidden" name="to" value="{{ to }}">{% for n,u in sites %}<label>{{ n }}: fee ({{ base }}) and rate</label><input type="number" step="any" min="0" name="fee{{ loop.index0 }}" value="{{ request.args.get('fee' ~ loop.index0, '') }}" placeholder="Fee"><input type="number" step="any" min="0" name="rate{{ loop.index0 }}" value="{{ request.args.get('rate' ~ loop.index0, '') }}" placeholder="Rate">{% endfor %}<button type="submit">Find the most</button></form>
{% for got,n in deals %}<div class="card {{ 'best' if loop.first }}"><strong>{{ n }}</strong><div class="big">{{ '{:,.2f}'.format(got) }} {{ to }}</div></div>{% endfor %}<h2>Get each offer</h2>{% endif %}
<div class="service-grid">{% for n,u in sites %}<article class="service-tile"><h3>{{ n }}</h3><a class="go" href="{{ u }}" target="_blank" rel="noopener">Visit {{ n }}</a></article>{% endfor %}</div>{% endblock %}""",
    "pk.html": """{% extends 'base.html' %}{% block body %}<h1>Send from UAE to {{ place }}</h1>
{% if pick %}<div class="card best"><h2>Send to {{ pick }}</h2><p>1. Open a service below. 2. Choose {{ place }}. 3. Check that {{ pick }} is listed. 4. Check the fee and rate, then send.</p>{% for n,u in services %}<a class="go" href="{{ u }}" target="_blank" rel="noopener">{{ n }}</a> {% endfor %}<p><a class="go" href="{{ compare }}">Compare rates</a></p></div>{% endif %}
<input id="find" placeholder="Search your bank or wallet" oninput="for(const a of document.querySelectorAll('.pick'))a.hidden=!a.textContent.toLowerCase().includes(this.value.toLowerCase())">
<h2>Wallets</h2><div class="service-grid">{% for w in wallets %}<a class="service-tile pick" href="{{ page }}?to={{ w|urlencode }}">{{ w }}</a>{% endfor %}</div>
<h2>Banks</h2><div class="service-grid">{% for b in banks %}<a class="service-tile pick" href="{{ page }}?to={{ b|urlencode }}">{{ b }}</a>{% endfor %}</div>
<p class="muted">Not every service supports every bank or wallet. We do not send money ourselves.</p><style>.pick[hidden]{display:none}</style>{% endblock %}""",
    "password.html": """{% extends 'base.html' %}{% block body %}<h1>{{ 'Create account' if new else 'Sign in' }}</h1>
{% if error %}<div class="warn">{{ error }}</div>{% endif %}
<form id="pw" method="post"><input type="hidden" name="csrf" value="{{ csrf }}">
<label for="email">Email</label><input id="email" name="email" type="email" autocomplete="username" required value="{{ email }}">
<label for="password">Password</label><input id="password" name="password" type="password" minlength="8" maxlength="128" required autocomplete="{{ 'new-password' if new else 'current-password' }}">
<button type="submit">{{ 'Create account' if new else 'Sign in' }}</button></form>
{% if new %}<p><a class="go" href="/login">I already have an account</a></p>{% else %}<p><a class="go" href="/signup">Create account</a></p><p><a class="muted" href="/code-login">Forgot password? Sign in with an email code</a></p>{% endif %}
{% if not new and not error %}<script>
if (window.PasswordCredential && navigator.credentials) {
  const out = {{ 'true' if out else 'false' }};
  if (out) navigator.credentials.preventSilentAccess();
  else navigator.credentials.get({password: true, mediation: "optional"}).then(c => {
    if (!c) return;
    document.getElementById("email").value = c.id;
    document.getElementById("password").value = c.password;
    document.getElementById("pw").submit();
  }).catch(() => {});
}
</script>{% endif %}{% endblock %}""",
    "page.html": "{% extends 'base.html' %}{% block body %}<h1>{{ title }}</h1>{% for p in paras %}<p>{{ p }}</p>{% endfor %}{% if mail %}<p><a class='go' href='mailto:{{ contact }}'>Email {{ contact }}</a></p>{% endif %}{% endblock %}",
    "base.html": BASE, "home.html": HOME, "login.html": LOGIN, "verify.html": VERIFY,
    "account.html": ACCOUNT, "privacy.html": PRIVACY, "terms.html": TERMS,
    "services.html": SERVICES, "alerts.html": ALERTS, "history.html": HISTORY,
    "saved.html": SAVED, "premium.html": PREMIUM,
})


def pick_lang():
    lang = request.args.get("lang") or user_prefs().get("lang") or "en"
    return lang if lang in T else "en"


def render(name, lang, **ctx):
    """Render a page with the common settings filled in."""
    def lang_href(code):
        args = {k: v for k, v in request.args.items() if k != "lang"}
        args["lang"] = code
        return request.path + "?" + urllib.parse.urlencode(args)

    return render_template(name, t=texts(lang), lang=lang, app_name=APP_NAME, contact=CONTACT_EMAIL,
                           user=current_user(), updated=DATA_UPDATED, lang_href=lang_href,
                           login_on=LOGIN_ENABLED, csrf=csrf_token(), sponsored_names=sponsored_keys(),
                           adsense_client=os.environ.get("ADSENSE_CLIENT", ""),
                           adsense_slot=os.environ.get("ADSENSE_SLOT", ""), **ctx)


# ===========================================================================
# ROUTES
# ===========================================================================
@app.route("/")
def index():
    prefs = user_prefs()
    lang = pick_lang()

    country = request.args.get("country") or prefs.get("country") or "IN"
    if country not in COUNTRIES:
        country = "IN"
    pay = request.args.get("pay") or prefs.get("pay") or "all"
    if pay not in PAY_KEYS:
        pay = "all"
    recv = request.args.get("recv") or prefs.get("recv") or "all"
    if recv not in RECV_KEYS:
        recv = "all"
    try:
        amount = float(request.args.get("amount") or prefs.get("amount") or 1000)
        if not (0 < amount < 1e9):          # also rejects nan and inf
            amount = 1000.0
    except (ValueError, TypeError):
        amount = 1000.0

    if allow("auto-alerts", 1, 3600):
        threading.Thread(target=check_rate_alerts, daemon=True).start()

    cur = COUNTRIES[country]["code"]
    origin = request.args.get("from")
    if origin in ORIGINS:
        return redirect(url_for_origin(origin, cur, amount))
    if origin in COUNTRIES:     # not the UAE: open the calculator, we have no fees for it
        return redirect("/tools?" + urllib.parse.urlencode(
            {"f": COUNTRIES[origin]["code"], "t": cur, "a": amount}))
    rates, live, rates_date = get_rates()
    save_daily_rates() if "save_daily_rates" in globals() else None
    mid = rates.get(cur)
    rows, diff = [], 0
    if mid is not None:
        rows, diff = build_rows(amount, country, mid, cur, pay, recv)

    return render(
        "home.html", lang,
        amount=int(amount) if amount == int(amount) else amount,
        country=country, countries=COUNTRIES, cur=cur, mid=mid,
        rows=rows, diff=diff, live=live, rates_date=rates_date,
        pay=pay, recv=recv, pay_keys=PAY_KEYS, recv_keys=RECV_KEYS,
        wallet=WALLETS.get(country, ""),
    )


@app.before_request
def login_switch():
    """When Sign in is switched off, its pages just go back to the home page."""
    if not LOGIN_ENABLED and request.path in ("/login", "/signup", "/code-login", "/verify", "/account", "/logout", "/account/delete"):
        return redirect("/")


def password_table():
    q("CREATE TABLE IF NOT EXISTS passwords(user_id INTEGER PRIMARY KEY, hash TEXT NOT NULL)")


def sign_in(uid):
    session.clear()
    session["uid"] = uid
    session.permanent = True


@app.route("/signup", methods=["GET", "POST"], endpoint="signup")
@app.route("/login", methods=["GET", "POST"], endpoint="password_login")
def password_login():
    lang = pick_lang()
    if current_user():
        return redirect(f"/account?lang={lang}")
    new, error, email = request.path == "/signup", None, ""
    if request.method == "POST":
        check_csrf()
        password_table()
        kind, email = normalize_ident(request.form.get("email", ""))
        password = request.form.get("password", "")
        if kind != "email" or not email:
            error = "Enter a valid email address."
        elif not allow(f"pw:{email}", 8, 600) or not allow(f"pwip:{client_ip()}", 30, 600):
            error = "Too many tries. Wait 10 minutes."
        elif new:
            if not 8 <= len(password) <= 128:
                error = "Use a password of 8 to 128 characters."
            elif q("SELECT id FROM users WHERE email=?", (email,), "one"):
                error = "This email already has an account. Sign in, or use an email code."
            else:
                uid = get_or_create_user("email", email)
                q("INSERT OR REPLACE INTO passwords VALUES (?,?)", (uid, generate_password_hash(password)))
                sign_in(uid)
                return redirect(f"/account?lang={lang}")
        else:
            row = q("SELECT u.id, p.hash FROM users u JOIN passwords p ON p.user_id=u.id WHERE u.email=?", (email,), "one")
            if row and check_password_hash(row["hash"], password[:128]):
                sign_in(row["id"])
                return redirect(f"/account?lang={lang}")
            error = "Wrong email or password."
    return render("password.html", lang, new=new, error=error, email=email, out="out" in request.args)


@app.route("/code-login", methods=["GET", "POST"])
def login():
    lang = pick_lang()
    if current_user():
        return redirect(f"/account?lang={lang}")
    if request.method == "GET":
        return render("login.html", lang, error=None, ident="")

    check_csrf()
    raw = request.form.get("ident", "")
    kind, ident = normalize_ident(raw)
    if not ident:
        return render("login.html", lang, error="invalid_id", ident=raw[:254])
    if (not allow(f"send:{ident}", 3, 600) or not allow(f"ip:{client_ip()}", 10, 600)
            or (kind == "phone" and not allow("sms:all", int(os.environ.get("SMS_DAILY_CAP", "200")), 86400))):
        return render("login.html", lang, error="too_many", ident=raw[:254])

    code = f"{secrets.randbelow(1000000):06d}"
    q("UPDATE codes SET used=1 WHERE ident=? AND used=0", (ident,))
    cid = q("INSERT INTO codes(ident, code_hash, expires) VALUES (?,?,?)",
            (ident, hash_code(ident, code), int(time.time()) + 600))
    result = deliver(kind, ident, code)
    if result in ("sent", "dev"):
        session["pending"], session["pending_kind"], session["dev"] = ident, kind, result == "dev"
        return redirect(f"/verify?lang={lang}")
    q("UPDATE codes SET used=1 WHERE id=?", (cid,))
    return render("login.html", lang, error="send_failed" if result == "failed" else "unavailable",
                  ident=raw[:254])


@app.route("/verify", methods=["GET", "POST"])
def verify():
    lang = pick_lang()
    ident = session.get("pending")
    if not ident:
        return redirect(f"/login?lang={lang}")
    error = None
    if request.method == "POST":
        check_csrf()
        code = re.sub(r"\D", "", request.form.get("code", ""))[:6]
        row = q("SELECT * FROM codes WHERE ident=? AND used=0 ORDER BY id DESC LIMIT 1", (ident,), "one")
        if not row or row["expires"] < time.time() or row["attempts"] >= 5 or len(code) != 6:
            error = "bad_code"
        else:
            q("UPDATE codes SET attempts=attempts+1 WHERE id=?", (row["id"],))
            if hmac.compare_digest(hash_code(ident, code), row["code_hash"]):
                q("UPDATE codes SET used=1 WHERE id=?", (row["id"],))
                uid = get_or_create_user(session.get("pending_kind", "email"), ident)
                password_table()
                q("DELETE FROM passwords WHERE user_id=?", (uid,))
                session.clear()                      # new session after login
                session["uid"] = uid
                session.permanent = True
                return redirect(f"/account?lang={lang}")
            error = "bad_code"
    return render("verify.html", lang, error=error, ident=ident, dev=session.get("dev", False))


@app.route("/account", methods=["GET", "POST"])
def account():
    lang = pick_lang()
    user = current_user()
    if not user:
        return redirect(f"/login?lang={lang}")
    saved = False
    if request.method == "POST":
        check_csrf()
        prefs = {}
        country = request.form.get("country", "")
        if country in COUNTRIES:
            prefs["country"] = country
        try:
            amount = float(request.form.get("amount", ""))
            if 0 < amount < 1e9:
                prefs["amount"] = int(amount) if amount == int(amount) else amount
        except ValueError:
            pass
        for field, allowed in (("pay", PAY_KEYS), ("recv", RECV_KEYS)):
            if request.form.get(field) in allowed:
                prefs[field] = request.form[field]
        if request.form.get("plang") in T:
            prefs["lang"] = request.form["plang"]
            lang = prefs["lang"]
        password = request.form.get("password", "")
        if 8 <= len(password) <= 128:
            password_table()
            q("INSERT OR REPLACE INTO passwords VALUES (?,?)", (user["id"], generate_password_hash(password)))
        q("UPDATE users SET prefs=? WHERE id=?", (json.dumps(prefs), user["id"]))
        g.pop("user", None)
        saved = True
    return render("account.html", lang, prefs=user_prefs(), saved=saved,
                  countries=COUNTRIES, pay_keys=PAY_KEYS, recv_keys=RECV_KEYS)


@app.route("/logout", methods=["POST"])
def logout():
    check_csrf()
    session.clear()
    return redirect("/login?out=1")


@app.route("/account/delete", methods=["POST"])
def delete_account():
    check_csrf()
    user = current_user()
    if user:
        for ident in (user["email"], user["phone"]):
            if ident:
                q("DELETE FROM codes WHERE ident=?", (ident,))
        password_table()
        q("DELETE FROM passwords WHERE user_id=?", (user["id"],))
        q("DELETE FROM saved_corridors WHERE user_id=?", (user["id"],))
        q("DELETE FROM users WHERE id=?", (user["id"],))
    session.clear()
    return redirect("/")


@app.route("/privacy")
def privacy():
    return render("privacy.html", pick_lang())


@app.route("/terms")
def terms():
    return render("terms.html", pick_lang())



# ===========================================================================
# 6. FLASHREMIT SERVICES, AFFILIATE TRACKING, RATE ALERTS AND SAVED CORRIDORS
# ===========================================================================
SERVICE_CATALOG = [
    {"key":"bank", "name":"UAE bank accounts", "icon":"🏦", "description":"Compare UAE bank account options and account-opening information.", "url":"https://www.emiratesnbd.com/"},
    {"key":"cards", "name":"Forex and travel cards", "icon":"💳", "description":"Explore cards for spending abroad, currency conversion and travel.", "url":"https://www.wio.io/"},
    {"key":"sim", "name":"SIM, eSIM and mobile recharge", "icon":"📱", "description":"Find UAE mobile plans, international packs and recharge options.", "url":"https://www.etisalat.ae/"},
    {"key":"insurance", "name":"Travel insurance", "icon":"🛡️", "description":"Compare travel cover options and check policy terms before buying.", "url":"https://www.giggulf.ae/"},
    {"key":"calling", "name":"International calling apps", "icon":"📞", "description":"Explore approved international calling and communication options.", "url":"https://www.botim.me/"},
    {"key":"remit", "name":"Money transfer providers", "icon":"🌍", "description":"Compare remittance providers and continue on the provider's official site.", "url":"https://www.remitly.com/ae/en/"},
]


def affiliate_overrides():
    try:
        data = json.loads(os.environ.get("AFFILIATE_LINKS_JSON", "{}"))
        return data if isinstance(data, dict) else {}
    except (ValueError, TypeError):
        return {}


def sponsored_keys():
    return {x.strip().lower() for x in os.environ.get("SPONSORED_PROVIDERS", "").split(",") if x.strip()}


def service_url(item):
    overrides = affiliate_overrides()
    return overrides.get(item["key"]) or item["url"]


def save_daily_rates():
    try:
        rates, live, _ = get_rates()
        if not live or not rates:
            return
        day = int(time.time()) // 86400
        for key, country in COUNTRIES.items():
            rate = rates.get(country["code"])
            if rate:
                q("INSERT OR IGNORE INTO rate_history(country,rate,captured) VALUES (?,?,?)", (key, float(rate), day))
    except Exception as exc:
        print("[rate history]", type(exc).__name__, flush=True)


def send_rate_alert_email(to, country_name, currency, target, current):
    subject = f"{APP_NAME}: your {currency} rate target was reached"
    body = (f"Good news! 1 AED is currently about {current:.4f} {currency}, "
            f"which reached your target of {target:.4f}.\n\n"
            f"Destination: {country_name}\nCheck current provider fees and final rates before transferring.\n\n"
            f"You received this because you created a {APP_NAME} rate alert.")
    sender = os.environ.get("EMAIL_FROM") or os.environ.get("SMTP_FROM")
    if not sender:
        return False
    try:
        if api_email_ready():
            if os.environ.get("BREVO_API_KEY"):
                post_json("https://api.brevo.com/v3/smtp/email",
                    {"sender":{"name":APP_NAME,"email":sender},"to":[{"email":to}],"subject":subject,"textContent":body},
                    {"api-key":os.environ["BREVO_API_KEY"],"accept":"application/json"})
            else:
                post_json("https://api.resend.com/emails", {"from":f"{APP_NAME} <{sender}>","to":[to],"subject":subject,"text":body},
                          {"Authorization":"Bearer "+os.environ["RESEND_API_KEY"]})
            return True
        if smtp_ready():
            msg=EmailMessage(); msg["Subject"]=subject; msg["From"]=sender; msg["To"]=to; msg.set_content(body)
            host,port=os.environ["SMTP_HOST"],int(os.environ.get("SMTP_PORT","587")); ctx=ssl.create_default_context()
            if port==465:
                with smtplib.SMTP_SSL(host,port,context=ctx,timeout=15) as smtp:
                    smtp.login(os.environ["SMTP_USER"],os.environ["SMTP_PASS"]); smtp.send_message(msg)
            else:
                with smtplib.SMTP(host,port,timeout=15) as smtp:
                    smtp.starttls(context=ctx); smtp.login(os.environ["SMTP_USER"],os.environ["SMTP_PASS"]); smtp.send_message(msg)
            return True
    except Exception as exc:
        print("[rate alert email]",type(exc).__name__,flush=True)
    return False


def send_push_notifications(title, body):
    if not (os.environ.get("VAPID_PRIVATE_KEY") and os.environ.get("VAPID_CLAIMS_EMAIL")):
        return 0
    try:
        from pywebpush import webpush, WebPushException
    except ImportError:
        return 0
    sent=0
    for row in q("SELECT id,subscription FROM push_subscriptions",fetch="all"):
        try:
            webpush(subscription_info=json.loads(row["subscription"]),data=json.dumps({"title":title,"body":body,"url":"/"}),
                    vapid_private_key=os.environ["VAPID_PRIVATE_KEY"],vapid_claims={"sub":os.environ["VAPID_CLAIMS_EMAIL"]})
            sent+=1
        except Exception as exc:
            if getattr(exc,"response",None) is not None and getattr(exc.response,"status_code",0)==410:
                q("DELETE FROM push_subscriptions WHERE id=?",(row["id"],))
    return sent


def check_rate_alerts():
    rates, live, _ = get_rates()
    if not live:
        return 0
    sent=0
    for alert in q("SELECT * FROM rate_alerts WHERE active=1 AND sent=0", fetch="all"):
        currency=COUNTRIES.get(alert["country"],{}).get("code")
        current=rates.get(currency) if currency else None
        if current is not None and current >= alert["target"]:
            if send_rate_alert_email(alert["email"],COUNTRIES[alert["country"]]["name"]["en"],currency,alert["target"],current):
                q("UPDATE rate_alerts SET sent=1 WHERE id=?",(alert["id"],));
                send_push_notifications(f"{APP_NAME} rate alert", f"1 AED = {current:.4f} {currency}; your target was reached.")
                sent+=1
    return sent


@app.route("/services")
def services_page():
    sponsors=sponsored_keys()
    services=[]
    for item in SERVICE_CATALOG:
        x=dict(item); x["sponsored"] = x["key"] in sponsors or x["name"].lower() in sponsors
        services.append(x)
    return render("services.html",pick_lang(),services=services)


@app.route("/out/<key>")
def affiliate_out(key):
    item=next((x for x in SERVICE_CATALOG if x["key"]==key),None)
    if not item: abort(404)
    # Track outbound clicks without storing personal data.
    try:
        q("INSERT INTO hits(key,ts) VALUES (?,?)",("out:"+key,int(time.time())))
    except Exception: pass
    return redirect(service_url(item),code=302)


@app.route("/alerts",methods=["GET","POST"])
def alerts_page():
    message=None; error=None
    if request.method=="POST":
        check_csrf(); email=(request.form.get("email") or "").strip().lower(); country=request.form.get("country","")
        try: target=float(request.form.get("target",""))
        except ValueError: target=0
        if not EMAIL_RE.match(email): error="Please enter a valid email address."
        elif country not in COUNTRIES: error="Please select a valid destination."
        elif not (0 < target < 1e9): error="Enter a valid target exchange rate."
        else:
            new_id=q("INSERT INTO rate_alerts(email,country,target,created) VALUES (?,?,?,?)",(email,country,target,int(time.time())))
            session.permanent=True; session["alerts"]=(session.get("alerts",[])+[new_id])[-30:]
            message="Your alert has been saved. Configure the email service and scheduled checker to receive notifications."
    ids=session.get("alerts",[])
    alerts=q(f"SELECT * FROM rate_alerts WHERE active=1 AND id IN ({','.join('?'*len(ids))}) ORDER BY created DESC",ids,"all") if ids else []
    return render("alerts.html",pick_lang(),countries=COUNTRIES,alerts=alerts,message=message,error=error)


@app.route("/alerts/check")
def alerts_check():
    token=os.environ.get("ALERT_CRON_TOKEN","")
    if not token or not hmac.compare_digest(request.args.get("token",""),token): abort(403)
    return {"sent":check_rate_alerts(),"checked":True}


@app.route("/history")
def history_page():
    selected=request.args.get("country","IN")
    if selected not in COUNTRIES: selected="IN"
    save_daily_rates()
    rows=q("SELECT rate,captured FROM rate_history WHERE country=? ORDER BY captured DESC LIMIT 180",(selected,),"all")
    history=[{"rate":r["rate"],"day":time.strftime("%Y-%m-%d",time.gmtime(r["captured"]*86400))} for r in rows]
    return render("history.html",pick_lang(),countries=COUNTRIES,selected=selected,history=history)


def saver_id():
    """Account id, or a private random (negative) id kept in this browser."""
    user = current_user()
    if user:
        return user["id"]
    if "guest" not in session:
        session.permanent = True
        session["guest"] = -secrets.randbelow(10**15) - 1
    return session["guest"]


@app.route("/saved",methods=["GET","POST"])
def saved_page():
    uid=saver_id()
    message=None
    if request.method=="POST":
        check_csrf(); country=request.form.get("country",""); label=(request.form.get("label") or "").strip()[:60]
        try: amount=float(request.form.get("amount","1000"))
        except ValueError: amount=0
        if country in COUNTRIES and label and 0<amount<1e9:
            q("INSERT INTO saved_corridors(user_id,country,label,amount,created) VALUES (?,?,?,?,?)",(uid,country,label,amount,int(time.time())))
            message="Corridor saved."
        else: message="Please check the destination, label and amount."
    saved=q("SELECT * FROM saved_corridors WHERE user_id=? ORDER BY created DESC",(uid,),"all")
    return render("saved.html",pick_lang(),saved=saved,message=message,countries=COUNTRIES)


@app.route("/saved/<int:item_id>/delete",methods=["POST"])
def saved_delete(item_id):
    check_csrf()
    q("DELETE FROM saved_corridors WHERE id=? AND user_id=?",(item_id,saver_id()))
    return redirect("/saved?lang="+pick_lang())


@app.route("/push/public-key")
def push_public_key():
    key=os.environ.get("VAPID_PUBLIC_KEY","")
    if not key: return {"enabled":False},503
    return {"enabled":True,"publicKey":key}


@app.route("/push/subscribe",methods=["POST"])
def push_subscribe():
    if not os.environ.get("VAPID_PUBLIC_KEY") or not os.environ.get("VAPID_PRIVATE_KEY"):
        return {"ok":False,"error":"Push notifications are not configured."},503
    data=request.get_json(silent=True) or {}; sub=data.get("subscription")
    if not isinstance(sub,dict) or not sub.get("endpoint") or not isinstance(sub.get("keys"),dict):
        return {"ok":False,"error":"Invalid subscription."},400
    q("INSERT INTO push_subscriptions(endpoint,subscription,created) VALUES (?,?,?) ON CONFLICT(endpoint) DO UPDATE SET subscription=excluded.subscription",
      (sub["endpoint"],json.dumps(sub),int(time.time())))
    return {"ok":True}


@app.route("/push/enable")
def push_enable_page():
    return Response("""<!doctype html><meta charset=utf-8><meta name=viewport content='width=device-width,initial-scale=1'><title>Enable notifications</title><body style='font-family:system-ui;background:#07111f;color:#fff;padding:2rem'><h1>FlashRemit notifications</h1><p>Allow notifications to receive rate updates on this device.</p><button id=enable>Enable notifications</button><p id=status></p><script>
async function start(){const s=document.getElementById('status');try{const cfg=await fetch('/push/public-key').then(r=>r.json());if(!cfg.enabled)throw Error('Notifications are not configured yet.');const reg=await navigator.serviceWorker.ready;const perm=await Notification.requestPermission();if(perm!=='granted')throw Error('Notification permission was not granted.');const b=Uint8Array.from(atob(cfg.publicKey.replace(/-/g,'+').replace(/_/g,'/')),c=>c.charCodeAt(0));const sub=await reg.pushManager.subscribe({userVisibleOnly:true,applicationServerKey:b});const r=await fetch('/push/subscribe',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({subscription:sub.toJSON()})});if(!r.ok)throw Error('Could not save subscription.');s.textContent='Notifications enabled on this device.'}catch(e){s.textContent=e.message}}
document.getElementById('enable').addEventListener('click',start);
</script></body>""",mimetype="text/html")


ORIGINS = {"uk": ("United Kingdom", "GBP"), "europe": ("Europe (euro countries)", "EUR"), "pakistan": ("Pakistan", "PKR")}
PROVIDER_SITES = [("Wise", "https://wise.com/"), ("Remitly", "https://www.remitly.com/"),
                  ("Western Union", "https://www.westernunion.com/"), ("WorldRemit", "https://www.worldremit.com/")]
PK_SITES = [("HBL", "https://www.hbl.com/"), ("UBL", "https://www.ubldigital.com/"), ("MCB", "https://www.mcb.com.pk/"),
            ("Meezan Bank", "https://www.meezanbank.com/"), ("Bank Alfalah", "https://www.bankalfalah.com/")]


def url_for_origin(origin, cur, amount):
    return f"/send/{origin}?" + urllib.parse.urlencode({"to": cur, "amount": amount})


@app.route("/send/<origin>")
def send_from(origin):
    if origin not in ORIGINS:
        abort(404)
    name, base = ORIGINS[origin]
    targets = ["GBP", "EUR", "AED", "USD"] if origin == "pakistan" else ["PKR", "INR", "BDT", "PHP", "EGP", "LKR", "NPR"]
    to = request.args.get("to", targets[0])
    if to not in targets:
        to = targets[0]
    try:
        amount = float(request.args.get("amount", "1000"))
        if not 0 < amount < 1e9:
            amount = 1000.0
    except ValueError:
        amount = 1000.0
    rates = get_rates()[0]
    result = amount * rates[to] / rates[base] if rates.get(to) and rates.get(base) else None
    deals = []
    for i, (provider, _) in enumerate(PROVIDER_SITES):
        try:
            fee, rate = float(request.args[f"fee{i}"]), float(request.args[f"rate{i}"])
        except (KeyError, ValueError):
            continue
        if 0 <= fee < amount and 0 < rate < 1e9:
            deals.append(((amount - fee) * rate, provider))
    deals.sort(reverse=True)
    return render("send.html", pick_lang(), deals=deals, place=name, base=base, to=to, targets=targets, amount=amount,
                  result=result, pk=origin == "pakistan", sites=PK_SITES if origin == "pakistan" else PROVIDER_SITES)


PK_WALLETS = ["JazzCash", "Easypaisa", "SadaPay", "NayaPay", "UPaisa"]
TO_PK = [("Remitly", "https://www.remitly.com/ae/en/pakistan"), ("Taptap Send", "https://www.taptapsend.com/"),
         ("ACE Money Transfer", "https://acemoneytransfer.com/")]


GLOBAL_SERVICES = [("Remitly", "https://www.remitly.com/ae/en/"), ("Wise", "https://wise.com/"),
                   ("Western Union", "https://www.westernunion.com/")]
# key: (country, wallets and apps, banks, compare-rates link)
DESTINATIONS = {
    "india": ("India", "UPI|PhonePe|Google Pay|Paytm|BHIM",
              "State Bank of India|HDFC Bank|ICICI Bank|Axis Bank|Punjab National Bank|Bank of Baroda|Canara Bank|"
              "Union Bank of India|Kotak Mahindra Bank|IndusInd Bank|Federal Bank|South Indian Bank|IDFC FIRST Bank|Yes Bank|Indian Bank|Bank of India",
              "/?country=IN"),
    "uk": ("United Kingdom", "Revolut|Monzo|Wise",
           "Barclays|HSBC UK|Lloyds Bank|NatWest|Santander UK|Halifax|Nationwide|Royal Bank of Scotland|Bank of Scotland|TSB|Metro Bank|Starling Bank",
           "/tools?f=AED&t=GBP&a=1000"),
    "europe": ("Europe", "Revolut|N26|Wise",
               "BNP Paribas|Societe Generale|Credit Agricole|Deutsche Bank|Commerzbank|ING|ABN AMRO|Rabobank|Santander|BBVA|CaixaBank|"
               "Intesa Sanpaolo|UniCredit|KBC|Erste Bank|Bank of Ireland|AIB|Millennium bcp",
               "/tools?f=AED&t=EUR&a=1000"),
}


@app.route("/send-to/<dest>")
def send_to(dest):
    if dest not in DESTINATIONS:
        abort(404)
    place, wallets, banks, compare = DESTINATIONS[dest]
    wallets, banks = wallets.split("|"), banks.split("|")
    pick = request.args.get("to", "")
    if pick not in wallets + banks:
        pick = ""
    return render("pk.html", pick_lang(), place=place, wallets=wallets, banks=banks, pick=pick,
                  services=GLOBAL_SERVICES, compare=compare, page=f"/send-to/{dest}")


@app.route("/pakistan")
def to_pakistan():
    banks = [b.strip() for b in PK_BANKS.replace("\n", "|").split("|") if b.strip()]
    pick = request.args.get("to", "")
    if pick not in PK_WALLETS + banks:
        pick = ""
    return render("pk.html", pick_lang(), wallets=PK_WALLETS, banks=banks, pick=pick, services=TO_PK,
                  place="Pakistan", compare="/?country=PK", page="/pakistan")


@app.route("/about")
def about_page():
    return render("page.html", pick_lang(), title="About " + APP_NAME, mail=False, paras=[
        "We help you compare money transfer options from the UAE.",
        "We do not hold or send money. You finish the transfer on the provider's own website or app.",
        "Figures marked as estimates can differ, so check the final rate and fee with the provider."])


@app.route("/contact")
def contact_page():
    return render("page.html", pick_lang(), title="Contact us", mail=True,
                  paras=["Questions or a wrong rate? Send us an email."])


@app.route("/premium")
def premium_page():
    return render("premium.html",pick_lang(),payment_link=os.environ.get("PREMIUM_PAYMENT_LINK",""))


# ===========================================================================
# 6. INSTALLABLE APP (PWA): icon, manifest, offline page
# ===========================================================================
@lru_cache(maxsize=None)
def make_icon(size):
    """Draw the navy icon with a gold coin as PNG bytes (no extra libraries)."""
    c = (size - 1) / 2.0
    r_out, r_in, r_dot = size * 0.30, size * 0.22, size * 0.09
    navy, gold = bytes((11, 37, 69)), bytes((19, 198, 162))
    raw = bytearray()
    for y in range(size):
        raw.append(0)
        for x in range(size):
            d2 = (x - c) ** 2 + (y - c) ** 2
            if d2 <= r_dot ** 2:
                raw += gold
            elif d2 <= r_in ** 2:
                raw += navy
            elif d2 <= r_out ** 2:
                raw += gold
            else:
                raw += navy

    def chunk(tag, data):
        body = tag + data
        return struct.pack(">I", len(data)) + body + struct.pack(">I", zlib.crc32(body) & 0xFFFFFFFF)

    return (b"\x89PNG\r\n\x1a\n"
            + chunk(b"IHDR", struct.pack(">IIBBBBB", size, size, 8, 2, 0, 0, 0))
            + chunk(b"IDAT", zlib.compress(bytes(raw), 9))
            + chunk(b"IEND", b""))


@app.route("/icon-<int:size>.png")
def icon(size):
    if size not in (180, 192, 512):
        return Response(status=404)
    return Response(make_icon(size), mimetype="image/png",
                    headers={"Cache-Control": "public, max-age=86400"})


@app.route("/manifest.webmanifest")
def manifest():
    data = {
        "name": f"{APP_NAME}: send money home", "short_name": APP_NAME,
        "description": TX["en"]["tagline"],
        "start_url": "/", "scope": "/", "display": "standalone",
        "background_color": "#07111f", "theme_color": "#07111f",
        "icons": [
            {"src": "/icon-192.png", "sizes": "192x192", "type": "image/png", "purpose": "any maskable"},
            {"src": "/icon-512.png", "sizes": "512x512", "type": "image/png", "purpose": "any maskable"},
        ],
    }
    return Response(json.dumps(data), mimetype="application/manifest+json")


SERVICE_WORKER = """
const CACHE = "remittance-brand-v2";
const OFFLINE = "<!doctype html><meta charset='utf-8'><meta name='viewport' content='width=device-width,initial-scale=1'>" +
  "<body style='font-family:system-ui;padding:24px'><h2>No internet</h2>" +
  "<p>Connect to the internet and try again.</p></body>";
self.addEventListener("install", e => { self.skipWaiting(); });
self.addEventListener("activate", e => { e.waitUntil(self.clients.claim()); });
self.addEventListener("push", e => {
  let data = {}; try { data = e.data.json(); } catch (_) {}
  e.waitUntil(self.registration.showNotification(data.title || "FlashRemit", {
    body: data.body || "You have a new update.", icon: "/icon-192.png", badge: "/icon-192.png",
    data: {url: data.url || "/"}
  }));
});
self.addEventListener("notificationclick", e => {
  e.notification.close(); e.waitUntil(clients.openWindow(e.notification.data.url || "/"));
});
self.addEventListener("fetch", e => {
  if (e.request.method !== "GET") return;
  e.respondWith(
    fetch(e.request).then(res => {
      if (res.ok && e.request.url.includes("/icon-")) {
        const copy = res.clone();
        caches.open(CACHE).then(c => c.put(e.request, copy));
      }
      return res;
    }).catch(() =>
      caches.match(e.request).then(hit => hit ||
        new Response(OFFLINE, {headers: {"Content-Type": "text/html"}}))
    )
  );
});
"""


@app.route("/sw.js")
def service_worker():
    return Response(SERVICE_WORKER, mimetype="application/javascript",
                    headers={"Service-Worker-Allowed": "/", "Cache-Control": "no-cache"})


# ===== CALCULATORS AND BANKS PAGES =====
UAE_BANKS = """First Abu Dhabi Bank|Emirates NBD|Abu Dhabi Commercial Bank|Dubai Islamic Bank|Mashreq|Abu Dhabi Islamic Bank
Commercial Bank of Dubai|RAKBANK|Emirates Islamic|Sharjah Islamic Bank|National Bank of Fujairah|National Bank of Umm Al Qaiwain
Bank of Sharjah|United Arab Bank|InvestBank|Commercial Bank International|Ajman Bank|Al Hilal Bank|Al Masraf|Emirates Investment Bank
Wio Bank|Al Maryah Community Bank|Ruya|HSBC|Standard Chartered|Citibank|Habib Bank Ltd (HBL)|Habib Bank AG Zurich|United Bank Ltd (UBL)
Bank of Baroda|Arab Bank|Banque Misr|National Bank of Bahrain|National Bank of Oman|National Bank of Kuwait|Doha Bank
Saudi National Bank|Bank Melli Iran|Bank Saderat Iran|Rafidain Bank|Janata Bank|El Nilein Bank|Arab African International Bank
BNP Paribas|Credit Agricole|Al Khaliji France|Deutsche Bank"""

PK_BANKS = """National Bank of Pakistan|Bank of Punjab|Sindh Bank|Bank of Khyber|First Women Bank|Zarai Taraqiati Bank
Punjab Provincial Cooperative Bank|Habib Bank Ltd (HBL)|United Bank Ltd (UBL)|MCB Bank|Allied Bank|Bank Alfalah|Bank AL Habib
Askari Bank|Habib Metropolitan Bank|Faysal Bank|Meezan Bank|BankIslami|Dubai Islamic Bank Pakistan|Al Baraka Bank
MCB Islamic Bank|Soneri Bank|JS Bank|Bank Makramah|Samba Bank|Standard Chartered Pakistan|Citibank|Deutsche Bank|ICBC
Bank of China|Easypaisa Digital Bank|Mashreq Bank Pakistan"""

def split_banks(s):
    return sorted(s.replace("\n", "|").split("|"))

EXTRA_PAGE = """<!doctype html><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>Flash Remit</title><style>
body{margin:0;background:#08213f;color:#eef6ff;font:16px system-ui,sans-serif}
main{max-width:720px;margin:auto;padding:16px}a{color:#1de0c0;margin-right:16px}
section{border:1px solid #1d5a7a;border-radius:16px;padding:16px;margin:16px 0}
h2{margin:0 0 8px;font-size:20px}label{display:block;margin-top:10px;font-size:14px}
input,select{box-sizing:border-box;width:100%;padding:12px;border-radius:10px;border:1px solid #2a6a90;background:#0f2b4f;color:#fff;font-size:16px}
output{display:block;margin-top:12px;font-size:20px;font-weight:700;color:#35e8a0}
li{padding:6px 0}small{color:#a9c4dc}</style>
<main><nav><a href="/">Home</a><a href="/tools">Calculators</a><a href="/banks">Banks</a></nav>"""

TOOLS_PAGE = EXTRA_PAGE + """<h1>Calculators</h1>
<small>Mid-market rates {{ date }}. Banks and exchanges usually give a lower rate and may add a fee.</small>
{% if not rates %}<p>Rates are unavailable right now. Please reload in a minute.</p>{% else %}
<section><h2>Send from any country</h2>
<label>From<select id="f"></select></label><label>To<select id="t"></select></label>
<label>You send<input id="a" type="number" value="1000" min="0"></label><output id="o1"></output></section>
<section><h2>They need to receive</h2><label>Amount they need<input id="n" type="number" min="0"></label><output id="o2"></output></section>
<section><h2>Check two offers</h2><small>Type the rate and fee each provider shows you.</small>
<label>Offer A rate<input id="r1" type="number" step="any"></label><label>Offer A fee<input id="e1" type="number" value="0"></label>
<label>Offer B rate<input id="r2" type="number" step="any"></label><label>Offer B fee<input id="e2" type="number" value="0"></label>
<output id="o3"></output></section>
<script>
const R={{ rates|tojson }}, $=i=>document.getElementById(i), v=i=>parseFloat($(i).value);
const names=new Intl.DisplayNames(['en'],{type:'currency'}), regions=new Intl.DisplayNames(['en'],{type:'region'});
for(const c of Object.keys(R).sort()){
  let place=''; try{place=regions.of(c.slice(0,2))}catch(e){}
  if(c==='EUR')place='Eurozone'; if(c.startsWith('X'))place='';
  for(const s of ['f','t']) $(s).add(new Option((place?place+' - ':'')+names.of(c)+' ('+c+')',c));
}
const p=new URLSearchParams(location.search);
$('f').value=R[p.get('f')]?p.get('f'):'AED'; $('t').value=R[p.get('t')]?p.get('t'):'INR';
if(p.get('a'))$('a').value=p.get('a');
const money=(x,c)=>x.toLocaleString('en',{maximumFractionDigits:2})+' '+c;
function go(){
  const f=$('f').value,t=$('t').value,m=R[t]/R[f],a=v('a'),n=v('n');
  $('o1').textContent=a>0?money(a*m,t)+'  (1 '+f+' = '+m.toFixed(4)+' '+t+')':'';
  $('o2').textContent=n>0?'You send about '+money(n/m,f):'';
  const q=[1,2].map(i=>(a-v('e'+i))*v('r'+i));
  $('o3').textContent=q.every(x=>x>0)?(q[0]===q[1]?'Both give the same':'Offer '+(q[0]>q[1]?'A':'B')+' gives '+money(Math.abs(q[0]-q[1]),t)+' more'):'';
}
document.addEventListener('input',go); go();
</script>{% endif %}</main>"""

BANKS_PAGE = EXTRA_PAGE + """<h1>Banks in the UAE and Pakistan</h1>
<input id="s" placeholder="Search a bank" aria-label="Search a bank">
{% for title, items in groups %}<section><h2>{{ title }}</h2><ul>{% for b in items %}<li>{{ b }}</li>{% endfor %}</ul></section>{% endfor %}
<small>For information only, not a partnership. Check current licences with the
<a href="https://www.centralbank.ae">UAE Central Bank</a> or <a href="https://www.sbp.org.pk">State Bank of Pakistan</a>.</small>
<script>document.getElementById('s').oninput=e=>{for(const li of document.querySelectorAll('li'))
li.hidden=!li.textContent.toLowerCase().includes(e.target.value.toLowerCase())}</script></main>"""

@app.route("/tools")
def tools():
    r, live, d = get_rates()
    if not live:
        r = {}            # never show the rough backup numbers here
    return render_template_string(TOOLS_PAGE, rates=r, date=d)

@app.route("/banks")
def banks():
    return render_template_string(BANKS_PAGE, groups=[("United Arab Emirates", split_banks(UAE_BANKS)), ("Pakistan", split_banks(PK_BANKS))])


if __name__ == "__main__":
    if "DEV_CODES" not in os.environ:
        DEV_CODES = True          # running on your own device: show sign-in codes in the terminal
    if "ENABLE_LOGIN" not in os.environ:
        LOGIN_ENABLED = True      # on your own device Sign in is on, so you can test it
    app.run(host="0.0.0.0", port=5000, debug=False)
