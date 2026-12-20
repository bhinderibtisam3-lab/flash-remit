"""
Flash Remit - compare ways to send money home, from the UAE and other countries
Run:  python3 app.py
Then open http://127.0.0.1:5000

WHAT IS IN THIS FILE
  1. Settings you should change (name, contact email, affiliate links)
  2. Countries, providers, fees (VERIFIED = real, everything else = Estimate)
  3. Exchange rates (two free sources, updated about once a day)
  4. Sign in with email or phone (one-time code), account page
  5. Pages (look and words in English, Hindi, Urdu, Arabic, Tagalog)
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
import math
import os
import random
import re
import secrets
import smtplib
import sqlite3
import ssl
import struct
import time
import urllib.parse
import urllib.request
import zlib
from contextlib import closing
from email.message import EmailMessage
from functools import lru_cache

from flask import (Flask, Response, abort, g, redirect, render_template,
                   request, session)
from jinja2 import DictLoader
from markupsafe import Markup

# ===========================================================================
# 1. SETTINGS YOU SHOULD CHANGE
# ===========================================================================
APP_NAME = "Flash Remit"
CONTACT_EMAIL = os.environ.get("CONTACT_EMAIL", "your-email@example.com")   # set CONTACT_EMAIL online
DATA_UPDATED = "19 Dec 2026"                  # change when you update the fees

# YOUR AFFILIATE LINKS ("" = none yet, the official website is used).
# You can use {amount} {cc} {cur} {pay} inside a link, they are filled in.
LINKS = {
    "Remitly": "", "Western Union": "", "Al Ansari Exchange": "",
    "LuLu Exchange": "", "Lari Exchange": "", "MoneyGram": "",
    "GCC Exchange": "", "Al Fardan Exchange": "",
    "Emirates NBD DirectRemit": "", "TapTap Send": "", "Careem Pay": "",
    "Wise": "", "WorldRemit": "",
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
    "Wise": "https://wise.com/", "WorldRemit": "https://www.worldremit.com/",
}

# Languages: code, name shown in the menu. Urdu and Arabic are written right to left.
LANGS = [("en", "English"), ("ar", "العربية"), ("hi", "हिन्दी"), ("ur", "اردو"), ("tl", "Tagalog")]
RTL_LANGS = {"ar", "ur"}

HERE = os.path.dirname(os.path.abspath(__file__))
DB_PATH = os.environ.get("DB_PATH", os.path.join(HERE, "flashremit.db"))
DEV_CODES = os.environ.get("DEV_CODES") == "1"
LOGIN_ENABLED = os.environ.get("ENABLE_LOGIN") == "1"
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
    C("IN", "INR", "India", "भारत", "بھارت"),
    C("PK", "PKR", "Pakistan", "पाकिस्तान", "پاکستان"),
    C("PH", "PHP", "Philippines", "फिलीपींस", "فلپائن", "Pilipinas"),
    C("BD", "BDT", "Bangladesh", "बांग्लादेश", "بنگلہ دیش"),
    C("EG", "EGP", "Egypt", "मिस्र", "مصر", "Ehipto"),
    C("LK", "LKR", "Sri Lanka", "श्रीलंका", "سری لنکا"),
    C("NP", "NPR", "Nepal", "नेपाल", "نیپال"),
    C("ID", "IDR", "Indonesia", "इंडोनेशिया", "انڈونیشیا"),
    C("JO", "JOD", "Jordan", "जॉर्डन", "اردن"),
    C("MA", "MAD", "Morocco", "मोरक्को", "مراکش"),
    C("TN", "TND", "Tunisia", "ट्यूनीशिया", "تیونس"),
    C("IQ", "IQD", "Iraq", "इराक", "عراق"),
    C("KE", "KES", "Kenya", "केन्या", "کینیا"),
    C("NG", "NGN", "Nigeria", "नाइजीरिया", "نائیجیریا"),
    C("GH", "GHS", "Ghana", "घाना", "گھانا"),
    C("UG", "UGX", "Uganda", "युगांडा", "یوگنڈا"),
    C("TZ", "TZS", "Tanzania", "तंज़ानिया", "تنزانیہ"),
    C("ET", "ETB", "Ethiopia", "इथियोपिया", "ایتھوپیا"),
    C("SN", "XOF", "Senegal", "सेनेगल", "سینیگال"),
    C("CM", "XAF", "Cameroon", "कैमरून", "کیمرون"),
    C("ZA", "ZAR", "South Africa", "दक्षिण अफ्रीका", "جنوبی افریقہ", "Timog Aprika"),
    C("TR", "TRY", "Turkey", "तुर्की", "ترکی"),
    C("CN", "CNY", "China", "चीन", "چین"),
    C("MY", "MYR", "Malaysia", "मलेशिया", "ملائیشیا"),
    C("TH", "THB", "Thailand", "थाईलैंड", "تھائی لینڈ"),
    C("VN", "VND", "Vietnam", "वियतनाम", "ویتنام"),
    C("SG", "SGD", "Singapore", "सिंगापुर", "سنگاپور"),
    C("KR", "KRW", "South Korea", "दक्षिण कोरिया", "جنوبی کوریا", "Timog Korea"),
    C("JP", "JPY", "Japan", "जापान", "جاپان", "Hapon"),
    C("GB", "GBP", "United Kingdom", "यूनाइटेड किंगडम", "برطانیہ"),
    C("US", "USD", "United States", "अमेरिका", "امریکہ"),
    C("CA", "CAD", "Canada", "कनाडा", "کینیڈا"),
    C("AU", "AUD", "Australia", "ऑस्ट्रेलिया", "آسٹریلیا"),
    C("NZ", "NZD", "New Zealand", "न्यूज़ीलैंड", "نیوزی لینڈ"),
    C("DE", "EUR", "Germany", "जर्मनी", "جرمنی", "Alemanya"),
    C("FR", "EUR", "France", "फ्रांस", "فرانس", "Pransya"),
    C("IT", "EUR", "Italy", "इटली", "اٹلی"),
    C("ES", "EUR", "Spain", "स्पेन", "اسپین", "Espanya"),
    C("NL", "EUR", "Netherlands", "नीदरलैंड", "نیدرلینڈز"),
    C("IE", "EUR", "Ireland", "आयरलैंड", "آئرلینڈ"),
    C("PL", "PLN", "Poland", "पोलैंड", "پولینڈ"),
    C("RO", "RON", "Romania", "रोमानिया", "رومانیہ"),
    C("RU", "RUB", "Russia", "रूस", "روس", "Rusya"),
    C("UA", "UAH", "Ukraine", "यूक्रेन", "یوکرین"),
    C("GE", "GEL", "Georgia", "जॉर्जिया", "جارجیا"),
    C("AM", "AMD", "Armenia", "आर्मेनिया", "آرمینیا"),
    C("AZ", "AZN", "Azerbaijan", "अज़रबैजान", "آذربائیجان"),
    C("KZ", "KZT", "Kazakhstan", "कज़ाखस्तान", "قازقستان"),
    C("UZ", "UZS", "Uzbekistan", "उज़्बेकिस्तान", "ازبکستان"),
    C("BR", "BRL", "Brazil", "ब्राज़ील", "برازیل", "Brasil"),
    C("MX", "MXN", "Mexico", "मेक्सिको", "میکسیکو"),
    # More countries (English names; add translations the same way as above)
    C("SA", "SAR", "Saudi Arabia", "सऊदी अरब", "سعودی عرب"),
    C("KW", "KWD", "Kuwait", "कुवैत", "کویت"),
    C("OM", "OMR", "Oman", "ओमान", "عمان"),
    C("BH", "BHD", "Bahrain", "बहरीन", "بحرین"),
    C("QA", "QAR", "Qatar", "क़तर", "قطر"),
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
    C("MV", "MVR", "Maldives", "मालदीव", "مالدیپ"),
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

# Arabic country names. Any country missing here falls back to its English name.
AR_NAMES = {
    "IN": "الهند", "PK": "باكستان", "PH": "الفلبين", "BD": "بنغلاديش", "EG": "مصر",
    "LK": "سريلانكا", "NP": "نيبال", "ID": "إندونيسيا", "JO": "الأردن", "MA": "المغرب",
    "TN": "تونس", "IQ": "العراق", "KE": "كينيا", "NG": "نيجيريا", "GH": "غانا",
    "UG": "أوغندا", "TZ": "تنزانيا", "ET": "إثيوبيا", "SN": "السنغال", "CM": "الكاميرون",
    "ZA": "جنوب أفريقيا", "TR": "تركيا", "CN": "الصين", "MY": "ماليزيا", "TH": "تايلاند",
    "VN": "فيتنام", "SG": "سنغافورة", "KR": "كوريا الجنوبية", "JP": "اليابان",
    "GB": "المملكة المتحدة", "US": "الولايات المتحدة", "CA": "كندا", "AU": "أستراليا",
    "NZ": "نيوزيلندا", "DE": "ألمانيا", "FR": "فرنسا", "IT": "إيطاليا", "ES": "إسبانيا",
    "NL": "هولندا", "IE": "أيرلندا", "PL": "بولندا", "RO": "رومانيا", "RU": "روسيا",
    "UA": "أوكرانيا", "GE": "جورجيا", "AM": "أرمينيا", "AZ": "أذربيجان", "KZ": "كازاخستان",
    "UZ": "أوزبكستان", "BR": "البرازيل", "MX": "المكسيك", "SA": "السعودية", "KW": "الكويت",
    "OM": "عُمان", "BH": "البحرين", "QA": "قطر", "DZ": "الجزائر", "RW": "رواندا",
    "ZM": "زامبيا", "MZ": "موزمبيق", "AO": "أنغولا", "CI": "ساحل العاج", "MG": "مدغشقر",
    "MU": "موريشيوس", "BW": "بوتسوانا", "NA": "ناميبيا", "KH": "كمبوديا", "LA": "لاوس",
    "MV": "المالديف", "BT": "بوتان", "MN": "منغوليا", "TW": "تايوان", "HK": "هونغ كونغ",
    "BN": "بروناي", "SE": "السويد", "NO": "النرويج", "DK": "الدنمارك", "CH": "سويسرا",
    "CZ": "التشيك", "HU": "المجر", "BG": "بلغاريا", "RS": "صربيا", "MD": "مولدوفا",
    "KG": "قيرغيزستان", "TJ": "طاجيكستان", "AR": "الأرجنتين", "CL": "تشيلي",
    "CO": "كولومبيا", "PE": "بيرو", "JM": "جامايكا", "PT": "البرتغال", "GR": "اليونان",
    "BE": "بلجيكا", "AT": "النمسا", "FI": "فنلندا",
}
for _k, _c in COUNTRIES.items():
    _c["name"]["ar"] = AR_NAMES.get(_k, _c["name"]["en"])


def flag(code):
    """Flag emoji for a 2-letter country code (EU gives the European flag)."""
    if len(code) == 2 and code.isalpha():
        return "".join(chr(0x1F1E6 + ord(ch) - 65) for ch in code.upper())
    return ""


app.jinja_env.globals["flag"] = flag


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

# --- SEND FROM OTHER COUNTRIES --------------------------------------------
# We have fee data only for the UAE. For other countries we show the live mid-market
# rate and the providers that serve that country, WITHOUT ranking them.
# Provider lists are cautious: confirm availability in each provider's own app.
def _n(en, hi, ur, tl=None):
    return {"en": en, "hi": hi, "ur": ur, "tl": tl or en}

ORIGINS = {
    "AE": {"cur": "AED", "name": _n("UAE (Dubai)", "\u0938\u0902\u092f\u0941\u0915\u094d\u0924 \u0905\u0930\u092c \u0905\u092e\u0940\u0930\u093e\u0924", "\u0645\u062a\u062d\u062f\u06c1 \u0639\u0631\u0628 \u0627\u0645\u0627\u0631\u0627\u062a")},
    "SA": {"cur": "SAR", "name": _n("Saudi Arabia", "\u0938\u090a\u0926\u0940 \u0905\u0930\u092c", "\u0633\u0639\u0648\u062f\u06cc \u0639\u0631\u0628")},
    "QA": {"cur": "QAR", "name": _n("Qatar", "\u0915\u093c\u0924\u0930", "\u0642\u0637\u0631")},
    "KW": {"cur": "KWD", "name": _n("Kuwait", "\u0915\u0941\u0935\u0948\u0924", "\u06a9\u0648\u06cc\u062a")},
    "OM": {"cur": "OMR", "name": _n("Oman", "\u0913\u092e\u093e\u0928", "\u0639\u0645\u0627\u0646")},
    "BH": {"cur": "BHD", "name": _n("Bahrain", "\u092c\u0939\u0930\u0940\u0928", "\u0628\u062d\u0631\u06cc\u0646")},
    "GB": {"cur": "GBP", "name": _n("United Kingdom", "\u092f\u0942\u0915\u0947", "\u0628\u0631\u0637\u0627\u0646\u06cc\u06c1")},
    "US": {"cur": "USD", "name": _n("United States", "\u0905\u092e\u0947\u0930\u093f\u0915\u093e", "\u0627\u0645\u0631\u06cc\u06a9\u06c1")},
    "CA": {"cur": "CAD", "name": _n("Canada", "\u0915\u0928\u093e\u0921\u093e", "\u06a9\u06cc\u0646\u06cc\u0688\u0627")},
    "AU": {"cur": "AUD", "name": _n("Australia", "\u0911\u0938\u094d\u091f\u094d\u0930\u0947\u0932\u093f\u092f\u093e", "\u0622\u0633\u0679\u0631\u06cc\u0644\u06cc\u0627")},
    "EU": {"cur": "EUR", "name": _n("Europe (euro countries)", "\u092f\u0942\u0930\u094b\u092a (\u092f\u0942\u0930\u094b)", "\u06cc\u0648\u0631\u067e (\u06cc\u0648\u0631\u0648)")},
}
_W = ["US", "GB", "CA", "AU", "EU"]
_GULF = ["SA", "QA", "KW", "OM", "BH"]
INTL_PROVIDERS = {
    "Remitly": {"from": _W, "pay": ["debit", "credit", "bank"], "recv": ["bank", "cash", "wallet"],
                "where": ["IN", "PK", "PH", "BD", "EG", "NP"]},
    "Wise": {"from": _W, "pay": ["bank", "debit", "credit"], "recv": ["bank"], "where": "ALL"},
    "WorldRemit": {"from": _W, "pay": ["debit", "credit", "bank"], "recv": ["bank", "cash", "wallet"], "where": "ALL"},
    "TapTap Send": {"from": _W + ["BH"], "pay": ["debit", "credit", "bank"], "recv": ["bank", "wallet"],
                    "where": PROVIDERS["TapTap Send"]["where"]},
    "Western Union": {"from": _W + _GULF, "pay": ["cash", "bank", "debit", "credit"],
                      "recv": ["bank", "cash", "wallet"], "where": "ALL"},
    "MoneyGram": {"from": _W + _GULF, "pay": ["cash", "bank", "debit", "credit"],
                  "recv": ["bank", "cash", "wallet"], "where": "ALL"},
}


def build_intl_rows(origin, country, amount, cur, pay_filter, recv_filter):
    rows = []
    for name, p in INTL_PROVIDERS.items():
        if origin not in p["from"]:
            continue
        if p["where"] != "ALL" and country not in p["where"]:
            continue
        recv = [m for m in p["recv"] if m != "wallet" or country in WALLETS]
        pay = list(p["pay"])
        if recv_filter != "all" and recv_filter not in recv:
            continue
        if pay_filter != "all" and pay_filter not in pay:
            continue
        rows.append({"name": name, "pay": pay, "recv": recv,
                     "link": make_link(name, amount, country, cur, pay[0])})
    return rows

PAY_KEYS = ["cash", "bank", "debit", "credit", "app"]
RECV_KEYS = ["bank", "cash", "wallet"]

# ===========================================================================
# 3. EXCHANGE RATES  (two free sources, about one update per day)
# ===========================================================================
_cache = {"time": 0, "rates": None, "updated": "", "failed": 0}


def fetch_json(url):
    req = urllib.request.Request(url, headers={"User-Agent": "FlashRemit/1.0"})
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
    base = LINKS.get(name) or SITES.get(name) or "#"
    for k, v in (("{amount}", str(int(amount))), ("{cc}", country), ("{cur}", cur), ("{pay}", pay)):
        base = base.replace(k, v)
    return base


SORTS = ("received", "rate", "fee")


def build_rows(amount, country, mid, cur, pay_filter, recv_filter, sort="received"):
    """Rows for sending from the UAE. sort: received (most money), rate (best rate), fee (lowest fee)."""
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
                "link": make_link(name, amount, country, cur, pay), "top": False,
            })
    diff = 0
    if rows:
        best = max(rows, key=lambda r: r["received"])      # the green "Best today" card
        best["top"] = True
        diff = best["received"] - min(r["received"] for r in rows)
    if sort == "rate":
        rows.sort(key=lambda r: (-r["rate"], -r["received"]))
    elif sort == "fee":
        rows.sort(key=lambda r: (r["fee_aed"], -r["received"]))
    else:
        rows.sort(key=lambda r: -r["received"])
    return rows, diff


# Arabic names for the "Send from" list (the other languages were already set above).
AR_ORIGINS = {"AE": "الإمارات (دبي)", "SA": "السعودية", "QA": "قطر", "KW": "الكويت", "OM": "عُمان",
              "BH": "البحرين", "GB": "المملكة المتحدة", "US": "الولايات المتحدة", "CA": "كندا",
              "AU": "أستراليا", "EU": "أوروبا (دول اليورو)"}
for _k, _o in ORIGINS.items():
    _o["name"]["ar"] = AR_ORIGINS.get(_k, _o["name"]["en"])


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
            """)


init_db()


def allow(key, limit, window):
    """Rate limit: True if this key has done fewer than `limit` things in `window` seconds."""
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
    "hi": {"title": "दुबई से पैसे भेजें: सबसे ज़्यादा कौन देता है?",
           "amount": "भेजने की रकम (AED)", "country": "कहाँ भेजना है",
           "pay": "आप कैसे भुगतान करेंगे?", "recv": "उन्हें कैसे मिलेगा?",
           "any": "सभी", "go": "तुलना करें",
           "best": "आज सबसे अच्छा", "fee": "फीस", "rate": "रेट",
           "more": "सबसे खराब विकल्प से ज़्यादा", "send": "इससे भेजें",
           "choose": "चेकआउट पर चुनें", "receives": "उन्हें इस तरह मिल सकता है",
           "mid": "मिड-मार्केट रेट", "est": "अनुमान", "src": "स्रोत",
           "updated": "फीस डेटा अपडेट", "none": "इन चुनावों से कोई प्रोवाइडर नहीं मिला। 'सभी' चुनें।",
           "norate": "इस देश का रेट अभी उपलब्ध नहीं है। बाद में कोशिश करें।",
           "sample": "लाइव रेट उपलब्ध नहीं। सैंपल रेट दिखाए जा रहे हैं।",
           "note": "रेट और फीस अनुमानित हैं और बदलते रहते हैं। भेजने से पहले प्रोवाइडर से जाँच लें। "
                   "हमारे लिंक से साइन अप करने पर हमें कमीशन मिल सकता है।",
           "pm": {"cash": "ब्रांच में कैश", "bank": "बैंक ट्रांसफर", "debit": "डेबिट कार्ड",
                  "credit": "क्रेडिट कार्ड", "app": "ऐप / वॉलेट"},
           "rm": {"bank": "बैंक खाते में", "cash": "कैश पिकअप", "wallet": "मोबाइल वॉलेट"}},
    "ur": {"title": "دبئی سے پیسے بھیجیں: سب سے زیادہ کون دیتا ہے؟",
           "amount": "بھیجنے کی رقم (AED)", "country": "کہاں بھیجنا ہے",
           "pay": "آپ کیسے ادائیگی کریں گے؟", "recv": "انہیں کیسے ملے گا؟",
           "any": "سب", "go": "موازنہ کریں",
           "best": "آج کا بہترین", "fee": "فیس", "rate": "ریٹ",
           "more": "بدترین آپشن سے زیادہ", "send": "اس سے بھیجیں",
           "choose": "چیک آؤٹ پر منتخب کریں", "receives": "انہیں اس طرح مل سکتا ہے",
           "mid": "مڈ مارکیٹ ریٹ", "est": "اندازہ", "src": "ماخذ",
           "updated": "فیس ڈیٹا اپ ڈیٹ", "none": "ان انتخابات سے کوئی پروائیڈر نہیں ملا۔ 'سب' چنیں۔",
           "norate": "اس ملک کا ریٹ ابھی دستیاب نہیں۔ بعد میں کوشش کریں۔",
           "sample": "لائیو ریٹ دستیاب نہیں۔ نمونہ ریٹ دکھائے جا رہے ہیں۔",
           "note": "ریٹ اور فیس اندازے ہیں اور بدلتے رہتے ہیں۔ بھیجنے سے پہلے پروائیڈر سے تصدیق کریں۔ "
                   "ہمارے لنک سے سائن اپ پر ہمیں کمیشن مل سکتا ہے۔",
           "pm": {"cash": "برانچ میں کیش", "bank": "بینک ٹرانسفر", "debit": "ڈیبٹ کارڈ",
                  "credit": "کریڈٹ کارڈ", "app": "ایپ / والیٹ"},
           "rm": {"bank": "بینک اکاؤنٹ میں", "cash": "کیش پک اپ", "wallet": "موبائل والیٹ"}},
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
    "hi": {"tagline": "घर पैसे भेजने का सबसे अच्छा रेट खोजें",
           "signin": "साइन इन", "account": "मेरा अकाउंट", "signout": "साइन आउट",
           "install": "ऐप इंस्टॉल करें",
           "ios_hint": "iPhone पर: Share दबाएँ, फिर Add to Home Screen।",
           "privacy": "प्राइवेसी", "terms": "शर्तें", "contact": "संपर्क",
           "rates_upd": "एक्सचेंज रेट अपडेट",
           "rates_note": "एक्सचेंज रेट सार्वजनिक स्रोतों से आते हैं और दिन में लगभग एक बार अपडेट होते हैं। "
                         "फीस और मार्जिन हमारा अपना डेटा है और पुराना हो सकता है।",
           "login_title": "साइन इन",
           "login_intro": "रेट की तुलना के लिए अकाउंट ज़रूरी नहीं है। अपना देश, रकम और भाषा सेव करना हो तभी साइन इन करें।",
           "ident_label": "ईमेल या फ़ोन नंबर", "send_code": "कोड भेजें",
           "code_title": "अपना कोड डालें", "code_label": "6 अंकों का कोड",
           "code_sent": "हमने कोड भेजा है:", "verify": "जाँचें",
           "other_id": "दूसरा ईमेल या नंबर इस्तेमाल करें",
           "bad_code": "कोड गलत है या पुराना हो गया। फिर कोशिश करें या नया कोड माँगें।",
           "invalid_id": "सही ईमेल, या देश कोड वाला फ़ोन नंबर डालें (जैसे +971501234567)।",
           "too_many": "बहुत ज़्यादा कोशिशें। 10 मिनट रुकें।",
           "send_failed": "कोड नहीं भेज सके। बाद में कोशिश करें।",
           "agree": "आगे बढ़ने पर आप शर्तों और प्राइवेसी पॉलिसी से सहमत हैं।",
           "acc_title": "मेरा अकाउंट", "signed_as": "साइन इन:",
           "acc_intro": "ऐप खोलने पर ये चुनाव इस्तेमाल होंगे।",
           "d_country": "डिफ़ॉल्ट देश", "d_amount": "डिफ़ॉल्ट रकम (AED)",
           "d_pay": "भुगतान का तरीका", "d_recv": "पाने का तरीका", "d_lang": "भाषा",
           "save": "सेव करें", "saved": "सेव हो गया।", "back": "तुलना पर वापस",
           "delete_title": "मेरा अकाउंट हटाएँ",
           "delete_warn": "इससे आपका ईमेल या फ़ोन नंबर और सेव किए चुनाव हट जाएँगे। यह वापस नहीं होगा।",
           "delete_btn": "अकाउंट हटाएँ", "deleted": "आपका अकाउंट हटा दिया गया।"},
    "ur": {"tagline": "گھر پیسے بھیجنے کا بہترین ریٹ تلاش کریں",
           "signin": "سائن ان", "account": "میرا اکاؤنٹ", "signout": "سائن آؤٹ",
           "install": "ایپ انسٹال کریں",
           "ios_hint": "iPhone پر: Share دبائیں، پھر Add to Home Screen۔",
           "privacy": "پرائیویسی", "terms": "شرائط", "contact": "رابطہ",
           "rates_upd": "ایکسچینج ریٹ اپ ڈیٹ",
           "rates_note": "ایکسچینج ریٹ عوامی ذرائع سے آتے ہیں اور دن میں تقریباً ایک بار اپ ڈیٹ ہوتے ہیں۔ "
                         "فیس اور مارجن ہمارا اپنا ڈیٹا ہے اور پرانا ہو سکتا ہے۔",
           "login_title": "سائن ان",
           "login_intro": "ریٹ کے موازنے کے لیے اکاؤنٹ ضروری نہیں۔ اپنا ملک، رقم اور زبان محفوظ کرنا ہو تو سائن ان کریں۔",
           "ident_label": "ای میل یا فون نمبر", "send_code": "کوڈ بھیجیں",
           "code_title": "اپنا کوڈ درج کریں", "code_label": "6 ہندسوں کا کوڈ",
           "code_sent": "ہم نے کوڈ بھیجا ہے:", "verify": "تصدیق کریں",
           "other_id": "دوسرا ای میل یا نمبر استعمال کریں",
           "bad_code": "کوڈ غلط ہے یا پرانا ہو گیا۔ دوبارہ کوشش کریں یا نیا کوڈ منگوائیں۔",
           "invalid_id": "درست ای میل، یا ملک کوڈ کے ساتھ فون نمبر درج کریں (مثلاً +971501234567)۔",
           "too_many": "بہت زیادہ کوششیں۔ 10 منٹ انتظار کریں۔",
           "send_failed": "کوڈ نہیں بھیج سکے۔ بعد میں کوشش کریں۔",
           "agree": "آگے بڑھنے پر آپ شرائط اور پرائیویسی پالیسی سے متفق ہیں۔",
           "acc_title": "میرا اکاؤنٹ", "signed_as": "سائن ان:",
           "acc_intro": "ایپ کھولنے پر یہ انتخاب استعمال ہوں گے۔",
           "d_country": "ڈیفالٹ ملک", "d_amount": "ڈیفالٹ رقم (AED)",
           "d_pay": "ادائیگی کا طریقہ", "d_recv": "وصولی کا طریقہ", "d_lang": "زبان",
           "save": "محفوظ کریں", "saved": "محفوظ ہو گیا۔", "back": "موازنے پر واپس",
           "delete_title": "میرا اکاؤنٹ حذف کریں",
           "delete_warn": "اس سے آپ کا ای میل یا فون نمبر اور محفوظ انتخاب ہٹ جائیں گے۔ یہ واپس نہیں ہو گا۔",
           "delete_btn": "اکاؤنٹ حذف کریں", "deleted": "آپ کا اکاؤنٹ حذف کر دیا گیا۔"},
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


I18N = {
    "en": {"from": "Send from", "title_any": "Send money home from anywhere",
           "i_about": "At the mid-market rate, {a} {oc} is about {b} {dc}. Providers add fees and a margin, so you will receive a little less.",
           "i_norank": "We rank providers only for sending from the UAE, where we have fee data. From other countries, compare the final amount in each app before you send.",
           "i_check": "Check rate with", "i_payby": "You can usually pay by",
           "i_route": "Availability depends on your route and account. Confirm in the provider's app.",
           "i_local": "Local exchange houses and bank apps in your country may also be cheaper.",
           "i_none": "No listed provider matches these choices. Try 'Any'."},
    "hi": {"from": "\u0915\u0939\u093e\u0901 \u0938\u0947 \u092d\u0947\u091c\u0928\u093e \u0939\u0948", "title_any": "\u0915\u0939\u0940\u0902 \u0938\u0947 \u092d\u0940 \u0918\u0930 \u092a\u0948\u0938\u0947 \u092d\u0947\u091c\u0947\u0902",
           "i_about": "\u092e\u093f\u0921-\u092e\u093e\u0930\u094d\u0915\u0947\u091f \u0930\u0947\u091f \u092a\u0930 {a} {oc} \u0932\u0917\u092d\u0917 {b} {dc} \u0915\u0947 \u092c\u0930\u093e\u092c\u0930 \u0939\u0948\u0964 \u092a\u094d\u0930\u094b\u0935\u093e\u0907\u0921\u0930 \u092b\u0940\u0938 \u0914\u0930 \u092e\u093e\u0930\u094d\u091c\u093f\u0928 \u091c\u094b\u0921\u093c\u0924\u0947 \u0939\u0948\u0902, \u0907\u0938\u0932\u093f\u090f \u0906\u092a\u0915\u094b \u0925\u094b\u0921\u093c\u093e \u0915\u092e \u092e\u093f\u0932\u0947\u0917\u093e\u0964",
           "i_norank": "\u0939\u092e \u0938\u093f\u0930\u094d\u092b\u093c UAE \u0938\u0947 \u092d\u0947\u091c\u0928\u0947 \u092a\u0930 \u092a\u094d\u0930\u094b\u0935\u093e\u0907\u0921\u0930 \u0915\u0940 \u0930\u0948\u0902\u0915\u093f\u0902\u0917 \u0915\u0930\u0924\u0947 \u0939\u0948\u0902, \u0915\u094d\u092f\u094b\u0902\u0915\u093f \u0935\u0939\u0940\u0902 \u0915\u093e \u092b\u0940\u0938 \u0921\u0947\u091f\u093e \u0939\u092e\u093e\u0930\u0947 \u092a\u093e\u0938 \u0939\u0948\u0964 \u0926\u0942\u0938\u0930\u0947 \u0926\u0947\u0936\u094b\u0902 \u0938\u0947 \u092d\u0947\u091c\u0928\u0947 \u0938\u0947 \u092a\u0939\u0932\u0947 \u0939\u0930 \u0910\u092a \u092e\u0947\u0902 \u0905\u0902\u0924\u093f\u092e \u0930\u0915\u092e \u0915\u0940 \u0924\u0941\u0932\u0928\u093e \u0915\u0930 \u0932\u0947\u0902\u0964",
           "i_check": "\u0930\u0947\u091f \u0926\u0947\u0916\u0947\u0902:", "i_payby": "\u0906\u092e \u0924\u094c\u0930 \u092a\u0930 \u092d\u0941\u0917\u0924\u093e\u0928 \u0910\u0938\u0947 \u0915\u0930 \u0938\u0915\u0924\u0947 \u0939\u0948\u0902",
           "i_route": "\u0909\u092a\u0932\u092c\u094d\u0927\u0924\u093e \u0906\u092a\u0915\u0947 \u0930\u0942\u091f \u0914\u0930 \u0905\u0915\u093e\u0909\u0902\u091f \u092a\u0930 \u0928\u093f\u0930\u094d\u092d\u0930 \u0915\u0930\u0924\u0940 \u0939\u0948\u0964 \u092a\u094d\u0930\u094b\u0935\u093e\u0907\u0921\u0930 \u0915\u0947 \u0910\u092a \u092e\u0947\u0902 \u092a\u0941\u0937\u094d\u091f\u093f \u0915\u0930\u0947\u0902\u0964",
           "i_local": "\u0906\u092a\u0915\u0947 \u0926\u0947\u0936 \u0915\u0947 \u0932\u094b\u0915\u0932 \u090f\u0915\u094d\u0938\u091a\u0947\u0902\u091c \u0939\u093e\u0909\u0938 \u0914\u0930 \u092c\u0948\u0902\u0915 \u0910\u092a \u092d\u0940 \u0938\u0938\u094d\u0924\u0947 \u0939\u094b \u0938\u0915\u0924\u0947 \u0939\u0948\u0902\u0964",
           "i_none": "\u0907\u0928 \u091a\u0941\u0928\u093e\u0935\u094b\u0902 \u0938\u0947 \u0915\u094b\u0908 \u092a\u094d\u0930\u094b\u0935\u093e\u0907\u0921\u0930 \u0928\u0939\u0940\u0902 \u092e\u093f\u0932\u093e\u0964 '\u0938\u092d\u0940' \u091a\u0941\u0928\u0947\u0902\u0964"},
    "ur": {"from": "\u06a9\u06c1\u0627\u06ba \u0633\u06d2 \u0628\u06be\u06cc\u062c\u0646\u0627 \u06c1\u06d2", "title_any": "\u06a9\u06c1\u06cc\u06ba \u0633\u06d2 \u0628\u06be\u06cc \u06af\u06be\u0631 \u067e\u06cc\u0633\u06d2 \u0628\u06be\u06cc\u062c\u06cc\u06ba",
           "i_about": "\u0645\u0688 \u0645\u0627\u0631\u06a9\u06cc\u0679 \u0631\u06cc\u0679 \u067e\u0631 {a} {oc} \u062a\u0642\u0631\u06cc\u0628\u0627\u064b {b} {dc} \u06a9\u06d2 \u0628\u0631\u0627\u0628\u0631 \u06c1\u06d2\u06d4 \u067e\u0631\u0648\u0648\u0627\u0626\u06cc\u0688\u0631 \u0641\u06cc\u0633 \u0627\u0648\u0631 \u0645\u0627\u0631\u062c\u0646 \u0634\u0627\u0645\u0644 \u06a9\u0631\u062a\u06d2 \u06c1\u06cc\u06ba\u060c \u0627\u0633 \u0644\u06cc\u06d2 \u0622\u067e \u06a9\u0648 \u06a9\u0686\u06be \u06a9\u0645 \u0645\u0644\u06d2 \u06af\u0627\u06d4",
           "i_norank": "\u06c1\u0645 \u0635\u0631\u0641 UAE \u0633\u06d2 \u0628\u06be\u06cc\u062c\u0646\u06d2 \u067e\u0631 \u067e\u0631\u0648\u0648\u0627\u0626\u06cc\u0688\u0631\u0632 \u06a9\u06cc \u062f\u0631\u062c\u06c1 \u0628\u0646\u062f\u06cc \u06a9\u0631\u062a\u06d2 \u06c1\u06cc\u06ba \u06a9\u06cc\u0648\u0646\u06a9\u06c1 \u0648\u06c1\u0627\u06ba \u06a9\u0627 \u0641\u06cc\u0633 \u0688\u06cc\u0679\u0627 \u06c1\u0645\u0627\u0631\u06d2 \u067e\u0627\u0633 \u06c1\u06d2\u06d4 \u062f\u0648\u0633\u0631\u06d2 \u0645\u0645\u0627\u0644\u06a9 \u0633\u06d2 \u0628\u06be\u06cc\u062c\u0646\u06d2 \u0633\u06d2 \u067e\u06c1\u0644\u06d2 \u06c1\u0631 \u0627\u06cc\u067e \u0645\u06cc\u06ba \u0622\u062e\u0631\u06cc \u0631\u0642\u0645 \u06a9\u0627 \u0645\u0648\u0627\u0632\u0646\u06c1 \u06a9\u0631\u06cc\u06ba\u06d4",
           "i_check": "\u0631\u06cc\u0679 \u062f\u06cc\u06a9\u06be\u06cc\u06ba:", "i_payby": "\u0639\u0627\u0645 \u0637\u0648\u0631 \u067e\u0631 \u0627\u062f\u0627\u0626\u06cc\u06af\u06cc \u0627\u0633 \u0637\u0631\u062d \u06c1\u0648 \u0633\u06a9\u062a\u06cc \u06c1\u06d2",
           "i_route": "\u062f\u0633\u062a\u06cc\u0627\u0628\u06cc \u0622\u067e \u06a9\u06d2 \u0631\u0648\u0679 \u0627\u0648\u0631 \u0627\u06a9\u0627\u0624\u0646\u0679 \u067e\u0631 \u0645\u0646\u062d\u0635\u0631 \u06c1\u06d2\u06d4 \u067e\u0631\u0648\u0648\u0627\u0626\u06cc\u0688\u0631 \u06a9\u06cc \u0627\u06cc\u067e \u0645\u06cc\u06ba \u062a\u0635\u062f\u06cc\u0642 \u06a9\u0631\u06cc\u06ba\u06d4",
           "i_local": "\u0622\u067e \u06a9\u06d2 \u0645\u0644\u06a9 \u06a9\u06d2 \u0645\u0642\u0627\u0645\u06cc \u0627\u06cc\u06a9\u0633\u0686\u06cc\u0646\u062c \u06c1\u0627\u0624\u0633 \u0627\u0648\u0631 \u0628\u06cc\u0646\u06a9 \u0627\u06cc\u067e\u0633 \u0628\u06be\u06cc \u0633\u0633\u062a\u06d2 \u06c1\u0648 \u0633\u06a9\u062a\u06d2 \u06c1\u06cc\u06ba\u06d4",
           "i_none": "\u0627\u0646 \u0627\u0646\u062a\u062e\u0627\u0628\u0627\u062a \u0633\u06d2 \u06a9\u0648\u0626\u06cc \u067e\u0631\u0648\u0648\u0627\u0626\u06cc\u0688\u0631 \u0646\u06c1\u06cc\u06ba \u0645\u0644\u0627\u06d4 '\u0633\u0628' \u0645\u0646\u062a\u062e\u0628 \u06a9\u0631\u06cc\u06ba\u06d4"},
    "tl": {"from": "Magpadala mula sa", "title_any": "Magpadala ng pera pauwi mula saanman",
           "i_about": "Sa mid-market rate, ang {a} {oc} ay halos {b} {dc}. May dagdag na fee at margin ang mga provider, kaya mas kaunti ang matatanggap ninyo.",
           "i_norank": "Nagra-rank lang kami ng mga provider para sa pagpapadala mula sa UAE, kung saan may fee data kami. Mula sa ibang bansa, ihambing ang final na halaga sa bawat app bago magpadala.",
           "i_check": "Tingnan ang rate sa", "i_payby": "Karaniwang pwedeng magbayad sa pamamagitan ng",
           "i_route": "Nakadepende ang availability sa inyong ruta at account. Kumpirmahin sa app ng provider.",
           "i_local": "Maaaring mas mura rin ang mga lokal na exchange house at bank app sa inyong bansa.",
           "i_none": "Walang provider na tumutugma sa mga napiling ito. Subukan ang 'Lahat'."},
}



# ---- Arabic ---------------------------------------------------------------
T["ar"] = {
    "title": "أرسل الأموال من دبي: من يمنحك أكثر؟",
    "amount": "المبلغ المراد إرساله (AED)", "country": "الإرسال إلى",
    "pay": "كيف ستدفع؟", "recv": "كيف سيستلمون؟",
    "any": "الكل", "go": "قارن",
    "best": "الأفضل اليوم", "fee": "الرسوم", "rate": "السعر",
    "more": "أكثر من أسوأ خيار", "send": "أرسل عبر",
    "choose": "عند الدفع اختر", "receives": "يمكنهم الاستلام عبر",
    "mid": "سعر السوق المتوسط", "est": "تقدير", "src": "المصدر",
    "updated": "تاريخ تحديث الرسوم", "none": "لا يوجد مزود يطابق هذه الخيارات. جرّب «الكل».",
    "norate": "سعر الصرف غير متاح لهذا البلد حاليًا. حاول لاحقًا.",
    "sample": "الأسعار المباشرة غير متاحة. يتم عرض أسعار تجريبية.",
    "note": "الأسعار والرسوم تقديرية وتتغير باستمرار. تحقق من المزود قبل الإرسال. "
            "قد نحصل على عمولة إذا سجلت عبر روابطنا.",
    "pm": {"cash": "نقدًا في الفرع", "bank": "تحويل بنكي", "debit": "بطاقة خصم",
           "credit": "بطاقة ائتمان", "app": "تطبيق / محفظة"},
    "rm": {"bank": "إيداع بنكي", "cash": "استلام نقدي", "wallet": "محفظة جوال"},
}
TX["ar"] = {
    "tagline": "اعثر على أفضل سعر لإرسال الأموال إلى بلدك",
    "signin": "تسجيل الدخول", "account": "حسابي", "signout": "تسجيل الخروج",
    "install": "تثبيت التطبيق",
    "ios_hint": "على iPhone: اضغط مشاركة ثم إضافة إلى الشاشة الرئيسية.",
    "privacy": "الخصوصية", "terms": "الشروط", "contact": "اتصل بنا",
    "rates_upd": "تحديث أسعار الصرف",
    "rates_note": "تأتي أسعار الصرف من مصادر عامة وتُحدَّث نحو مرة يوميًا. "
                  "الرسوم والهوامش بياناتنا الخاصة وقد تكون قديمة.",
    "login_title": "تسجيل الدخول",
    "login_intro": "لا تحتاج إلى حساب لمقارنة الأسعار. سجّل الدخول فقط إذا أردت حفظ بلدك والمبلغ واللغة.",
    "ident_label": "البريد الإلكتروني أو رقم الهاتف",
    "send_code": "إرسال الرمز", "code_title": "أدخل الرمز", "code_label": "رمز من 6 أرقام",
    "code_sent": "أرسلنا رمزًا إلى",
    "dev_note": "وضع الاختبار: يظهر الرمز في الطرفية التي يعمل فيها التطبيق.",
    "verify": "تحقق", "other_id": "استخدم بريدًا أو رقمًا آخر",
    "bad_code": "الرمز خاطئ أو منتهي. حاول مرة أخرى أو اطلب رمزًا جديدًا.",
    "invalid_id": "أدخل بريدًا إلكترونيًا صحيحًا أو رقم هاتف مع رمز الدولة (مثل +971501234567).",
    "too_many": "محاولات كثيرة. يرجى الانتظار 10 دقائق.",
    "send_failed": "تعذر إرسال الرمز. حاول لاحقًا.",
    "unavailable": "تسجيل الدخول بهذه الطريقة غير متاح بعد. جرّب الطريقة الأخرى.",
    "agree": "بالمتابعة فإنك توافق على الشروط وسياسة الخصوصية.",
    "acc_title": "حسابي", "signed_as": "تم تسجيل الدخول باسم",
    "acc_intro": "ستُستخدم هذه الخيارات عند فتح التطبيق.",
    "d_country": "الدولة الافتراضية", "d_amount": "المبلغ الافتراضي (AED)",
    "d_pay": "طريقة الدفع الافتراضية", "d_recv": "طريقة الاستلام الافتراضية", "d_lang": "اللغة",
    "save": "حفظ", "saved": "تم الحفظ.", "back": "العودة إلى المقارنة",
    "delete_title": "حذف حسابي",
    "delete_warn": "سيؤدي هذا إلى حذف بريدك الإلكتروني أو رقم هاتفك وخياراتك المحفوظة. لا يمكن التراجع عن ذلك.",
    "delete_btn": "حذف الحساب", "deleted": "تم حذف حسابك.",
}
I18N["ar"] = {
    "from": "الإرسال من", "title_any": "أرسل الأموال إلى بلدك من أي مكان",
    "i_about": "بسعر السوق المتوسط، يعادل {a} {oc} نحو {b} {dc}. يضيف المزودون رسومًا وهامشًا، لذا ستستلم مبلغًا أقل قليلًا.",
    "i_norank": "نرتّب المزودين فقط عند الإرسال من الإمارات حيث تتوفر لدينا بيانات الرسوم. عند الإرسال من دول أخرى، قارن المبلغ النهائي في كل تطبيق قبل الإرسال.",
    "i_check": "تحقق من السعر عبر", "i_payby": "يمكنك عادةً الدفع عبر",
    "i_route": "التوفر يعتمد على مسارك وحسابك. تأكد من ذلك في تطبيق المزود.",
    "i_local": "قد تكون بيوت الصرافة المحلية وتطبيقات البنوك في بلدك أرخص أيضًا.",
    "i_none": "لا يوجد مزود مدرج يطابق هذه الخيارات. جرّب «الكل».",
}

# Small gaps in the older Hindi / Urdu / Tagalog sign-in texts (they fell back to English).
TX["hi"].update({
    "dev_note": "टेस्ट मोड: कोड उस टर्मिनल में दिखता है जहाँ ऐप चल रहा है।",
    "unavailable": "इस तरीके से साइन इन अभी उपलब्ध नहीं है। दूसरा तरीका आज़माएँ।",
})
TX["ur"].update({
    "dev_note": "ٹیسٹ موڈ: کوڈ اسی ٹرمینل میں دکھایا جاتا ہے جہاں ایپ چل رہی ہے۔",
    "unavailable": "اس طریقے سے سائن ان ابھی دستیاب نہیں۔ دوسرا طریقہ آزمائیں۔",
})
TX["tl"].update({
    "rates_note": "Galing sa mga pampublikong source ang exchange rate at nag-a-update mga isang beses sa isang araw. "
                  "Sariling data namin ang bayad at margin at maaaring luma na.",
    "invalid_id": "Maglagay ng tamang email, o numero ng telepono na may country code (halimbawa +971501234567).",
    "send_failed": "Hindi namin naipadala ang code. Subukan ulit mamaya.",
    "unavailable": "Hindi pa available ang sign-in sa paraang ito. Subukan ang isa pa.",
    "agree": "Sa pagpapatuloy, sumasang-ayon ka sa Mga Tuntunin at Patakaran sa Privacy.",
    "acc_intro": "Gagamitin ang mga pagpipiliang ito kapag binuksan mo ang app.",
    "d_pay": "Default na paraan ng pagbabayad", "d_recv": "Default na paraan ng pagtanggap",
    "delete_title": "Burahin ang aking account",
    "delete_warn": "Aalisin nito ang iyong email o numero ng telepono at mga naka-save mong pagpipilian. Hindi na ito mababawi.",
    "dev_note": "Test mode: ipinapakita ang code sa terminal kung saan tumatakbo ang app.",
})

# ---- New design words (menu, hero, tabs, feature boxes, About page) -------
D = {
    "en": {"nav_home": "Home", "nav_compare": "Compare Rates", "nav_about": "About", "nav_contact": "Contact",
           "eyebrow": "Send Smarter. Save More.",
           "hero_sub": "Compare international money transfer rates from the UAE and other countries.",
           "b1": "Fresh exchange rates", "b2": "Best deals first", "b3": "Multiple providers",
           "tab1": "Send Money", "tab2": "Compare Rates", "tab3": "Find the Best Deal", "to": "To",
           "f1t": "Fast & Easy", "f1d": "Get results in seconds",
           "f2t": "Trusted Sources", "f2d": "Official provider links",
           "f3t": "Save Money", "f3d": "Find the best rates",
           "f4t": "Mobile Friendly", "f4d": "Access anywhere",
           "f5t": "Free to Use", "f5d": "No account needed",
           "about_h": "About us",
           "about_p1": "{app} is a free comparison tool. It shows what your family can receive when you send money home, "
                       "using live exchange rates and our own data on provider fees.",
           "about_p2": "We do not hold or move your money, and we are not a bank or a money transfer provider. "
                       "Always confirm the final amount with the provider before you send."},
    "ar": {"nav_home": "الرئيسية", "nav_compare": "مقارنة الأسعار", "nav_about": "من نحن", "nav_contact": "اتصل بنا",
           "eyebrow": "أرسل بذكاء. وفّر أكثر.",
           "hero_sub": "قارن أسعار تحويل الأموال الدولية من الإمارات ومن دول أخرى.",
           "b1": "أسعار صرف حديثة", "b2": "أفضل العروض أولًا", "b3": "مزودون متعددون",
           "tab1": "إرسال الأموال", "tab2": "مقارنة الأسعار", "tab3": "اعثر على أفضل عرض", "to": "إلى",
           "f1t": "سريع وسهل", "f1d": "النتائج في ثوانٍ",
           "f2t": "مصادر موثوقة", "f2d": "روابط رسمية للمزودين",
           "f3t": "وفّر المال", "f3d": "اعثر على أفضل الأسعار",
           "f4t": "مناسب للجوال", "f4d": "استخدمه في أي مكان",
           "f5t": "مجاني", "f5d": "لا حاجة لحساب",
           "about_h": "من نحن",
           "about_p1": "{app} أداة مقارنة مجانية. تعرض ما ستستلمه عائلتك عند إرسال الأموال إلى بلدك، "
                       "باستخدام أسعار الصرف المباشرة وبياناتنا الخاصة عن رسوم المزودين.",
           "about_p2": "نحن لا نحتفظ بأموالك ولا نحوّلها، ولسنا بنكًا ولا مزود تحويلات. "
                       "تأكد دائمًا من المبلغ النهائي لدى المزود قبل الإرسال."},
    "hi": {"nav_home": "होम", "nav_compare": "रेट तुलना", "nav_about": "हमारे बारे में", "nav_contact": "संपर्क",
           "eyebrow": "समझदारी से भेजें। ज़्यादा बचाएँ।",
           "hero_sub": "UAE और दूसरे देशों से पैसे भेजने के अंतरराष्ट्रीय रेट की तुलना करें।",
           "b1": "ताज़ा एक्सचेंज रेट", "b2": "सबसे अच्छे डील पहले", "b3": "कई प्रोवाइडर",
           "tab1": "पैसे भेजें", "tab2": "रेट तुलना", "tab3": "सबसे अच्छा डील खोजें", "to": "कहाँ",
           "f1t": "तेज़ और आसान", "f1d": "सेकंडों में नतीजे",
           "f2t": "भरोसेमंद स्रोत", "f2d": "आधिकारिक प्रोवाइडर लिंक",
           "f3t": "पैसे बचाएँ", "f3d": "सबसे अच्छे रेट खोजें",
           "f4t": "मोबाइल फ्रेंडली", "f4d": "कहीं भी इस्तेमाल करें",
           "f5t": "मुफ़्त", "f5d": "अकाउंट की ज़रूरत नहीं",
           "about_h": "हमारे बारे में",
           "about_p1": "{app} एक मुफ़्त तुलना टूल है। यह लाइव एक्सचेंज रेट और प्रोवाइडर फीस के हमारे डेटा से दिखाता है कि "
                       "घर पैसे भेजने पर आपके परिवार को कितना मिलेगा।",
           "about_p2": "हम आपका पैसा न रखते हैं न भेजते हैं, और हम बैंक या मनी ट्रांसफर प्रोवाइडर नहीं हैं। "
                       "भेजने से पहले अंतिम रकम प्रोवाइडर से ज़रूर जाँच लें।"},
    "ur": {"nav_home": "ہوم", "nav_compare": "ریٹ کا موازنہ", "nav_about": "ہمارے بارے میں", "nav_contact": "رابطہ",
           "eyebrow": "سمجھداری سے بھیجیں۔ زیادہ بچائیں۔",
           "hero_sub": "UAE اور دوسرے ممالک سے رقم بھیجنے کے بین الاقوامی ریٹس کا موازنہ کریں۔",
           "b1": "تازہ ایکسچینج ریٹ", "b2": "بہترین ڈیلز پہلے", "b3": "متعدد پروائیڈرز",
           "tab1": "پیسے بھیجیں", "tab2": "ریٹ کا موازنہ", "tab3": "بہترین ڈیل تلاش کریں", "to": "کہاں",
           "f1t": "تیز اور آسان", "f1d": "سیکنڈوں میں نتائج",
           "f2t": "قابل اعتماد ذرائع", "f2d": "پروائیڈرز کے سرکاری لنکس",
           "f3t": "پیسے بچائیں", "f3d": "بہترین ریٹ تلاش کریں",
           "f4t": "موبائل فرینڈلی", "f4d": "کہیں بھی استعمال کریں",
           "f5t": "مفت", "f5d": "اکاؤنٹ کی ضرورت نہیں",
           "about_h": "ہمارے بارے میں",
           "about_p1": "{app} ایک مفت موازنہ ٹول ہے۔ یہ لائیو ایکسچینج ریٹ اور پروائیڈر فیس کے ہمارے ڈیٹا سے دکھاتا ہے کہ "
                       "گھر پیسے بھیجنے پر آپ کے گھر والوں کو کتنا ملے گا۔",
           "about_p2": "ہم آپ کا پیسہ نہ رکھتے ہیں نہ بھیجتے ہیں، اور ہم بینک یا منی ٹرانسفر پروائیڈر نہیں ہیں۔ "
                       "بھیجنے سے پہلے حتمی رقم پروائیڈر سے ضرور تصدیق کریں۔"},
    "tl": {"nav_home": "Home", "nav_compare": "Ihambing ang Rates", "nav_about": "Tungkol", "nav_contact": "Contact",
           "eyebrow": "Magpadala nang Matalino. Mag-ipon nang Higit.",
           "hero_sub": "Ihambing ang mga international money transfer rate mula sa UAE at iba pang bansa.",
           "b1": "Bagong exchange rate", "b2": "Pinakamagagandang deal una", "b3": "Maraming provider",
           "tab1": "Magpadala", "tab2": "Ihambing ang Rates", "tab3": "Hanapin ang Pinakamagandang Deal", "to": "Patungo sa",
           "f1t": "Mabilis at Madali", "f1d": "Resulta sa loob ng ilang segundo",
           "f2t": "Mapagkakatiwalaang Source", "f2d": "Opisyal na link ng provider",
           "f3t": "Mag-ipon", "f3d": "Hanapin ang pinakamagandang rate",
           "f4t": "Mobile Friendly", "f4d": "Gamitin kahit saan",
           "f5t": "Libre", "f5d": "Hindi kailangan ng account",
           "about_h": "Tungkol sa amin",
           "about_p1": "Ang {app} ay libreng comparison tool. Ipinapakita nito kung magkano ang matatanggap ng pamilya mo "
                       "kapag nagpadala ka ng pera pauwi, gamit ang live exchange rate at sarili naming data ng bayad ng mga provider.",
           "about_p2": "Hindi namin hawak o inililipat ang pera mo, at hindi kami bangko o money transfer provider. "
                       "Laging kumpirmahin ang final na halaga sa provider bago magpadala."},
}


def texts(lang):
    """All words for one language. Anything missing falls back to English."""
    t = {**T["en"], **TX["en"], **I18N["en"], **D["en"]}
    for table in (T, TX, I18N, D):
        t.update(table.get(lang, {}))
    return t


# ===========================================================================
# HERO PICTURE: night skyline (drawn with code, no image files needed)
# ===========================================================================
def make_skyline():
    rnd = random.Random(7)
    W, H = 1200, 220
    out = ['<svg viewBox="0 0 %d %d" preserveAspectRatio="xMidYMax slice" xmlns="http://www.w3.org/2000/svg">' % (W, H),
           '<defs><linearGradient id="skb" x1="0" y1="0" x2="0" y2="1">'
           '<stop offset="0" stop-color="#15507d"/><stop offset="1" stop-color="#071a33"/></linearGradient>'
           '<linearGradient id="skw" x1="0" y1="0" x2="0" y2="1">'
           '<stop offset="0" stop-color="#18e0c0" stop-opacity=".35"/>'
           '<stop offset="1" stop-color="#18e0c0" stop-opacity="0"/></linearGradient></defs>']
    tower_x = 880
    x = 0
    while x < W:
        w = rnd.randint(22, 42)
        h = rnd.randint(40, 135)
        if abs((x + w / 2) - tower_x) < 36:       # keep space for the tall tower
            x += w + 2
            continue
        top = H - 14 - h
        out.append('<rect x="%d" y="%d" width="%d" height="%d" fill="url(#skb)"/>' % (x, top, w, h + 14))
        for wx in range(x + 5, x + w - 5, 8):
            for wy in range(top + 8, H - 12, 11):
                if rnd.random() < 0.28:
                    colour = rnd.choice(("#ffd27a", "#fff2c4", "#7ff3e1"))
                    out.append('<rect x="%d" y="%d" width="3" height="4" fill="%s" opacity=".8"/>' % (wx, wy, colour))
        x += w + 2
    tx = tower_x
    out.append('<polygon points="%d,%d %d,112 %d,72 %d,32 %d,4 %d,32 %d,72 %d,112 %d,%d" fill="#1b5f8f"/>' % (
        tx - 17, H, tx - 11, tx - 7, tx - 3, tx, tx + 3, tx + 7, tx + 11, tx + 17, H))
    for wy in range(40, H - 14, 12):
        out.append('<rect x="%d" y="%d" width="2" height="3" fill="#ffe9a8" opacity=".85"/>' % (tx - 1, wy))
    out.append('<rect x="0" y="%d" width="%d" height="14" fill="url(#skw)"/>' % (H - 14, W))
    out.append('</svg>')
    return Markup("".join(out))


app.jinja_env.globals["SKYLINE"] = make_skyline()

# ===========================================================================
# PAGE TEMPLATES (look: deep blue + teal, same in every browser theme)
# ===========================================================================
BASE = """<!doctype html>
<html lang="{{ lang }}" dir="{{ 'rtl' if rtl else 'ltr' }}">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1, viewport-fit=cover">
<title>{% block title %}{{ app_name }}{% endblock %}</title>
<meta name="description" content="{{ t.tagline }}">
<link rel="manifest" href="/manifest.webmanifest">
<meta name="theme-color" content="#061326">
<meta name='impact-site-verification' value='55376769-0a45-4999-ade3-937622b29821'>
<meta name="mobile-web-app-capable" content="yes">
<meta name="apple-mobile-web-app-capable" content="yes">
<meta name="apple-mobile-web-app-title" content="{{ app_name }}">
<link rel="icon" href="/icon-192.png">
<link rel="apple-touch-icon" href="/icon-180.png">
<style>
  :root{color-scheme:dark;--ink:#f3f8ff;--muted:#b4c4dc;--line:rgba(76,221,222,.28);--teal:#18e0c0;--mint:#35e99f}
  *{box-sizing:border-box}
  [hidden]{display:none!important}
  html{-webkit-text-size-adjust:100%}
  body{margin:0;min-height:100vh;color:var(--ink);line-height:1.5;
       font-family:system-ui,-apple-system,"Segoe UI",Roboto,"Noto Naskh Arabic","Noto Sans Arabic",Tahoma,sans-serif;
       background:radial-gradient(ellipse at 80% 10%,rgba(14,93,154,.5),transparent 42%),
                  radial-gradient(ellipse at 8% 0%,rgba(20,65,112,.5),transparent 40%),
                  linear-gradient(160deg,#061326,#09264b 55%,#061326) fixed}
  a{color:inherit}
  .wrap{max-width:1180px;margin:0 auto;padding:0 18px 40px}
  header.top{display:flex;flex-wrap:wrap;align-items:center;gap:10px 14px;padding:14px 0;border-bottom:1px solid var(--line)}
  .brand{display:flex;align-items:center;gap:10px;text-decoration:none;font-weight:850;font-size:1.45rem;
         letter-spacing:-.02em;margin-inline-end:auto}
  .brand b{color:var(--teal)}
  .brand img{display:block;border-radius:12px}
  .nav{order:3;width:100%;display:flex;gap:6px;overflow-x:auto;padding-bottom:2px}
  .nav a,.pill{white-space:nowrap;text-decoration:none;color:#eaf5ff;font-weight:600;font-size:.92rem;
               padding:8px 15px;border-radius:999px;border:1px solid transparent}
  .nav a:hover,.nav a.on,.pill:hover,.lang summary:hover{border-color:var(--teal);color:var(--teal)}
  .nav a.on{background:rgba(24,224,192,.12)}
  .pill,.lang summary{border-color:rgba(120,178,221,.3);background:rgba(10,35,68,.7)}
  .hright{display:flex;align-items:center;gap:8px}
  .lang{position:relative}
  .lang summary{list-style:none;cursor:pointer;white-space:nowrap;font-weight:600;font-size:.92rem;
                padding:8px 15px;border-radius:999px;border:1px solid rgba(120,178,221,.3)}
  .lang summary::-webkit-details-marker{display:none}
  .lang .menu{position:absolute;inset-inline-end:0;top:calc(100% + 6px);z-index:30;min-width:150px;background:#0b2545;
              border:1px solid var(--line);border-radius:14px;padding:6px;box-shadow:0 14px 40px rgba(0,0,0,.5)}
  .lang .menu a{display:block;padding:9px 12px;border-radius:10px;text-decoration:none}
  .lang .menu a:hover,.lang .menu a.on{background:rgba(24,224,192,.14);color:var(--teal)}
  @media(min-width:900px){.nav{order:0;width:auto;margin-inline:auto}.brand{margin-inline-end:0}}

  .hero{position:relative;overflow:hidden;margin:20px 0 0;border:1px solid rgba(65,220,222,.22);border-radius:26px;
        padding:30px 20px 150px;min-height:400px;
        background:linear-gradient(180deg,rgba(5,19,39,.55),rgba(7,35,69,.3))}
  .skyline{position:absolute;inset-inline:0;bottom:0;height:190px;pointer-events:none}
  .skyline svg{width:100%;height:100%;display:block}
  .hero-text{position:relative;z-index:2;max-width:640px}
  .eyebrow{display:inline-block;border:1px solid rgba(24,224,192,.6);border-radius:999px;padding:7px 15px;
           color:var(--teal);font-weight:700;font-size:.9rem;background:rgba(5,30,55,.65)}
  .hero h1{font-size:clamp(2.4rem,9vw,4.6rem);line-height:1.04;letter-spacing:-.04em;margin:18px 0 10px}
  .hero h1 span{color:var(--teal)}
  .sub{font-size:clamp(1.05rem,2.8vw,1.4rem);color:#d9e7f7;margin:0;max-width:560px}
  .benefits{display:flex;flex-wrap:wrap;gap:8px 22px;list-style:none;padding:0;margin:20px 0 0;font-weight:650}
  .benefits li:before{content:"✓";color:var(--teal);margin-inline-end:8px}
  .radar{display:none}
  .sweep{transform-origin:200px 200px;animation:spin 7s linear infinite}
  @keyframes spin{to{transform:rotate(360deg)}}
  @media(prefers-reduced-motion:reduce){.sweep{animation:none}}
  @media(min-width:900px){
    .hero{padding:44px 40px 170px;min-height:460px}
    .radar{display:block;position:absolute;inset-inline-end:6%;top:26px;width:min(34%,370px);z-index:1}
    .radar svg{width:100%;display:block}
  }

  .panel{position:relative;z-index:3;margin:-64px 12px 18px;border:1px solid rgba(50,219,213,.45);border-radius:22px;
         background:linear-gradient(135deg,rgba(9,36,69,.97),rgba(7,24,48,.97));box-shadow:0 18px 55px rgba(0,0,0,.35)}
  .tabs{display:flex;gap:6px;padding:8px 10px 0;border-bottom:1px solid var(--line);overflow-x:auto}
  .tab{flex:0 0 auto;width:auto;margin:0;min-height:0;background:transparent;color:#d6e6f7;border:0;
       border-radius:12px 12px 0 0;padding:13px 20px;font-weight:700;font-size:.98rem;box-shadow:none}
  .tab.on{background:linear-gradient(100deg,#13d7c1,#35e99f);color:#05223a}
  .sr{position:absolute;width:1px;height:1px;overflow:hidden;clip:rect(0 0 0 0);margin:0;padding:0;border:0;min-height:0}
  .sform{padding:16px 18px 20px;background:none;border:0;margin:0}
  .grid{display:grid;gap:14px;grid-template-columns:1fr}
  .cta{width:100%;align-self:end}
  @media(min-width:760px){.grid{grid-template-columns:repeat(2,1fr)}}
  @media(min-width:1000px){.grid{grid-template-columns:1fr 1fr 1fr auto}.cta{width:auto;min-width:210px}}

  .features{display:grid;grid-template-columns:repeat(2,1fr);gap:12px;margin:18px 0 22px}
  @media(min-width:900px){.features{grid-template-columns:repeat(5,1fr)}}
  .feat{display:flex;gap:12px;align-items:center;padding:14px;border:1px solid rgba(100,177,211,.2);
        background:rgba(10,34,64,.6);border-radius:16px}
  .feat i{font-style:normal;font-size:1.4rem;width:44px;height:44px;border-radius:50%;display:grid;place-items:center;
          background:rgba(24,224,192,.12);flex:none}
  .feat b{display:block;font-size:.95rem;line-height:1.25}
  .feat span{font-size:.8rem;color:var(--muted);line-height:1.3;display:block}

  h1{font-size:1.7rem;line-height:1.2;margin:10px 0}
  h2{font-size:1.15rem;margin:22px 0 8px}
  .narrow{max-width:640px;margin:26px auto}
  form:not(.sform){background:rgba(10,32,61,.9);border:1px solid rgba(99,160,207,.25);border-radius:17px;padding:18px;margin:14px 0}
  label{display:block;font-size:.88rem;margin:12px 0 6px;color:#d5e4f5;font-weight:650}
  .grid label{margin:0 0 6px}
  input,select{width:100%;min-height:52px;padding:12px 14px;font-size:1rem;border-radius:12px;font-family:inherit;
               border:1px solid rgba(123,171,214,.35);background:#0f2a4e;color:#fff;outline:none}
  option{background:#0f2a4e;color:#fff}
  input:focus,select:focus{border-color:var(--teal);box-shadow:0 0 0 3px rgba(24,224,192,.15)}
  button,.btn,.go{display:inline-flex;align-items:center;justify-content:center;gap:8px;min-height:52px;padding:12px 24px;
                  border:0;border-radius:999px;background:linear-gradient(100deg,#13d7c1,#35e99f);color:#05223a;
                  font-weight:800;font-size:1rem;font-family:inherit;cursor:pointer;text-decoration:none;white-space:nowrap}
  .narrow form button,.narrow>.btn{width:100%;margin-top:14px}
  button.ghost{background:transparent;color:#eaf5ff;border:1px solid var(--line)}
  button.danger{background:#b3261e;color:#fff}
  .installbtn{min-height:0;padding:8px 14px;margin:10px 0 0;font-size:.9rem}

  .cards{display:grid;grid-template-columns:repeat(auto-fill,minmax(300px,1fr));gap:14px;margin:14px 0}
  .card{background:linear-gradient(135deg,rgba(14,43,78,.96),rgba(8,26,51,.96));border:1px solid rgba(111,171,213,.25);
        border-radius:18px;padding:18px;box-shadow:0 12px 30px rgba(0,0,0,.17)}
  .card.best{border-color:var(--teal);box-shadow:0 0 0 1px rgba(24,224,192,.15),0 12px 30px rgba(0,0,0,.25)}
  .tag{background:var(--teal);color:#04243a;font-size:.75rem;padding:4px 11px;border-radius:99px;font-weight:850}
  .est{background:#4a3a10;color:#ffe3a0;font-size:.72rem;padding:3px 9px;border-radius:99px}
  .pm{background:#183c61;color:#dcecff;font-size:.75rem;padding:3px 9px;border-radius:99px}
  .big{font-size:2rem;font-weight:850;color:#35e9c3;margin:8px 0}
  .muted{color:var(--muted);font-size:.88rem}
  .warn{background:rgba(120,83,16,.32);border:1px solid rgba(240,190,70,.3);color:#ffe6aa;padding:11px 14px;
        border-radius:12px;font-size:.9rem;margin:12px 0}
  .ok{background:rgba(22,138,79,.2);border:1px solid rgba(56,194,125,.35);color:#9ff0c1;padding:11px 14px;
      border-radius:12px;font-size:.9rem;margin:12px 0}
  .go{display:flex;margin-top:12px;width:100%}
  footer{margin-top:34px;padding-top:18px;border-top:1px solid rgba(61,220,222,.2);color:#9fb3ce;font-size:.85rem}
  footer a{color:#c7d8ec;margin-inline-end:16px}
  .code{font-size:1.6rem;letter-spacing:.3em;text-align:center}
</style>
</head>
<body><div class="wrap">
<header class="top">
  <a class="brand" href="/?lang={{ lang }}">
    <img src="/logo.svg" width="44" height="44" alt="">
    <span>{{ brand_a }}{% if brand_b %} <b>{{ brand_b }}</b>{% endif %}</span>
  </a>
  <nav class="nav" aria-label="Menu">
    <a href="/?lang={{ lang }}" class="{{ 'on' if request.path == '/' }}">{{ t.nav_home }}</a>
    <a href="/?lang={{ lang }}#compare">{{ t.nav_compare }}</a>
    <a href="/about?lang={{ lang }}" class="{{ 'on' if request.path == '/about' }}">{{ t.nav_about }}</a>
    <a href="mailto:{{ contact }}">{{ t.nav_contact }}</a>
  </nav>
  <div class="hright">
    {% if user %}<a class="pill" href="/account?lang={{ lang }}">{{ t.account }}</a>
    {% elif login_on %}<a class="pill" href="/login?lang={{ lang }}">{{ t.signin }}</a>{% endif %}
    <details class="lang" id="langmenu">
      <summary>&#127760; {{ lang_name }} &#9662;</summary>
      <div class="menu">
        {% for code, label in langs %}<a href="{{ lang_href(code) }}" class="{{ 'on' if code == lang }}">{{ label }}</a>{% endfor %}
      </div>
    </details>
  </div>
</header>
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
  document.addEventListener("click", function (e) {
    var m = document.getElementById("langmenu");
    if (m && m.open && !m.contains(e.target)) m.open = false;
  });
</script>
</body></html>"""

HOME = """{% extends "base.html" %}
{% block title %}{{ app_name }} - {{ t.title }}{% endblock %}
{% block body %}
<section class="hero">
  <div class="skyline" aria-hidden="true">{{ SKYLINE }}</div>
  <div class="hero-text">
    <span class="eyebrow">&#9889; {{ t.eyebrow }}</span>
    <h1>{{ brand_a }}{% if brand_b %} <span>{{ brand_b }}</span>{% endif %}</h1>
    <p class="sub">{{ t.hero_sub }}</p>
    <ul class="benefits"><li>{{ t.b1 }}</li><li>{{ t.b2 }}</li><li>{{ t.b3 }}</li></ul>
  </div>
  <div class="radar" aria-hidden="true">
    <svg viewBox="0 0 400 400" xmlns="http://www.w3.org/2000/svg">
      <defs>
        <linearGradient id="rg" x1="0" y1="0" x2="1" y2="1"><stop offset="0" stop-color="#35e99f"/><stop offset="1" stop-color="#13b8d7"/></linearGradient>
        <linearGradient id="sw" x1="1" y1="1" x2="0" y2="0"><stop offset="0" stop-color="#18e0c0" stop-opacity=".55"/><stop offset="1" stop-color="#18e0c0" stop-opacity="0"/></linearGradient>
        <radialGradient id="rbg" cx=".5" cy=".5" r=".5"><stop offset="0" stop-color="#18e0c0" stop-opacity=".2"/><stop offset="1" stop-color="#18e0c0" stop-opacity="0"/></radialGradient>
      </defs>
      <circle cx="200" cy="200" r="195" fill="url(#rbg)"/>
      <circle cx="200" cy="200" r="150" fill="none" stroke="url(#rg)" stroke-width="9"/>
      <g fill="none" stroke="#18e0c0" stroke-opacity=".35" stroke-width="1.5">
        <circle cx="200" cy="200" r="110"/><circle cx="200" cy="200" r="70"/><circle cx="200" cy="200" r="32"/>
        <line x1="50" y1="200" x2="350" y2="200"/><line x1="200" y1="50" x2="200" y2="350"/>
        <line x1="94" y1="94" x2="306" y2="306"/><line x1="306" y1="94" x2="94" y2="306"/>
      </g>
      <g class="sweep">
        <path d="M200 200 L306 94 A150 150 0 0 0 239 55 Z" fill="url(#sw)"/>
        <line x1="200" y1="200" x2="306" y2="94" stroke="#35e99f" stroke-width="7" stroke-linecap="round"/>
      </g>
      <circle cx="200" cy="200" r="11" fill="#35e99f"/><circle cx="200" cy="200" r="5" fill="#061326"/>
      <g font-family="system-ui,sans-serif" font-size="27" font-weight="800" text-anchor="middle" fill="#fff">
        <g transform="translate(200 50)"><circle r="27" fill="#0a2a4d" stroke="#18e0c0" stroke-width="3"/><text y="9">$</text></g>
        <g transform="translate(70 125)"><circle r="27" fill="#0a2a4d" stroke="#18e0c0" stroke-width="3"/><text y="9">&#8364;</text></g>
        <g transform="translate(330 125)"><circle r="27" fill="#0a2a4d" stroke="#18e0c0" stroke-width="3"/><text y="9">&#163;</text></g>
        <g transform="translate(110 320)"><circle r="27" fill="#0a2a4d" stroke="#18e0c0" stroke-width="3"/><text y="9">&#8377;</text></g>
        <g transform="translate(290 320)"><circle r="27" fill="#0a2a4d" stroke="#18e0c0" stroke-width="3"/><text y="9">&#165;</text></g>
      </g>
    </svg>
  </div>
</section>

<section class="panel" id="compare">
  <form method="get" class="sform">
    <input type="hidden" name="lang" value="{{ lang }}">
    <button type="submit" name="sort" value="{{ sort }}" class="sr" tabindex="-1" aria-hidden="true"></button>
    <div class="tabs">
      <button type="submit" name="sort" value="received" class="tab {{ 'on' if sort == 'received' }}">&#10148; {{ t.tab1 }}</button>
      <button type="submit" name="sort" value="rate" class="tab {{ 'on' if sort == 'rate' }}">&#9783; {{ t.tab2 }}</button>
      <button type="submit" name="sort" value="fee" class="tab {{ 'on' if sort == 'fee' }}">&#9733; {{ t.tab3 }}</button>
    </div>
    <div class="grid" style="margin-top:16px">
      <div>
        <label for="f-from">{{ t['from'] }}</label>
        <select id="f-from" name="from">
          {% for k, o in origins.items() %}<option value="{{ k }}" {{ 'selected' if k == origin }}>{{ flag(k) }} {{ o.name[lang] }} ({{ o.cur }})</option>{% endfor %}
        </select>
      </div>
      <div>
        <label for="f-to">{{ t.to }}</label>
        <select id="f-to" name="country">
          {% for k, c in countries.items() %}<option value="{{ k }}" {{ 'selected' if k == country }}>{{ flag(k) }} {{ c.name[lang] }} ({{ c.code }})</option>{% endfor %}
        </select>
      </div>
      <div>
        <label for="f-amount">{{ t.amount.replace('AED', ocur) }}</label>
        <input id="f-amount" type="number" name="amount" min="1" max="999999999" step="any" value="{{ amount }}" inputmode="decimal" required>
      </div>
      <button type="submit" name="sort" value="{{ sort }}" class="cta">&#128269; {{ t.go }}</button>
      <div>
        <label for="f-pay">{{ t.pay }}</label>
        <select id="f-pay" name="pay">
          <option value="all" {{ 'selected' if pay == 'all' }}>{{ t.any }}</option>
          {% for k in pay_keys %}<option value="{{ k }}" {{ 'selected' if pay == k }}>{{ t.pm[k] }}</option>{% endfor %}
        </select>
      </div>
      <div>
        <label for="f-recv">{{ t.recv }}</label>
        <select id="f-recv" name="recv">
          <option value="all" {{ 'selected' if recv == 'all' }}>{{ t.any }}</option>
          {% for k in recv_keys %}<option value="{{ k }}" {{ 'selected' if recv == k }}>{{ t.rm[k] }}</option>{% endfor %}
        </select>
      </div>
    </div>
  </form>
</section>

<div class="features">
  <div class="feat"><i>&#128640;</i><div><b>{{ t.f1t }}</b><span>{{ t.f1d }}</span></div></div>
  <div class="feat"><i>&#128737;</i><div><b>{{ t.f2t }}</b><span>{{ t.f2d }}</span></div></div>
  <div class="feat"><i>&#128176;</i><div><b>{{ t.f3t }}</b><span>{{ t.f3d }}</span></div></div>
  <div class="feat"><i>&#128241;</i><div><b>{{ t.f4t }}</b><span>{{ t.f4d }}</span></div></div>
  <div class="feat"><i>&#127873;</i><div><b>{{ t.f5t }}</b><span>{{ t.f5d }}</span></div></div>
</div>

{% if not live %}<div class="warn">{{ t.sample }}</div>{% endif %}

{% if mid is none %}
  <div class="warn">{{ t.norate }}</div>
{% elif origin != 'AE' %}
  <p class="muted">{{ t.mid }}: <bdi>1 {{ ocur }} = {{ '%.4f' % mid }} {{ cur }}</bdi>
    {% if rates_date %}&middot; {{ t.rates_upd }}: {{ rates_date }}{% endif %}</p>
  <div class="card best"><div class="big"><bdi>~ {{ '{:,.0f}'.format(about) }} {{ cur }}</bdi></div>
    <div class="muted">{{ about_text }}</div></div>
  <div class="warn">{{ t.i_norank }}</div>
  {% if not irows %}<div class="warn">{{ t.i_none }}</div>{% endif %}
  <div class="cards">
  {% for r in irows %}
  <div class="card">
    <strong>{{ r.name }}</strong>
    <div class="muted">{{ t.i_payby }}: {% for m in r.pay %}{{ t.pm[m] }}{% if not loop.last %}, {% endif %}{% endfor %}</div>
    <div class="muted">{{ t.receives }}:
      {% for m in r.recv %}{{ t.rm[m] }}{% if m == 'wallet' and wallet %} ({{ wallet }}){% endif %}{% if not loop.last %}, {% endif %}{% endfor %}</div>
    <a class="go" href="{{ r.link }}" target="_blank" rel="sponsored noopener">{{ t.i_check }} {{ r.name }} &rarr;</a>
  </div>
  {% endfor %}
  </div>
  <p class="muted">{{ t.i_route }} {{ t.i_local }}</p>
{% else %}
  <p class="muted">{{ t.mid }}: <bdi>1 AED = {{ '%.4f' % mid }} {{ cur }}</bdi>
    {% if rates_date %}&middot; {{ t.rates_upd }}: {{ rates_date }}{% endif %}</p>
  {% if not rows %}<div class="warn">{{ t.none }}</div>{% endif %}
  <div class="cards">
  {% for r in rows %}
  <div class="card {{ 'best' if r.top }}">
    {% if r.top %}<span class="tag">{{ t.best }}</span>{% endif %}
    <strong>{{ r.name }}</strong>
    <span class="pm">{{ t.pm[r.pay] }}</span>
    {% if r.est %}<span class="est">{{ t.est }}</span>{% endif %}
    <div class="big"><bdi>{{ '{:,.0f}'.format(r.received) }} {{ cur }}</bdi></div>
    <div class="muted">{{ t.fee }}: <bdi>{{ '%.2f' % r.fee_aed }} AED</bdi> &middot; {{ t.rate }}: <bdi>{{ '%.4f' % r.rate }}</bdi></div>
    {% if not r.est %}<div class="muted">{{ t.src }}: {{ r.src }}</div>{% endif %}
    <div class="muted">{{ t.receives }}:
      {% for m in r.recv %}{{ t.rm[m] }}{% if m == 'wallet' and wallet %} ({{ wallet }}){% endif %}{% if not loop.last %}, {% endif %}{% endfor %}
    </div>
    {% if r.top and diff > 0 %}
      <div class="muted"><bdi>+{{ '{:,.0f}'.format(diff) }} {{ cur }}</bdi> {{ t.more }}</div>
    {% endif %}
    <a class="go" href="{{ r.link }}" target="_blank" rel="sponsored noopener">{{ t.send }} {{ r.name }} &rarr;</a>
    <div class="muted" style="text-align:center;margin-top:6px">{{ t.choose }}: <b>{{ t.pm[r.pay] }}</b></div>
  </div>
  {% endfor %}
  </div>
{% endif %}

<p class="muted">{{ t.updated }}: {{ updated }}</p>
<p class="muted">{{ t.rates_note }}</p>
<p class="muted">{{ t.note }}</p>
{% endblock %}"""

LOGIN = """{% extends "base.html" %}
{% block title %}{{ t.login_title }} - {{ app_name }}{% endblock %}
{% block body %}
<div class="narrow">
<h1>{{ t.login_title }}</h1>
<p class="muted">{{ t.login_intro }}</p>
{% if error %}<div class="warn">{{ t[error] }}</div>{% endif %}
<form method="post" action="/login?lang={{ lang }}">
  <input type="hidden" name="csrf" value="{{ csrf() }}">
  <label>{{ t.ident_label }}</label>
  <input name="ident" required maxlength="254" autocomplete="username" inputmode="email"
         placeholder="{{ t.ident_ph }}" value="{{ ident or '' }}" dir="ltr">
  <button type="submit">{{ t.send_code }}</button>
  <p class="muted">{{ t.agree }}</p>
</form>
</div>
{% endblock %}"""

VERIFY = """{% extends "base.html" %}
{% block title %}{{ t.code_title }} - {{ app_name }}{% endblock %}
{% block body %}
<div class="narrow">
<h1>{{ t.code_title }}</h1>
<p class="muted">{{ t.code_sent }} <b dir="ltr">{{ ident }}</b></p>
{% if dev %}<div class="warn">{{ t.dev_note }}</div>{% endif %}
{% if error %}<div class="warn">{{ t[error] }}</div>{% endif %}
<form method="post" action="/verify?lang={{ lang }}">
  <input type="hidden" name="csrf" value="{{ csrf() }}">
  <label>{{ t.code_label }}</label>
  <input class="code" name="code" required maxlength="6" minlength="6" inputmode="numeric"
         autocomplete="one-time-code" pattern="[0-9]{6}" dir="ltr">
  <button type="submit">{{ t.verify }}</button>
</form>
<p><a class="muted" href="/login?lang={{ lang }}">{{ t.other_id }}</a></p>
</div>
{% endblock %}"""

ACCOUNT = """{% extends "base.html" %}
{% block title %}{{ t.acc_title }} - {{ app_name }}{% endblock %}
{% block body %}
<div class="narrow">
<h1>{{ t.acc_title }}</h1>
<p class="muted">{{ t.signed_as }} <b dir="ltr">{{ user['email'] or user['phone'] }}</b></p>
{% if saved %}<div class="ok">{{ t.saved }}</div>{% endif %}
<form method="post" action="/account?lang={{ lang }}">
  <input type="hidden" name="csrf" value="{{ csrf() }}">
  <p class="muted">{{ t.acc_intro }}</p>
  <label>{{ t.d_country }}</label>
  <select name="country">
    {% for k, c in countries.items() %}
      <option value="{{ k }}" {{ 'selected' if k == prefs.get('country', 'IN') }}>{{ c.name[lang] }} ({{ c.code }})</option>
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
    {% for code, label in langs %}
      <option value="{{ code }}" {{ 'selected' if prefs.get('lang', lang) == code }}>{{ label }}</option>
    {% endfor %}
  </select>
  <button type="submit">{{ t.save }}</button>
</form>
<a class="btn" href="/?lang={{ lang }}">{{ t.back }}</a>

<form method="post" action="/logout">
  <input type="hidden" name="csrf" value="{{ csrf() }}">
  <button class="ghost" type="submit">{{ t.signout }}</button>
</form>

<form method="post" action="/account/delete">
  <input type="hidden" name="csrf" value="{{ csrf() }}">
  <h2>{{ t.delete_title }}</h2>
  <p class="muted">{{ t.delete_warn }}</p>
  <button class="danger" type="submit">{{ t.delete_btn }}</button>
</form>
</div>
{% endblock %}"""

ABOUT = """{% extends "base.html" %}
{% block title %}{{ t.about_h }} - {{ app_name }}{% endblock %}
{% block body %}
<div class="narrow">
<h1>{{ t.about_h }}</h1>
<p>{{ t.about_p1.replace('{app}', app_name) }}</p>
<p>{{ t.about_p2 }}</p>
<a class="btn" href="/?lang={{ lang }}">{{ t.back }}</a>
</div>
{% endblock %}"""

PRIVACY = """{% extends "base.html" %}
{% block title %}{{ t.privacy }} - {{ app_name }}{% endblock %}
{% block body %}
<div class="narrow" dir="ltr">
<h1>{{ t.privacy }}</h1>
<p class="muted">Last updated: {{ updated }}</p>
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
</div>
{% endblock %}"""

TERMS = """{% extends "base.html" %}
{% block title %}{{ t.terms }} - {{ app_name }}{% endblock %}
{% block body %}
<div class="narrow" dir="ltr">
<h1>{{ t.terms }}</h1>
<p class="muted">Last updated: {{ updated }}</p>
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
</div>
{% endblock %}"""

app.jinja_env.loader = DictLoader({
    "base.html": BASE, "home.html": HOME, "login.html": LOGIN, "verify.html": VERIFY,
    "account.html": ACCOUNT, "about.html": ABOUT, "privacy.html": PRIVACY, "terms.html": TERMS,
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

    brand_a, _, brand_b = APP_NAME.partition(" ")
    return render_template(name, t=texts(lang), lang=lang, rtl=lang in RTL_LANGS, langs=LANGS,
                           lang_name=dict(LANGS).get(lang, "English"),
                           app_name=APP_NAME, brand_a=brand_a, brand_b=brand_b, contact=CONTACT_EMAIL,
                           user=current_user(), updated=DATA_UPDATED, lang_href=lang_href,
                           login_on=LOGIN_ENABLED, **ctx)


@app.before_request
def login_switch():
    """When Sign in is switched off, its pages just go back to the home page."""
    if not LOGIN_ENABLED and request.path in ("/login", "/verify", "/account", "/logout", "/account/delete"):
        return redirect("/")


@app.route("/login", methods=["GET", "POST"])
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
        q("UPDATE users SET prefs=? WHERE id=?", (json.dumps(prefs), user["id"]))
        g.pop("user", None)
        saved = True
    return render("account.html", lang, prefs=user_prefs(), saved=saved,
                  countries=COUNTRIES, pay_keys=PAY_KEYS, recv_keys=RECV_KEYS)


@app.route("/logout", methods=["POST"])
def logout():
    check_csrf()
    session.clear()
    return redirect("/")


@app.route("/account/delete", methods=["POST"])
def delete_account():
    check_csrf()
    user = current_user()
    if user:
        for ident in (user["email"], user["phone"]):
            if ident:
                q("DELETE FROM codes WHERE ident=?", (ident,))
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
    sort = request.args.get("sort")
    if sort not in SORTS:
        sort = "received"
    try:
        amount = float(request.args.get("amount") or prefs.get("amount") or 1000)
        if not (0 < amount < 1e9):          # also rejects nan and inf
            amount = 1000.0
    except (ValueError, TypeError):
        amount = 1000.0

    origin = request.args.get("from") or "AE"
    if origin not in ORIGINS:
        origin = "AE"
    ocur = ORIGINS[origin]["cur"]
    cur = COUNTRIES[country]["code"]
    rates, live, rates_date = get_rates()
    mid = rates.get(cur)
    rows, diff, irows, about, about_text = [], 0, [], 0, ""
    if origin == "AE":
        if mid is not None:
            rows, diff = build_rows(amount, country, mid, cur, pay, recv, sort)
    else:
        # cross rate from the AED-based table; needs live rates for both currencies
        if live and mid is not None and rates.get(ocur):
            mid = mid / rates[ocur]
            about = amount * mid
            about_text = texts(lang)["i_about"].format(a="{:,.0f}".format(amount), oc=ocur,
                                                      b="{:,.0f}".format(about), dc=cur)
            irows = build_intl_rows(origin, country, amount, cur, pay, recv)
        else:
            mid = None

    return render(
        "home.html", lang,
        amount=int(amount) if amount == int(amount) else amount,
        country=country, countries=COUNTRIES, cur=cur, mid=mid,
        rows=rows, diff=diff, live=live, rates_date=rates_date,
        pay=pay, recv=recv, sort=sort, pay_keys=PAY_KEYS, recv_keys=RECV_KEYS,
        wallet=WALLETS.get(country, ""),
        origin=origin, origins=ORIGINS, ocur=ocur, irows=irows, about=about, about_text=about_text,
    )


@app.route("/about")
def about():
    return render("about.html", pick_lang())


# ===========================================================================
# 6. INSTALLABLE APP (PWA): icon, manifest, offline page
# ===========================================================================
BOLT_POINTS = [(0.5704, 0.148), (0.2976, 0.5352), (0.456, 0.5352), (0.3768, 0.852),
               (0.7112, 0.4296), (0.544, 0.4296), (0.6408, 0.148)]
BOLT_TOP = (120, 255, 226)       # bolt colour at the top
BOLT_BOT = (17, 196, 170)        # bolt colour at the bottom
GLOW = (24, 224, 192)


@lru_cache(maxsize=None)
def make_icon(size):
    """Draw the Flash Remit bolt icon as PNG bytes (no extra libraries)."""
    S = float(size)
    px = 1.0 / S
    pts = BOLT_POINTS
    n = len(pts)

    def sdist(u, v):
        best, inside = 9.0, False
        for i in range(n):
            x1, y1 = pts[i]
            x2, y2 = pts[(i + 1) % n]
            dx, dy = x2 - x1, y2 - y1
            t = max(0.0, min(1.0, ((u - x1) * dx + (v - y1) * dy) / (dx * dx + dy * dy)))
            d = math.hypot(u - (x1 + t * dx), v - (y1 + t * dy))
            if d < best:
                best = d
            if (y1 > v) != (y2 > v) and u < (x2 - x1) * (v - y1) / (y2 - y1) + x1:
                inside = not inside
        return -best if inside else best

    raw = bytearray()
    for y in range(size):
        raw.append(0)
        v = (y + 0.5) / S
        for x in range(size):
            u = (x + 0.5) / S
            r = math.hypot(u - 0.5, v - 0.5)
            col = [6 + 5 * v, 19 + 18 * v, 38 + 31 * v]
            d = sdist(u, v)
            g = 0.5 * math.exp(-max(d, 0.0) / 0.07) * max(0.0, 1 - r / 0.62)
            for i in range(3):
                col[i] = col[i] * (1 - g) + GLOW[i] * g
            a = min(1.0, max(0.0, 0.5 - d / px))
            if a > 0:
                f = min(1.0, max(0.0, (v - 0.12) / 0.78))
                fill = [BOLT_TOP[i] + (BOLT_BOT[i] - BOLT_TOP[i]) * f for i in range(3)]
                for i in range(3):
                    col[i] = col[i] * (1 - a) + fill[i] * a
            raw += bytes((int(col[0]), int(col[1]), int(col[2])))

    def chunk(tag, data):
        body = tag + data
        return struct.pack(">I", len(data)) + body + struct.pack(">I", zlib.crc32(body) & 0xFFFFFFFF)

    return (b"\x89PNG\r\n\x1a\n"
            + chunk(b"IHDR", struct.pack(">IIBBBBB", size, size, 8, 2, 0, 0, 0))
            + chunk(b"IDAT", zlib.compress(bytes(raw), 9))
            + chunk(b"IEND", b""))


def _hex(c):
    return "#%02x%02x%02x" % c


LOGO_SVG = (
    '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 100 100">'
    '<defs><linearGradient id="fb" x1="0" y1="0" x2="0" y2="1">'
    '<stop offset="0" stop-color="' + _hex(BOLT_TOP) + '"/><stop offset="1" stop-color="' + _hex(BOLT_BOT) + '"/></linearGradient>'
    '<radialGradient id="fg" cx=".5" cy=".5" r=".6">'
    '<stop offset="0" stop-color="' + _hex(GLOW) + '" stop-opacity=".45"/>'
    '<stop offset="1" stop-color="' + _hex(GLOW) + '" stop-opacity="0"/></radialGradient></defs>'
    '<rect width="100" height="100" rx="22" fill="#061326"/><circle cx="50" cy="50" r="46" fill="url(#fg)"/>'
    '<polygon points="' + " ".join("%.1f,%.1f" % (x * 100, y * 100) for x, y in BOLT_POINTS) + '"'
    ' fill="url(#fb)" stroke="#c9fff3" stroke-width="1" stroke-linejoin="round"/></svg>'
)


@app.route("/logo.svg")
def logo_svg():
    return Response(LOGO_SVG, mimetype="image/svg+xml",
                    headers={"Cache-Control": "public, max-age=86400"})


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
        "background_color": "#061326", "theme_color": "#061326",
        "icons": [
            {"src": "/icon-192.png", "sizes": "192x192", "type": "image/png", "purpose": "any maskable"},
            {"src": "/icon-512.png", "sizes": "512x512", "type": "image/png", "purpose": "any maskable"},
        ],
    }
    return Response(json.dumps(data), mimetype="application/manifest+json")


SERVICE_WORKER = """
const CACHE = "flash-remit-v2";
const OFFLINE = "<!doctype html><meta charset='utf-8'><meta name='viewport' content='width=device-width,initial-scale=1'>" +
  "<body style='font-family:system-ui;padding:24px;background:#061326;color:#fff'><h2>No internet</h2>" +
  "<p>Connect to the internet and try again.</p></body>";
self.addEventListener("install", e => { self.skipWaiting(); });
self.addEventListener("activate", e => { e.waitUntil(self.clients.claim()); });
self.addEventListener("fetch", e => {
  if (e.request.method !== "GET") return;
  e.respondWith(
    fetch(e.request).then(res => {
      if (res.ok && (e.request.url.includes("/icon-") || e.request.url.includes("/logo.svg"))) {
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


if __name__ == "__main__":
    if "DEV_CODES" not in os.environ:
        DEV_CODES = True          # running on your own device: show sign-in codes in the terminal
    if "ENABLE_LOGIN" not in os.environ:
        LOGIN_ENABLED = True      # on your own device Sign in is on, so you can test it
    app.run(host="0.0.0.0", port=5000, debug=False)
