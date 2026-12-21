# FlashRemit – upgraded Flask app

This update extends the original Flask remittance comparison project. It keeps the existing country/provider comparison logic, exchange-rate lookup, account/login pages, PWA files, and language selector (English, Arabic, Hindi, Urdu, Tagalog).

## Added modules

- UAE services hub: bank accounts, forex/travel cards, SIM/eSIM and recharge, travel insurance, international calling apps, and remittance providers.
- Affiliate URL configuration through `AFFILIATE_LINKS_JSON`; outbound service clicks are tracked without storing visitor identity.
- Sponsored placement labels and ordering through `SPONSORED_PROVIDERS`. Only list providers that have actually paid for placement and disclose sponsorship clearly.
- Google AdSense website ad slots on comparison results and the services page. AdMob is intended for native Android/iOS apps, not ordinary website pages.
- Email rate alerts for a selected destination and target rate.
- Scheduled alert checker at `/alerts/check?token=...`.
- Browser push notification subscription support using VAPID and `pywebpush`.
- Daily rate snapshots (collected after deployment; no historical data is backfilled).
- Saved transfer corridors for signed-in users.
- Premium landing page with optional Stripe Payment Link configuration.
- WhatsApp share link and mobile-responsive navigation.

## Deploy

1. Replace your existing `app.py` with this `app.py`.
2. Install packages with `pip install -r requirements.txt`.
3. Use `gunicorn app:app` as the Render start command.
4. Set `APP_NAME=FlashRemit`, a strong `SECRET_KEY`, and the other environment variables you need from `.env.example`.
5. For durable user data, mount a persistent Render disk and set `DB_PATH` to a path on that disk. Do not rely on the temporary filesystem for saved accounts, corridors, or alerts.
6. Create a Render Cron Job or another scheduler to call `/alerts/check?token=YOUR_ALERT_CRON_TOKEN` regularly (for example, every 15 minutes). Set `ALERT_CRON_TOKEN` to a long random value.

## Affiliate setup

Apply to each provider's own affiliate/partner program and any affiliate network you choose. After approval, put the exact approved tracking URL in `AFFILIATE_LINKS_JSON`. Example:

```json
{
  "remit": "https://approved-tracking-link.example/remit",
  "bank": "https://approved-tracking-link.example/bank",
  "Remitly": "https://approved-remitly-tracking-link.example/"
}
```

These are examples only, not real affiliate URLs. The app does not create an affiliate relationship automatically. Do not use tracking links until the provider has approved your account and traffic sources.

To mark paid placements, set `SPONSORED_PROVIDERS` to comma-separated exact provider/service keys, for example `Remitly,bank`. Do not mark an ordinary affiliate link as sponsored unless there is a paid placement agreement.

## Ads and premium billing

- Set `ADSENSE_CLIENT` and `ADSENSE_SLOT` only after your website is approved and you have the correct ad unit details.
- AdMob is not the correct SDK for a normal Flask website. Use AdSense on the website; use AdMob only in a separately built native mobile app.
- Set `PREMIUM_PAYMENT_LINK` to a real Stripe Payment Link only after you create the product, price, terms, cancellation and refund process. This build provides the premium landing page; it does not yet implement account-level paid entitlements or automatic subscription management.

## Rate notifications

Email alerts need `EMAIL_FROM` and either `BREVO_API_KEY`, `RESEND_API_KEY`, or SMTP credentials. Browser push additionally needs a VAPID key pair and `VAPID_CLAIMS_EMAIL`. Users can opt in at `/push/enable`.

## Important checks before going live

- The comparison app is an information tool. It does not hold money or execute transfers.
- Verify provider fees, rates, eligibility and official links. Some original comparison data is estimates and may be dated.
- The service catalogue currently uses official provider websites as fallbacks. Replace them with approved affiliate URLs after approval.
- Add your real contact details, privacy policy, terms, cookie/ad disclosures and unsubscribe process.
- Run tests after setting environment variables and before deploying. The Python source compiles, but this build environment did not have Flask installed, so a live HTTP integration test was not possible here.
