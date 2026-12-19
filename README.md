# Flash Remit

This is the original Flash Remit Flask application reconstructed from the seven
uploaded `flashremit_part01.txt` through `flashremit_part07.txt` parts.

## Run locally

```bash
python -m pip install -r requirements.txt
python app.py
```

Open http://127.0.0.1:5000

## Deploy on Render

Create a Python web service using this repository. Use:

- Build command: `pip install -r requirements.txt`
- Start command: `gunicorn app:app`

The included `render.yaml` contains these settings. Keep sign-in disabled on a
free instance unless you configure persistent storage or an external database.
