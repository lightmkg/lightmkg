# 🦂 Scorpion

پنل ساده و سبک VLESS (WebSocket + TLS).

## اجرا با Docker
    docker build -t scorpion .
    docker run -d -p 8080:8080 -v scorpion-data:/data -e ADMIN_PASSWORD=YOUR_STRONG_PASSWORD scorpion

سپس آدرس `http://SERVER:8080/login` را باز کنید. برای TLS باید یک دامنه یا reverse proxy روی پورت 443 جلوی پنل باشد.

برگرفته از پروژه SpiderPanel.
