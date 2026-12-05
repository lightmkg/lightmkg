FROM python:3.13-slim-trixie
ENV PYTHONDONTWRITEBYTECODE=1 PYTHONUNBUFFERED=1 DATA_DIR=/data PORT=8080 LOG_LEVEL=INFO
WORKDIR /app
COPY requirements.txt .
RUN pip install --no-cache-dir -r requirements.txt \
    && useradd --system --uid 10001 --create-home spider \
    && mkdir -p /data \
    && chown spider:spider /data
COPY backend.cpython-313-x86_64-linux-gnu.so ./
COPY entrypoint.py ./
COPY static ./static
RUN python -c "import entrypoint; assert entrypoint.app"
USER spider
EXPOSE 8080
CMD ["sh", "-c", "exec uvicorn entrypoint:app --host 0.0.0.0 --port ${PORT:-8080} --workers 1 --no-access-log --ws-max-size 1048576"]
