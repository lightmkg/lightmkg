FROM python:3.13-slim-trixie
ENV PYTHONDONTWRITEBYTECODE=1 PYTHONUNBUFFERED=1 DATA_DIR=/data PORT=8080
WORKDIR /app
COPY requirements.txt .
RUN pip install --no-cache-dir -r requirements.txt && useradd --system --uid 10001 --create-home spider && mkdir /data && chown spider:spider /data
COPY main.cpython-313-x86_64-linux-gnu.so ./
COPY static ./static
RUN python -c "import main; assert main.app"
USER spider
EXPOSE 8080
CMD ["sh", "-c", "exec uvicorn main:app --host 0.0.0.0 --port ${PORT:-8080} --workers 1 --no-access-log --ws-max-size 1048576"]
