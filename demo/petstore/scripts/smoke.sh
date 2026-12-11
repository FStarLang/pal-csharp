#!/usr/bin/env bash
# End-to-end smoke test for the pet store: build the web app, start it on a fresh
# database and a free local port, run the concurrent stress test against it, and stop it.
# Usage: scripts/smoke.sh [customers] [threads]
set -euo pipefail

here="$(cd "$(dirname "$0")/.." && pwd)"
customers="${1:-200}"
threads="${2:-32}"

work="$(mktemp -d)"
server=""
cleanup() {
  if [ -n "$server" ]; then kill "$server" 2>/dev/null || true; wait "$server" 2>/dev/null || true; fi
  rm -rf "$work"
}
trap cleanup EXIT

dotnet build "$here/Web" -nologo -v quiet

port="$(python3 -c 'import socket; s=socket.socket(); s.bind(("127.0.0.1",0)); print(s.getsockname()[1])')"
url="http://127.0.0.1:$port"

# Polling, so the app does not need an inotify instance (CI and shared hosts may have none left).
DOTNET_USE_POLLING_FILE_WATCHER=1 dotnet run --no-build --no-launch-profile \
  --project "$here/Web" --urls "$url" --PetStore:Database="$work/petstore.db" \
  > "$work/server.log" 2>&1 &
server=$!

for _ in $(seq 1 120); do
  if curl -fsS "$url/api/audit" > /dev/null 2>&1; then break; fi
  if ! kill -0 "$server" 2>/dev/null; then cat "$work/server.log"; echo "server exited" >&2; exit 1; fi
  sleep 0.5
done
curl -fsS "$url/api/audit" > /dev/null || { cat "$work/server.log"; echo "server did not start" >&2; exit 1; }

python3 "$here/scripts/stress.py" "$url" "$customers" "$threads"
