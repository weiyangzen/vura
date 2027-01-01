#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0 OR CC0-1.0
# Rootless Zero-Phone-Home Egress Auditor & 1-Byte Positive-Control Canary (Vura v7.0).
set -euo pipefail
for _d in /opt/homebrew/opt/openssl@3/bin /usr/local/opt/openssl@3/bin /opt/homebrew/bin; do [ -d "$_d" ] && export PATH="$_d:$PATH"; done
OS_NAME="$(uname -s)"
run_confined() {
  if [[ "$OS_NAME" == "Darwin" ]]; then
    sandbox-exec -p '(version 1) (allow default) (deny network-outbound (remote ip)) (allow network-outbound (remote ip "localhost:*"))' "$@"
  elif [[ "$OS_NAME" == "Linux" ]]; then
    unshare -Urn -- bash -c 'ip link set lo up 2>/dev/null || true; exec "$@"' _ "$@"
  else echo "ERROR: Unsupported OS $OS_NAME" >&2; return 2; fi
}
case "${1:-}" in
  --self-test)
    run_confined python3 -c 'import socket; s=socket.socket(); s.bind(("127.0.0.1",0)); s.listen(1); c=socket.create_connection(("127.0.0.1",s.getsockname()[1]),2); a,_=s.accept(); c.sendall(b"ok"); assert a.recv(2)==b"ok"; c.close(); a.close(); s.close()'
    CANARY="$(run_confined python3 -c 'import errno,socket,sys; s=socket.socket(); s.settimeout(1.5)
try: s.connect(("192.0.2.1",443)); print("LEAKED"); sys.exit(0)
except OSError as e: print(f"BLOCKED_BY_KERNEL:{errno.errorcode.get(e.errno,e.errno)}" if e.errno in (errno.EPERM,errno.EACCES,errno.ENETUNREACH,errno.EHOSTUNREACH) else f"ERR:{e}"); sys.exit(42)' 2>&1 || true)"
    [[ "$CANARY" == BLOCKED_BY_KERNEL:* ]] || { echo "FAIL: canary not blocked ($CANARY)" >&2; exit 1; }
    echo "[zero-phone-home][PASS] OS=$OS_NAME loopback=OK canary=$CANARY" ;;
  --exec) shift; [[ $# -ge 1 ]] || exit 2; run_confined "$@" ;;
  *) echo "Usage: $0 --self-test | --exec <cmd> [args...]" >&2; exit 2 ;;
esac
