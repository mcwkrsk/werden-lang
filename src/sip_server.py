"""
Local SIP adapter server for WERDEN (localhost, stdlib http.server).

Endpoints:
  POST /route   {packet, expected_schema} -> routed | 400 MALFORMED/SCHEMA
  POST /reject  {packet_id, code}         -> rejected
  POST /commit  {packet_id, verdict}      -> committed | 409 PRECONDITION_FAILED

Auth/state:
  --token T        requires header X-WERDEN-Token == T, otherwise 401 AUTH_FAILED
  --state-file F   routed set and event journal survive server restarts

Run:  py -3 src/sip_server.py [--token SECRET] [--state-file state.json]
The server prints "PORT <n>" as its first line.
# (translated; see docs)
"""
import argparse
import hashlib
import json
import os
import ssl
import threading
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path

LOCK = threading.Lock()
STATE = {"routed": set(), "events": []}
TOKEN = ""
STATE_FILE = ""


MAX_BODY = 1_048_576


def save_state():
    if not STATE_FILE:
        return
    data = {"routed": sorted(STATE["routed"]), "events": STATE["events"]}
    tmp = Path(STATE_FILE + ".tmp")
    with tmp.open("w", encoding="utf-8") as fh:
        fh.write(json.dumps(data, ensure_ascii=False, indent=2))
        fh.flush()
        os.fsync(fh.fileno())
    os.replace(tmp, STATE_FILE)


def load_state():
    if STATE_FILE and Path(STATE_FILE).exists():
        data = json.loads(Path(STATE_FILE).read_text(encoding="utf-8"))
        STATE["routed"] = set(data.get("routed", []))
        STATE["events"] = list(data.get("events", []))


class Handler(BaseHTTPRequestHandler):
    def log_message(self, fmt, *args):
        pass

    def _send(self, code, obj):
        body = json.dumps(obj, ensure_ascii=False).encode("utf-8")
        self.send_response(code)
        self.send_header("Content-Type", "application/json")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def _authed(self):
        return not TOKEN or self.headers.get("X-WERDEN-Token", "") == TOKEN

    def do_POST(self):
        if not self._authed():
            self._send(401, {"code": "AUTH_FAILED"})
            return
        length = int(self.headers.get("Content-Length", "0") or 0)
        if length > MAX_BODY:
            self._send(413, {"code": "PAYLOAD_TOO_LARGE"})
            return
        raw = self.rfile.read(length) if length else b"{}"
        try:
            data = json.loads(raw.decode("utf-8"))
        except Exception:
            self._send(400, {"code": "MALFORMED_ENVELOPE"})
            return
        with LOCK:
            if self.path == "/route":
                packet = data.get("packet", {})
                if not all(k in packet for k in ("msg_id", "schema", "payload_type")):
                    self._send(400, {"code": "MALFORMED_ENVELOPE", "packet_id": packet.get("msg_id")})
                    return
                expected = str(data.get("expected_schema", "SIP.v1"))
                if str(packet["schema"]).split(".")[0] != expected.split(".")[0]:
                    self._send(400, {"code": "SCHEMA_INCOMPATIBLE", "packet_id": packet.get("msg_id")})
                    return
                digest = hashlib.sha256(
                    json.dumps(packet, sort_keys=True, ensure_ascii=False).encode("utf-8")).hexdigest()
                STATE["routed"].add(packet["msg_id"])
                STATE["events"].append({"type": "routed", "packet_id": packet["msg_id"]})
                save_state()
                self._send(200, {"packet_id": packet["msg_id"], "status": "routed", "sha256": digest})
                return
            if self.path == "/reject":
                STATE["events"].append({"type": "rejected", "packet_id": data.get("packet_id"),
                                        "code": data.get("code", "REJECTED")})
                save_state()
                self._send(200, {"packet_id": data.get("packet_id"), "status": "rejected",
                                 "code": data.get("code", "REJECTED")})
                return
            if self.path == "/commit":
                pid = data.get("packet_id")
                if pid not in STATE["routed"]:
                    self._send(409, {"code": "PRECONDITION_FAILED", "packet_id": pid})
                    return
                STATE["events"].append({"type": "committed", "packet_id": pid})
                save_state()
                self._send(200, {"packet_id": pid, "status": "committed"})
                return
            self._send(404, {"code": "UNKNOWN_ENDPOINT"})


def main():
    global TOKEN, STATE_FILE
    ap = argparse.ArgumentParser()
    ap.add_argument("--version", action="version", version="werden-sip 0.2.1")
    ap.add_argument("--token", default=os.environ.get("WERDEN_SIP_TOKEN", ""))
    ap.add_argument("--state-file", default="")
    ap.add_argument("--cert", default="")
    ap.add_argument("--key", default="")
    ap.add_argument("--tls-required", action="store_true")
    ap.add_argument("--max-body", type=int, default=1_048_576)
    args = ap.parse_args()
    if args.tls_required and not (args.cert and args.key):
        ap.error("--tls-required needs --cert and --key")
    TOKEN = args.token
    STATE_FILE = args.state_file
    globals()["MAX_BODY"] = args.max_body
    load_state()
    server = ThreadingHTTPServer(("127.0.0.1", 0), Handler)
    if args.cert and args.key:
        ctx = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
        ctx.load_cert_chain(certfile=args.cert, keyfile=args.key)
        server.socket = ctx.wrap_socket(server.socket, server_side=True)
    print(f"PORT {server.server_address[1]}", flush=True)
    server.serve_forever()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
