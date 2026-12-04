"""Exercise imported HTTP, SQLite and regex operations in scripts and native binaries."""
import argparse
from http.server import BaseHTTPRequestHandler, HTTPServer
import json
import os
from pathlib import Path
import sqlite3
import subprocess
import tempfile
from threading import Thread

ROOT = Path(__file__).resolve().parents[1]
RISP = ROOT / "target/debug/risp"

# One entry lets interpreted and compiled code receive the exact same runtime argv.
SOURCE = """
(import "std/http" http-request http-post-json http-request-response http-success)
(import "std/sqlite" sqlite-query sqlite-execute sqlite-transaction)

(def report () ((reply (Pair Bool (Pair Json String)))) U32
  (if (field reply 0)
      (begin (print (json-stringify (field (field reply 1) 0))) 0)
      (begin (eprint (field (field reply 1) 1)) 1)))

(def database () ((mode String) (db String) (sql String) (json String)) U32
  (begin (let parsed (Pair Bool (Pair Json String)) (json-parse json))
         (let args (Pair Bool (List Json)) (json-as-array (field (field parsed 1) 0)))
         (if (string-equal mode "query")
             (report (sqlite-query db sql (field args 1)))
             (if (string-equal mode "execute")
                 (report (sqlite-execute db sql (field args 1)))
                 (report (sqlite-transaction db (field args 1)))))))

(def replace () ((pattern String) (text String) (replacement String)) U32
  (begin (let answer (Pair Bool (Pair String String)) (regex-replace pattern text replacement))
         (if (field answer 0)
             (begin (print (field (field answer 1) 0)) 0)
             (begin (eprint (field (field answer 1) 1)) 1))))

(def matches () ((op String) (pattern String) (text String)) U32
  (begin (let answer (Pair Bool (Pair (List String) String))
           (if (string-equal op "first") (regex-find pattern text)
               (if (string-equal op "all") (regex-find-all pattern text)
                   (regex-split pattern text))))
         (if (field answer 0)
             (begin (print (string-join (field (field answer 1) 0) "|")) 0)
             (begin (eprint (field (field answer 1) 1)) 1))))

(def fields () ((method String) (url String) (body String)) (Result U32)
  (begin
    (let-ok response (http-request-response method url (map-empty String) body))
    (print (format-u32 (http-status response)))
    (print (json-stringify (http-headers response)))
    (print (http-body response))
    (ok (if (http-success (http-status response)) 0 1))))

(def main () ((mode String) (a String) (b String) (c String)) U32
  (if (string-equal mode "replace") (replace a b c)
      (if (string-equal mode "matches") (matches a b c)
          (if (string-equal mode "post-json") (report (http-post-json a (json-string b)))
              (if (string-equal mode "request")
                  (report (http-request a b (map-put (map-empty String) "X-Risp" "hello") c))
                  (if (string-equal mode "fields")
                      (match-result (fields a b c)
                        (ok status status) (err reason (begin (eprint reason) 2)))
                      (database mode a b c)))))))
"""


def run(command, *argv, code=0, env=None):
    reply = subprocess.run([*command, *map(str, argv)], capture_output=True, encoding="utf-8",
                           env=env, timeout=60)
    assert reply.returncode == code, (command, argv, reply.returncode, reply.stdout, reply.stderr)
    return reply.stdout if code == 0 else reply.stderr


def runners(source, directory):
    rust = directory / "script.rs"
    binary = directory / (source.stem + "-raw")
    deployed = directory / (source.stem + "-built")
    rust.write_text(run([RISP], "emit-script", source))
    run([os.environ.get("RUSTC", "rustc")], "--edition=2024", "-Awarnings", rust, "-o", binary)
    run([RISP], "build", source, "-o", deployed)
    return [[RISP, source], [binary], [deployed]]


def offline_http(command, tmp):
    # Supply a recorded transport and check the literal arguments it actually received.
    fake_bin = tmp / "bin"
    fake_bin.mkdir(exist_ok=True)
    curl = fake_bin / "curl"
    curl.write_text("""#!/usr/bin/env python3
import json, os, sys
args = sys.argv[1:]
with open(os.environ['RISP_CURL_ARGS'], 'w') as f:
    json.dump(args, f)
if args[-1].endswith('/failure'):
    sys.exit('connection refused')
method = 'HEAD' if '--head' in args else args[args.index('--request') + 1]
sys.stdout.write('sample🌍\\n')
sys.stderr.write('418 ' + method + '\\n{"x-example":["one","two"]}')
""")
    curl.chmod(0o755)
    recorded = tmp / "curl-args.json"
    env = {**os.environ, "PATH": f"{fake_bin}{os.pathsep}{os.environ['PATH']}",
           "RISP_CURL_ARGS": str(recorded)}
    url = "https://example.invalid/path?[x]"
    body = "@file; $(literal)"
    result = json.loads(run(command, "request", "POST", url, body, env=env))
    assert result == {"status": 418, "body": "sample🌍\n", "headers": {"x-example": ["one", "two"]}}
    args = json.loads(recorded.read_text())
    fields = subprocess.run([*command, "fields", "GET", url, ""], capture_output=True,
                            encoding="utf-8", env=env, timeout=10)
    assert (fields.returncode, fields.stdout, fields.stderr) == (
        1, '418\n{"x-example":["one","two"]}\nsample🌍\n\n', ""), fields
    assert "connection refused" in run(command, "fields", "GET", url + "/failure", "", env=env, code=2)
    assert args[0] == "--disable" and args[-2:] == ["--url", url]
    assert args[args.index("--data-raw") + 1] == body
    assert args[args.index("--header") + 1] == "X-Risp: hello"
    assert json.loads(run(command, "request", "HEAD", url, "", env=env))["body"] == ""
    assert "connection refused" in run(command, "request", "GET", url + "/failure", "", env=env, code=1)
    recorded.unlink()
    assert "http(s)" in run(command, "request", "GET", "file:///tmp/path", "", env=env, code=1)
    assert "invalid HTTP method" in run(command, "request", "bad\nmethod", url, "", env=env, code=1)
    assert "cannot have a body" in run(command, "request", "HEAD", url, "x", env=env, code=1)
    assert not recorded.exists()


def runtime_env(command, http=False, **extra):
    env = {**os.environ, **extra}
    raw = str(command[0]).endswith("-raw")
    # Raw HTTP uses curl. Raw SQLite needs only the freshly built Risp helper.
    if not (raw and http):
        env["PATH"] = str(RISP.parent) if raw else ""
    return env


def offline(command, db):
    def sql(mode, statement, args, code=0):
        result = run(command, mode, db, statement, json.dumps(args), code=code, env=runtime_env(command))
        return json.loads(result) if code == 0 else result

    sql("execute", "CREATE TABLE notes (body TEXT UNIQUE, payload BLOB)", [])
    note = "x'); DELETE FROM notes; -- 🌍"
    blob = {"$blob": "000aff"}
    assert sql("execute", "INSERT INTO notes VALUES (?, ?)", [note, blob]) == {"changes": 1, "lastrowid": 1}
    assert sql("query", "SELECT body AS a, payload AS a, NULL FROM notes", []) == {
        "columns": ["a", "a", "NULL"], "rows": [[note, blob, None]]}
    batch = [{"sql": "INSERT INTO notes (body) VALUES (?)", "params": [x]} for x in ["new", note]]
    assert "UNIQUE" in sql("transaction", "", batch, 1)
    assert "authorized" in sql("transaction", "", [batch[0], {"sql": "COMMIT"}], 1)
    assert sql("query", "SELECT count(*) FROM notes", [])["rows"] == [[1]]
    assert sql("transaction", "", [batch[0]]) == [{"changes": 1, "lastrowid": 2}]
    assert "parameter" in sql("query", "SELECT ?", [[1, 2]], 1)
    assert "integer" in sql("query", "SELECT ?", [2 ** 80], 1).lower()
    assert "finite" in run(command, "execute", db, "INSERT INTO notes (body) VALUES (?)", "[1e9999]",
                           code=1, env=runtime_env(command))
    assert "transaction item" in sql("transaction", "", [[], {}], 1)
    assert "syntax" in sql("query", "SELEC 1", [], 1)
    assert run(command, "replace", r"(\w+):([0-9]+)", "é abc:12; x:3", "$2/$$$1") == "é 12/$abc; 3/$x\n"
    assert run(command, "replace", "x*", "🌍", "|") == "|🌍|\n"
    assert "unterminated" in run(command, "replace", "(", "", "", code=1)
    assert run(command, "matches", "first", r"(\w+):(\d+)", "n:42, x:3") == "n:42|n|42\n"
    assert run(command, "matches", "all", "[α-ω]+", "δ 1 γβ") == "δ|γβ\n"
    assert run(command, "matches", "split", "[,;]", ",one;two,") == "|one|two|\n"


class Echo(BaseHTTPRequestHandler):
    def log_message(self, *args):
        pass

    def reply(self):
        size = int(self.headers.get("Content-Length", 0))
        data = self.rfile.read(size) if size else b""
        self.server.observed.append((self.command, self.path, self.headers, data))
        code = 404 if self.path == "/missing" else 200
        body = data or "sample🌍".encode()
        self.send_response(code)
        self.send_header("Content-Length", str(len(body)))
        self.send_header("X-Test", "one")
        self.send_header("X-Test", "two")
        self.end_headers()
        if self.command != "HEAD":
            self.wfile.write(body)

    do_GET = do_POST = do_HEAD = reply


def live(commands, tmp):
    with HTTPServer(("127.0.0.1", 0), Echo) as server:
        server.observed = []
        thread = Thread(target=server.serve_forever, daemon=True)
        thread.start()
        proxy = {"NO_PROXY": "127.0.0.1", "no_proxy": "127.0.0.1"}
        url = f"http://127.0.0.1:{server.server_port}"
        try:
            for command in commands:
                env = runtime_env(command, http=True, **proxy)
                for method, path, body, code in [("POST", "/echo", "@test 🌍", 200),
                                                 ("GET", "/missing", "", 404), ("HEAD", "/", "", 200)]:
                    reply = json.loads(run(command, "request", method, url + path, body, env=env))
                    assert reply["status"] == code and reply["headers"]["x-test"] == ["one", "two"]
                    assert reply["body"] == ("" if method == "HEAD" else body or "sample🌍")
                    verb, target, headers, payload = server.observed[-1]
                    assert (verb, target, headers["X-Risp"], payload) == (method, path, "hello", body.encode())
                    assert headers["User-Agent"] == "Risp/0.9"
                fields = run(command, "fields", "GET", url, "", env=env).splitlines()
                assert fields[0] == "200" and json.loads(fields[1])["x-test"] == ["one", "two"]
                assert fields[2:] == ["sample🌍"]
                reply = json.loads(run(command, "post-json", url, 'quotes: "🌍"', "", env=env))
                assert json.loads(reply["body"]) == 'quotes: "🌍"'
                assert server.observed[-1][2]["Content-Type"] == "application/json"
            for command in runners(ROOT / "examples/fetch-text.risp", tmp):
                env = runtime_env(command, http=True, **proxy)
                assert run(command, url, env=env) == "sample🌍\n"
                failed = subprocess.run([*command, url + "/missing"], env=env, capture_output=True, timeout=10)
                assert (failed.returncode, failed.stdout, failed.stderr) == (1, "sample🌍\n".encode(), b"")
        finally:
            server.shutdown()
            thread.join()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--loopback", action="store_true", help="also exercise curl against a local server")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="risp-services-") as temp:
        tmp = Path(temp)
        source = tmp / "services.risp"
        source.write_text(SOURCE)
        commands = runners(source, tmp)
        # Compile the separately constructed comparison image as a Rust library.
        metadata = tmp / "metadata.rs"
        metadata.write_text(run([RISP], "metadata", source))
        run([os.environ.get("RUSTC", "rustc")], "--edition=2024", "-Awarnings", "--crate-type=lib",
            metadata, "-o", tmp / "metadata.rlib")
        assert run([RISP], "effects", source, "replace") == "(print eprint)\n"
        for path, name in [("sqlite", "sqlite-transaction"), ("http", "http-post-json")]:
            assert run([RISP], "effects", ROOT / f"stdlib/{path}.risp", name) == "(run-process)\n"
        for i, command in enumerate(commands):
            offline(command, tmp / f"test-{i}.sqlite")
        offline_http(commands[1], tmp)  # Raw rustc emission uses the external curl adapter.
        db = tmp / "example.sqlite"
        for command in runners(ROOT / "examples/record-note.risp", tmp):
            run(command, db, "today's note", env=runtime_env(command))
        with sqlite3.connect(db) as connection:
            assert connection.execute("SELECT body FROM notes ORDER BY rowid").fetchall() == [("today's note",)] * 3
        # A direct service instruction also needs its native adapter in a deployed build.
        direct = tmp / "direct.risp"
        direct.write_text("""(def main () () (Result Unit)
          (begin (let-ok r (try-sqlite-transport (list String ":memory:" "query" "SELECT 42" "[]")))
                 (if (is-zero (field r 0))
                     (ok (print (string-trim (field (field r 1) 0))))
                     (err Unit (field (field r 1) 1)))))""")
        for command in runners(direct, tmp):
            data = json.loads(run(command, env=runtime_env(command)))
            assert data["rows"] == [[42]]
        if args.loopback:
            live(commands, tmp)
            print("Live local HTTP requests passed in interpreted and native programs.")
    print("Regex, HTTP transport, SQLite transactions and example scripts passed in the interpreter, raw Rust emission and deployable executable.")


if __name__ == "__main__":
    main()
