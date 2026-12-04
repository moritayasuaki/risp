"""Check named installs, immutable releases, offline locks and static HTTP registry hosting."""
import argparse
import functools
import hashlib
from http.server import HTTPServer, SimpleHTTPRequestHandler
import json
import os
from pathlib import Path
import subprocess
import tempfile
from threading import Thread

ROOT = Path(__file__).resolve().parents[1]
RISP = ROOT / "target/debug/risp"


def cli(cwd, *args, reject=None):
    env = {**os.environ, "RISP_REGISTRY": "builtin", "NO_PROXY": "127.0.0.1", "no_proxy": "127.0.0.1"}
    result = subprocess.run([RISP, *args], cwd=cwd, env=env, capture_output=True, text=True, timeout=60)
    if reject is None:
        assert result.returncode == 0, (args, result.stderr)
    else:
        assert result.returncode != 0 and reject in result.stderr, (args, result.stderr)
    return result.stdout


def project(root, name):
    path = root / name
    path.mkdir()
    cli(path, "pkg", "init", name)
    return path


def release(root, name, version, output, message):
    package = root / f"source-{version}"
    package.mkdir()
    cli(package, "pkg", "init", name, version)
    cli(package, "pkg", "add", "text-lines")
    (package / "src/lib.risp").write_text(
        '(import "pkg/text-lines" join-lines)\n(export greet)\n'
        f'(def greet () () String (join-lines (list String {json.dumps(message)} "done")))')
    cli(package, "pkg", "publish", "A sample library", "--registry", output)
    return package


def install(app, base, spec):
    return cli(app, "pkg", "add", spec, "--registry", base)


def exercise(root, live):
    registry = root / "registry"
    assert "text-lines 1.0.0" in cli(root, "pkg", "search", "separators")
    release(root, "greetings", "1.2.0", registry, "first")
    last = release(root, "greetings", "1.10.0", registry, "second")
    cli(last, "pkg", "publish", "A sample library", "--registry", registry)
    saved_source = (last / "src/lib.risp").read_text()
    archive = registry / "greetings-1.10.0.rpk"
    before = archive.read_bytes()
    (last / "src/lib.risp").write_text('(def changed () () Bool #t)')
    cli(last, "pkg", "publish", "--registry", registry, reject="different contents")
    index = registry / "index.risp"
    saved_index = index.read_bytes()
    index.unlink()
    cli(last, "pkg", "publish", "--registry", registry, reject="different contents")
    assert archive.read_bytes() == before and not index.exists()
    (last / "src/lib.risp").write_text(saved_source)
    cli(last, "pkg", "publish", "A sample library", "--registry", registry)
    index.write_bytes(saved_index)
    listing = cli(root, "pkg", "search", "sample", "--registry", registry)
    assert listing.splitlines()[0].startswith("greetings 1.10.0")
    assert archive.read_bytes() == before
    app = project(root, "app")
    (app / "main.risp").write_text('(import "pkg/greetings" greet) (def main () () Unit (print (greet)))')
    assert "1.2.0" in install(app, registry, "greetings@1.2.0")
    assert cli(app, "main.risp") == "first\ndone\n"
    assert "1.10.0" in install(app, registry, "greetings")
    assert cli(app, "main.risp") == "second\ndone\n"
    assert hashlib.sha256(before).hexdigest() in (app / "risp.pkg").read_text()
    lock = (app / "risp.lock").read_bytes()
    archive.write_bytes(before + b"\n")
    cli(app, "pkg", "sync", reject="SHA-256 mismatch")
    assert (app / "risp.lock").read_bytes() == lock
    assert "text-lines 1.0.0 (transitive)" in cli(app, "pkg", "list")
    cli(app, "pkg", "add", "greetings@9.9.9", "--registry", registry, reject="no such registry release")
    archive.write_bytes(before)
    # Move the project and its authoring registry together. Relative registry pins still refresh.
    moved = root / "relocated"
    moved.mkdir()
    app = app.rename(moved / app.name)
    registry = registry.rename(moved / registry.name)
    cli(app, "pkg", "sync")
    if live:
        remote(root, registry)
    registry.rename(root / "disconnected")
    assert cli(app, "main.risp") == "second\ndone\n"
    binary = app / "greet"
    cli(app, "build", "main.risp", "-o", binary)
    (app / "risp.lock").unlink()
    assert subprocess.check_output([binary], env={"PATH": ""}, timeout=10) == b"second\ndone\n"


class Static(SimpleHTTPRequestHandler):
    def log_message(self, *args):
        pass


def remote(root, registry):
    handler = functools.partial(Static, directory=str(registry))
    with HTTPServer(("127.0.0.1", 0), handler) as server:
        thread = Thread(target=server.serve_forever, daemon=True)
        thread.start()
        try:
            base = f"http://127.0.0.1:{server.server_port}"
            app = project(root, "remote")
            assert "1.10.0" in cli(root, "pkg", "search", "greetings", "--registry", base)
            install(app, base, "greetings")
            cli(app, "pkg", "sync")
            assert base in (app / "risp.pkg").read_text()
            (app / "main.risp").write_text('(import "pkg/greetings" greet) (def main () () Unit (print (greet)))')
        finally:
            server.shutdown()
            thread.join()
    assert cli(app, "main.risp") == "second\ndone\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--loopback", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="risp-registry-") as tmp:
        exercise(Path(tmp), args.loopback)
    print("Registry discovery, publication, integrity, pinned versions and offline deployment passed.")
    if args.loopback:
        print("Searching, installing and syncing from a live HTTP registry passed.")
