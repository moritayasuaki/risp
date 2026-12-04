"""Deterministic subprocess stages for the binary pipeline conformance check."""
from pathlib import Path
import os
import sys
import time

mode, *args = sys.argv[1:]
if mode == "announce":
    # A sequential implementation cannot satisfy this handshake. It would
    # wait for this stage to exit before starting the next one.
    sys.stdout.buffer.write(b"!")
    sys.stdout.buffer.flush()
    marker = Path(args[0])
    deadline = time.monotonic() + 5
    while not marker.is_file() and time.monotonic() < deadline:
        time.sleep(.01)
    if not marker.is_file():
        sys.exit(34)
    while data := sys.stdin.buffer.read(32768):
        sys.stdout.buffer.write(data)
    sys.exit(7)
elif mode == "listen":
    assert sys.stdin.buffer.read(1) == b"!"
    Path(args[0]).touch()
    while data := sys.stdin.buffer.read(16384):
        sys.stdout.buffer.write(data)
    sys.stderr.buffer.write(b"\xfe")
    sys.exit(3)
elif mode == "one":
    os.write(1, os.read(0, 1))
elif mode == "early":
    sys.stdout.buffer.write(sys.stdin.buffer.read(3))
elif mode == "literal":
    assert not sys.stdin.buffer.read()
    sys.stdout.buffer.write(args[0].encode("utf-8"))
else:
    raise ValueError(mode)
