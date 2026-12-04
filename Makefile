.DEFAULT_GOAL := build
# The full release checks use the legacy Python conformance drivers.
PYTHON ?= python3
ENV_PYTHON := .venv/bin/python
.PHONY: setup build check check-dev check-http bootstrap

setup: $(ENV_PYTHON)
	$(ENV_PYTHON) -B tools/environment.py

$(ENV_PYTHON):
	$(PYTHON) -c 'import sys; sys.exit(0 if sys.version_info >= (3,10) else "Set PYTHON to Python 3.10 or later")'
	$(PYTHON) -m venv --without-pip .venv

build:
	cargo build --locked --offline --workspace
	lake build

check: setup
	$(ENV_PYTHON) -B verify.py --require-all

check-dev:
	cargo build --locked --offline --target-dir target -p risp-interpreter
	target/debug/risp tools/dev-check.risp

bootstrap:
	cargo build --locked --offline --target-dir target -p risp-interpreter
	$(MAKE) -f bootstrap/chain.mk bootstrap-check

check-http: setup
	cargo build --locked --offline -p risp-interpreter
	$(ENV_PYTHON) -B conformance/library_clients.py --loopback
	$(ENV_PYTHON) -B conformance/registry.py --loopback
