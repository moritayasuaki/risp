# Compatibility for callers of make -f bootstrap/chain.mk bootstrap-check.
# Pass BOOT_DIR, BOOT_SEED and RUSTC as environment or command-line variables.
.PHONY: bootstrap-check
bootstrap-check:
	cargo tasks bootstrap
