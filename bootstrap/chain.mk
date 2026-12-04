# Invoked from the repository root. The seed can also be a compatible installed risp.
BOOT_DIR ?= target/bootstrap
BOOT_SEED ?= target/debug/risp
RUSTC ?= rustc
SRC := bootstrap/reader.risp bootstrap/ops.risp bootstrap/emit.risp bootstrap/main.risp
SOURCE := $(BOOT_DIR)/compiler.risp
RT := $(BOOT_DIR)/librisp_boot_rt.rlib
GRANTS := $(BOOT_DIR)/librisp_grants.rlib
RESTRICTED_RT := $(BOOT_DIR)/librisp_boot_restricted_rt.rlib
S1 := $(BOOT_DIR)/stage1/rispc
S2 := $(BOOT_DIR)/stage2/rispc
S3 := $(BOOT_DIR)/stage3/rispc

.DELETE_ON_ERROR:
.PHONY: bootstrap-check
bootstrap-check: $(S2) $(S3) $(RESTRICTED_RT)
	cmp $(BOOT_DIR)/stage2/compiler.rs $(BOOT_DIR)/stage3/compiler.rs
	cmp $(S2) $(S3)
	$(BOOT_SEED) test bootstrap/tests
	$(BOOT_SEED) bootstrap/check.risp "$(S3)" "$(RT)" "$(BOOT_SEED)" "$(RUSTC)"
	$(BOOT_SEED) bootstrap/check-restricted.risp "$(S3)" "$(abspath $(BOOT_DIR))" "$(RUSTC)"
	@echo "Bootstrap verified: stages 2 and 3 have identical Rust source and native executables."

$(SOURCE): $(SRC)
	@mkdir -p "$(@D)"
	cat $(SRC) > "$@.tmp" && mv "$@.tmp" "$@"

$(RT): bootstrap/runtime.rs kernel/src/binary.rs kernel/src/formats.rs bootstrap/chain.mk
	@mkdir -p "$(@D)"
	$(RUSTC) --edition=2021 --crate-type=rlib --crate-name risp_boot_rt -C opt-level=2 "$<" -o "$@"

$(GRANTS): grants/src/lib.rs grants/src/unix.rs grants/src/invocation.rs bootstrap/chain.mk
	@mkdir -p "$(@D)"
	$(RUSTC) --edition=2021 --crate-type=rlib --crate-name risp_grants "$<" -o "$@"

$(RESTRICTED_RT): bootstrap/runtime.rs bootstrap/restricted_io.rs kernel/src/diagnostic_wire.rs kernel/src/binary.rs kernel/src/formats.rs $(GRANTS) bootstrap/chain.mk
	$(RUSTC) --edition=2021 --crate-type=rlib --cfg risp_restricted --crate-name risp_boot_restricted_rt --extern "risp_grants=$(GRANTS)" "$<" -o "$@"

$(S1): $(SOURCE) $(BOOT_SEED) bootstrap/chain.mk
	@mkdir -p "$(@D)"
	$(BOOT_SEED) build "$(SOURCE)" -o "$@"

$(BOOT_DIR)/stage2/compiler.rs: $(S1) $(SRC)
	@mkdir -p "$(@D)"
	env PATH= "$(S1)" $(SRC) > "$@.tmp" && mv "$@.tmp" "$@"

$(BOOT_DIR)/stage3/compiler.rs: $(S2) $(SRC)
	@mkdir -p "$(@D)"
	env PATH= "$(S2)" $(SRC) > "$@.tmp" && mv "$@.tmp" "$@"

# Use the same relative input/output names in each directory. Native diagnostics
# and platform linkers may include those names in the resulting executable.
$(S2) $(S3): %/rispc: %/compiler.rs $(RT) bootstrap/chain.mk
	cd "$(@D)" && $(RUSTC) --edition=2021 --crate-name risp_bootstrap -C opt-level=2 --extern "risp_boot_rt=$(abspath $(RT))" compiler.rs -o rispc
