# Compatibility with existing checkouts and automation. The task graph is in tasks.risp.
.DEFAULT_GOAL := build
targets := build test check-dev check-editor check-editor-proofs bootstrap \
           task-runner check-task-runner task-app editor-app setup check check-http

.PHONY: $(targets)
$(targets):
	cargo tasks $@
