# Makefile for the EffHole artifact
#
# Targets:
#   make agda     - type-check the Agda mechanization (agda-mech/Main.agda)
#   make backend  - build the EffHole backend and serve it on PORT (default 8081)
#   make clean    - remove all build artifacts (Agda _build, .stack-work, extension out/)

PORT ?= 8081

AGDA_DIR      := agda-mech
BACKEND_DIR   := effhole/backend
EXTENSION_DIR := effhole/extension

.PHONY: agda backend clean

# 1. Type-check the Agda mechanization (all files are checked with --safe)
agda:
	cd $(AGDA_DIR) && agda Main.agda

# 2. Build the backend, then run the HTTP server
backend:
	cd $(BACKEND_DIR) && stack build
	cd $(BACKEND_DIR) && stack run -- http --port $(PORT)

# 3. Remove all compilation artifacts
clean:
	rm -f $(AGDA_DIR)/*.agdai
	rm -rf $(AGDA_DIR)/_build
	cd $(BACKEND_DIR) && stack clean --full
	rm -rf $(EXTENSION_DIR)/out
