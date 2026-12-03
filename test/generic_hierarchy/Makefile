include ../verify.mk

.PHONY: controls
all: controls
controls: verify
	python3 checks.py
	python3 runtime.py
