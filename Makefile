UNAME_S := $(shell uname -s)
CC ?= clang
AR ?= ar
R6_CFLAGS := -O3 -std=c11 -Wall -Wextra -Werror -ffp-contract=off
R6_DIR := build/r6
R6_SRCS := src/r6_kernels/c95_good_thomas_dft.c src/r6_kernels/c95_entropy_stratification.c

.PHONY: all r6-kernels metal wgpu energy gates clean

all: r6-kernels
ifeq ($(UNAME_S),Darwin)
	$(MAKE) metal
	@if command -v cargo >/dev/null 2>&1; then $(MAKE) wgpu; fi
	$(MAKE) energy
else
	@if command -v cargo >/dev/null 2>&1; then $(MAKE) wgpu; else echo "[denserender] cargo not found: skipping engines/wgpu (install Rust to build it); C kernels built."; fi
endif

r6-kernels: $(R6_DIR)/libr6_kernels.a $(R6_DIR)/c95_good_thomas_dft $(R6_DIR)/c95_entropy_stratification

$(R6_DIR):
	mkdir -p $(R6_DIR)

$(R6_DIR)/c95_good_thomas_dft.o: src/r6_kernels/c95_good_thomas_dft.c src/r6_kernels/r6_kernels.h | $(R6_DIR)
	$(CC) $(R6_CFLAGS) -DDENSERENDER_R6_LIBRARY -c $< -o $@

$(R6_DIR)/c95_entropy_stratification.o: src/r6_kernels/c95_entropy_stratification.c src/r6_kernels/r6_kernels.h | $(R6_DIR)
	$(CC) $(R6_CFLAGS) -DDENSERENDER_R6_LIBRARY -c $< -o $@

$(R6_DIR)/libr6_kernels.a: $(R6_DIR)/c95_good_thomas_dft.o $(R6_DIR)/c95_entropy_stratification.o
	$(AR) rcs $@ $^

$(R6_DIR)/c95_good_thomas_dft: src/r6_kernels/c95_good_thomas_dft.c src/r6_kernels/r6_kernels.h | $(R6_DIR)
	$(CC) $(R6_CFLAGS) $< -lm -o $@

$(R6_DIR)/c95_entropy_stratification: src/r6_kernels/c95_entropy_stratification.c src/r6_kernels/r6_kernels.h | $(R6_DIR)
	$(CC) $(R6_CFLAGS) $< -lm -o $@

metal: r6-kernels
	$(MAKE) -C engines/metal all

wgpu: r6-kernels
	cd engines/wgpu && cargo build --release

energy:
ifeq ($(UNAME_S),Darwin)
	clang -O2 tools/energy.c -o tools/energy -framework IOKit -framework CoreFoundation -lIOReport
endif

gates: r6-kernels
	./$(R6_DIR)/c95_good_thomas_dft
	./$(R6_DIR)/c95_entropy_stratification
	./bin/denserender gates

clean:
	$(MAKE) -C engines/metal clean
	rm -rf $(R6_DIR) engines/wgpu/target tools/energy out
