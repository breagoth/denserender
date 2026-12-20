.PHONY: all clean

R6_LIB := ../../build/r6/libr6_kernels.a
R6_SRCS := ../../src/r6_kernels/c95_good_thomas_dft.c ../../src/r6_kernels/c95_entropy_stratification.c
R6_HDR := ../../src/r6_kernels/r6_kernels.h

all: denserender_metal

$(R6_LIB): $(R6_SRCS) $(R6_HDR)
	mkdir -p ../../build/r6
	xcrun clang -O3 -std=c11 -Wall -Wextra -Werror -ffp-contract=off -DDENSERENDER_R6_LIBRARY -c ../../src/r6_kernels/c95_good_thomas_dft.c -o ../../build/r6/c95_good_thomas_dft.o
	xcrun clang -O3 -std=c11 -Wall -Wextra -Werror -ffp-contract=off -DDENSERENDER_R6_LIBRARY -c ../../src/r6_kernels/c95_entropy_stratification.c -o ../../build/r6/c95_entropy_stratification.o
	ar rcs $(R6_LIB) ../../build/r6/c95_good_thomas_dft.o ../../build/r6/c95_entropy_stratification.o

denserender_metal: denserender_metal.mm $(R6_LIB)
	xcrun clang++ -std=c++17 -O3 -fobjc-arc -Wall -Wno-unused-variable \
		-I../../src/r6_kernels \
		-framework Metal -framework Foundation -framework CoreGraphics \
		-framework ImageIO -framework CoreFoundation -framework AVFoundation \
		-framework CoreVideo -framework CoreMedia \
		denserender_metal.mm $(R6_LIB) -o denserender_metal

clean:
	rm -f denserender_metal
