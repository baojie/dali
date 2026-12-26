#!/bin/sh
# NVCC overrides the CUDA compiler, e.g. NVCC=/usr/local/cuda/bin/nvcc
set -e
cd "$(dirname "$0")"
g++ -O3 -march=native -std=c++17 cpu.cpp -o cpu
"${NVCC:-nvcc}" -O3 -std=c++17 gpu.cu -o gpu
