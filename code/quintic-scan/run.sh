#!/bin/bash
# Build and run the complete five-prime range scan. Usage: ./run.sh XLO XHI [threads]
set -e
cd "$(dirname "$0")"
c++ -O3 -std=c++17 -pthread scan.cpp -o scan
T=${3:-$(sysctl -n hw.perflevel0.physicalcpu 2>/dev/null || sysctl -n hw.ncpu 2>/dev/null || nproc)}
./scan "$1" "$2" "$T" > "run_$1_$2.out" 2> "run_$1_$2.err"
cat "run_$1_$2.out"
