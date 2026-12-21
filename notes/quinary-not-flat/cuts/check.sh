#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
mkdir -p rerun
for n in lift two; do
  g++ -std=c++17 -O3 -ftrapv "$n.cpp" -o "rerun/$n"
  "rerun/$n" > "rerun/$n.log"
  diff -u "$n.log" "rerun/$n.log"
done
for n in verify coverage uniform cells table quinary_cells outer boundary wrap bounds_fast general endpoints; do
  python3 "$n.py" > "rerun/$n.txt"
  tail -1 "rerun/$n.txt"
done
