#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -f "$tmp/wide.txt" "$tmp/sweep" "$tmp/sweep.txt" "$tmp/small.txt" "$tmp/examples.txt" && rmdir "$tmp"' EXIT
python3 -B small.py > "$tmp/small.txt"
diff -u small.txt "$tmp/small.txt"
c++ -std=c++17 -O3 sweep.cpp -o "$tmp/sweep"
for q in 7 11 13 17 19; do "$tmp/sweep" 5 "$q"; done > "$tmp/sweep.txt"
for q in 11 13; do "$tmp/sweep" 7 "$q"; done >> "$tmp/sweep.txt"
diff -u sweep.txt "$tmp/sweep.txt"
python3 -B examples.py > "$tmp/examples.txt"
diff -u examples.txt "$tmp/examples.txt"
python3 -B wide.py > "$tmp/wide.txt"
diff -u wide.txt "$tmp/wide.txt"
echo 'All four outputs agree.'
