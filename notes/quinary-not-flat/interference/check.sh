#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
unset PYTHONOPTIMIZE
python3 counts.py
g++ -std=c++17 -O3 -Wall -Wextra all_classes.cpp -o "$build/direct"
"$build/direct"
g++ -std=c++17 -O3 -Wall -Wextra example.cpp -o "$build/example"
PRINT_WITNESSES=1 "$build/example" > "$build/witnesses"
grep -v '^W ' "$build/witnesses"
python3 verify_scan.py < "$build/witnesses"
