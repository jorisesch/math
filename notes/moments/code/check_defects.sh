#!/usr/bin/env bash
# Usage: bash check_defects.sh direct | parity | both
set -eu
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
out=$(mktemp -d)
echo "Checks and generated certificates in $out"
build(){
  g++ -O3 -std=c++17 -ftrapv "$1.cpp" -o "$out/$1"
}
case "${1:-both}" in direct|parity|both) ;; *) exit 2;; esac
if [ "${1:-both}" != parity ]; then
  python3 energy.py
  build allclasses
  "$out/allclasses" >"$out/certificates.txt"
  python3 verify_classes.py <"$out/certificates.txt"
fi
if [ "${1:-both}" != direct ]; then
  # Requires NumPy. Check the short rows in prefix, and in rays read
  # only the offsets listed in Theorem 10. Other rows are exploratory.
  python3 flatparents.py
  for name in prefix rays short; do
    build "$name"
    "$out/$name" | tee "$out/$name.log"
  done
fi
