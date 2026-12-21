#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
mkdir -p rerun
g++ -O3 -ftrapv -std=c++17 large.cpp -o rerun/large
for triple in "3 7 11" "3 7 19" "3 7 23" "3 13 17" "3 11 41" "3 5 29"; do
  set -- $triple
  m=$(($1*$2*$3))
  rerun/large "$@" > rerun/out$m 2> rerun/run$m
  diff -u run$m rerun/run$m
  diff -u out$m rerun/out$m
  echo "Matched large-prime cases for $m"
done
for src in finite alternate; do
  g++ -O3 -std=c++17 "$src.cpp" -o "rerun/$src"
  "rerun/$src" >"rerun/$src.log" 2>"rerun/$src.err"
  test ! -s "rerun/$src.err"
  diff -u verify.log "rerun/$src.log"
  echo "Matched $src"
done
