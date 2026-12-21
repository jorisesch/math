#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
mkdir -p rerun
python3 poly.py >rerun/poly.txt
diff -u poly.txt rerun/poly.txt
g++ -O3 -std=c++17 auditwindows.cpp -o rerun/auditwindows
rerun/auditwindows <rerun/poly.txt >rerun/audit.log
diff -u audit.log rerun/audit.log
g++ -O3 -std=c++17 -ftrapv large.cpp -o rerun/large
rerun/large 3 5 29 >rerun/out435 2>rerun/run435
diff -u run435 rerun/run435
diff -u out435 rerun/out435
g++ -O3 -std=c++17 finite.cpp -o rerun/finite
rerun/finite >rerun/final.log
diff -u final.log rerun/final.log
echo "All three runs matched"
