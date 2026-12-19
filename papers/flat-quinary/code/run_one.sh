#!/bin/bash
# usage: run_one.sh p q r s [certdir]
d=$(dirname "$0")
if [ -n "$5" ]; then
  W=1 "$d/q5" $1 $2 $3 $4 | tee >(gzip -c > "$5/$1-$2-$3-$4.txt.gz") | python3 "$d/check.py" $1 $2 $3 $4
else
  W=1 "$d/q5" $1 $2 $3 $4 | python3 "$d/check.py" $1 $2 $3 $4
fi
