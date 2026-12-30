#!/bin/bash
# build433.sh File1 File2 ... : compile against the site's Mathlib (Lean 4.33.1, /tmp/site), oleans in /tmp/pf433
mkdir -p /tmp/pf433
cd /tmp/site
LP=$(~/.elan/bin/lake env printenv LEAN_PATH 2>/dev/null)
for f in "$@"; do
  echo "== $f"
  LEAN_PATH=$LP:/tmp/pf433 ~/.elan/bin/lake env lean --root=/home/user/math/notes/a086811/kernel -o /tmp/pf433/$f.olean /home/user/math/notes/a086811/kernel/$f.lean 2>&1 | grep -v "^note"
done
