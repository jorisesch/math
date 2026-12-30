#!/bin/bash
# build.sh File1 File2 ... : compile kernel proof modules in order (oleans in /tmp/pf)
cd /home/user/math/lean
LP=$(~/.elan/bin/lake env printenv LEAN_PATH 2>/dev/null)
for f in "$@"; do
  echo "== $f"
  LEAN_PATH=$LP:/tmp/pf ~/.elan/bin/lake env lean --root=../notes/a086811/kernel -o /tmp/pf/$f.olean ../notes/a086811/kernel/$f.lean 2>&1 | grep -v "^note"
done
