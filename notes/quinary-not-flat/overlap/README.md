# Code for the section "Two differences at once"

Programs and logs behind the computer-assisted statements of that section of the note.

Supplied by a model of OpenAI (unchanged):

* `large.cpp`: the large-prime case `s > 2DE`. For a base `p q r` it lists the residue
  classes with parent height at most two and, for each pair of classes and each possible
  primitive relation `l s - d t = delta`, looks for a violation of the four-corner
  inequality. `run<m>` is its log, `out<m>` the relation cases with no violation
  (only `out435` is not empty).
* `finite.cpp`, `alternate.cpp`: the primes `11 < s <= 26640` for the base `3 7 11`, every
  prime `t > s`. `verify.log` and `alternate.log` are their outputs; the sixth number of
  each line (misses) must be zero.
* `reproduce.sh`: compiles and runs all of the above and compares with the logs
  (several minutes, GCC).

Written for this note as an independent check:

* `enum.cpp`: a second implementation of the large-prime enumeration, written from the
  statement in the note. `./enum p q r` prints the surviving cases.
* `spot.py`: for real primes `s < t` above `2DE` it finds the primitive relation, predicts
  the three differences `U, V, W`, and compares the four corner coefficients with the actual
  coefficients of `Phi_{pqrst}` computed by the class formula. `pairs.txt` holds the 32 pairs
  used for `3 7 11` (`python3 spot.py 3 7 11 s t`).

None of this is formalized in Lean.
