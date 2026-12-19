# Code for "No flat Φ_pqrst over small or flat bases pqrs"

    gcc -O2 -fopenmp -o q5 q5.c
    gcc -O2 -o direct direct.c
    gcc -O2 -o hclass hclass.c

* `./run_one.sh p q r s [certdir]` — runs `W=1 ./q5 ...` and pipes the witnesses into
  `check.py`, which recomputes Φ_m and ψ_m on its own and checks every witness; prints `OK ...`
  or fails. With a directory it also keeps the witnesses there, gzipped.
* `check.py` — the independent witness checker (Python + numpy), see the note, Section 3.
* `./q5 p q r s` — for the base m = pqrs, decides for every residue class u = t mod m
  (t > m) and for every prime s < t < m whether Φ_{mt} is flat (early exit at the first
  coefficient outside {-1,0,1}). Prints each flat class or prime it finds and a summary line.
  With three primes it searches order four (e.g. `./q5 3 5 31` finds u = ±1 mod 465).
* `./direct p1 ... pk` — height of Φ_{p1...pk} from Φ_n = ∏_{d|n} (1-x^d)^{μ(n/d)}.
* `./hclass p1 ... pk t` — full height of Φ_{p1...pk·t} from the class formula, to compare.

Data:

* `bases.txt` — all 2053 quadruples p<q<r<s of odd primes with pqrs < 10^5;
  `check-bases-below-1e5.txt` — the checker's `OK` line for each.
  Run: `cat bases.txt | OMP_NUM_THREADS=1 xargs -P4 -L1 ./run_one.sh` (minutes on 4 cores).
* `flat4.txt` — the eleven quadruples with q ≡ -1 (p), r ≡ ±1 (pq), s ≡ ±1 (pqr), pqrs < 2.5·10^6;
  `out-flat-bases.txt` — their search summary lines; `check-flat-bases.txt` — the checker's
  `OK` lines; `certs/` — all witnesses for these bases (gzipped, one file per base).
* `bases3.txt`, `check-order-four.txt` — the order-four check over all
  bases pqr < 20000 (`cat bases3.txt | OMP_NUM_THREADS=1 xargs -P4 -L1 ./run_one.sh`).
