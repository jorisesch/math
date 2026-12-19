# Code for "No flat Φ_pqrst over small or flat bases pqrs"

    gcc -O2 -fopenmp -o q5 q5.c
    gcc -O2 -o direct direct.c
    gcc -O2 -o hclass hclass.c

* `./q5 p q r s` — for the base m = pqrs, decides for every residue class u = t mod m
  (t > m) and for every prime s < t < m whether Φ_{mt} is flat (early exit at the first
  coefficient outside {-1,0,1}). Prints each flat class or prime it finds and a summary line.
  With three primes it searches order four (e.g. `./q5 3 5 31` finds u = ±1 mod 465).
* `./direct p1 ... pk` — height of Φ_{p1...pk} from Φ_n = ∏_{d|n} (1-x^d)^{μ(n/d)}.
* `./hclass p1 ... pk t` — full height of Φ_{p1...pk·t} from the class formula, to compare.

Data:

* `bases.txt` — all 2053 quadruples p<q<r<s of odd primes with pqrs < 10^5;
  `out-bases-below-1e5.txt` — the `q5` summary line for each (all `flatclasses=0 flat_small_t=0`).
  Run: `cat bases.txt | OMP_NUM_THREADS=1 xargs -P4 -L1 ./q5` (about 3 minutes on 4 cores).
* `flat4.txt` — the eleven quadruples with q ≡ -1 (p), r ≡ ±1 (pq), s ≡ ±1 (pqr), pqrs < 2.5·10^6;
  `out-flat-bases.txt` — their summary lines (about 40 minutes on 4 cores in total).
* `bases3.txt`, `out-order-four.txt` — the order-four check over all bases pqr < 20000.
