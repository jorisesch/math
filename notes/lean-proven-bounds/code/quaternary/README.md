# Code for the four-prime examples and data (appendix on M(3,5) and M(3,7) of the paper)

    gcc -O3 -march=native -fopenmp cells.c -o cells && ./cells 3 5   # cell scan, prints sup 10 (~1 min, 4 cores)
    ./cells 3 7                                                      # sup 14 (~18 min, 4 cores)
    python3 check_formula.py          # Theorem 2 vs direct coefficients (needs sympy)
    gcc -O3 -fopenmp h4.c -o h4 && echo "3 5 71 1039" | ./h4         # direct height: 10
    gcc -O3 -fopenmp ms.c -o ms && ./ms 3 5 71                       # max over all primes s for one r

- `cells.c`: the finite search of Section 3 (all patterns; per-class maxima). Output: `cells35.txt`, `cells37.txt`.
- `ms.c`: exact max over all primes s for fixed p, q, r (one-prime formula, Section 4).
- `h4.c`: direct height of Φ_pqrs from the inclusion–exclusion product.
- `data/m<p>_<q>.txt`: `ms` output per prime r (`maxLarge`: classes s > pqr; `maxSmall`: primes q < r < s < pqr). `m35*.txt` are (3,5).
