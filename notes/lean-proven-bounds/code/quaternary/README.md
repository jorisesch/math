# Code for the four-prime examples and data (appendix on M(3,5) and M(3,7) of the paper)

    gcc -O3 -march=native -fopenmp cells.c -o cells && ./cells 3 5   # cell scan, prints sup 10 (~1 min, 4 cores)
    ./cells 3 7                                                      # sup 14 (~18 min, 4 cores)
    python3 check_witnesses.py       # ternary sign checks and five larger witnesses
    python3 check_formula.py          # Appendix B.2, coefficient formula vs direct coefficients (needs sympy)
    gcc -O3 -fopenmp h4.c -o h4 && echo "3 5 71 1039" | ./h4         # direct height: 10
    gcc -O3 -fopenmp ms.c -o ms && ./ms 3 5 71                       # max over all primes s for one r

- `cells.c`: the finite search of Appendix B.3 (all patterns; per-class maxima). Output: `cells35.txt`, `cells37.txt`.
- `ms.c`: exact max over all primes s for fixed p, q, r (one-prime formula, Appendix B.4).
- `h4.c`: direct height of Φ_pqrs from the inclusion–exclusion product.
- `data/m<p>_<q>.txt`: `ms` output per prime r (`maxLarge`: classes s > pqr; `maxSmall`: primes q < r < s < pqr). `m35*.txt` are (3,5).

For the five additional maxima in Appendix B, run from this directory

    cd ../farey
    g++ -O3 -std=c++17 verify.cpp -o /tmp/farey-scan
    /tmp/farey-scan > /tmp/farey-results.txt
    diff -B results.txt /tmp/farey-results.txt
    python3 -B lift.py

The scan reports inverse residue pairs. Invert each component modulo pq to
compare with the prime classes in the paper. The lift checks a second +26
coefficient above the periodicity threshold. These checks are separate from Lean.

Two programs measure the limits of the column argument behind 7/30 (Remarks of
`notes/seven-thirty`); they are not part of any proof:

    python3 reduction_limit.py            # the reduction theorem evaluated exactly: about 0.229 to 0.231 for p >= 7
    python3 column_ceiling.py 11 13 127   # best possible bound for one column at a time: 0.1866 (needs numpy)
