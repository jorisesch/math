# A negative mean cyclotomic coefficient at degree 3076

By [@jorisesch](https://github.com/jorisesch)

*First published 29 December 2026.*

**The first negative term of [OEIS A086811](https://oeis.org/A086811) is at index 3076.**
This is a computer-assisted counterexample to the lower bound in
[Gallot, Moree and Hommersom, Conjecture 1](https://pcwww.liv.ac.uk/~karpenk/JournalUDT/vol06/no2/13GaMoHo11-2.pdf#page=8).
The [exact integer](checks/A086811-3076.txt) has 1,307 digits and is negative.
The [scan through 3076](checks/A086811-1-3076.txt) gives zero at 1 and strictly positive values from 2 through 3075.

Two C++ implementations using GMP agree on every digit at 3076.
[Lean verifies the reduction](checks/A086811.lean) from the original divisor sum to the computation.
**The numerical sign is verified outside the Lean kernel.** Independent reproduction is welcome.

## The counterexample

Write $a_k(n)=[X^n]\Phi_k(X)$, where $\Phi_k$ is the cyclotomic polynomial of order $k$.
Fix a degree $n\ge 2$, take a prime $q>n$, and put
$M_n=n\prod_{p\le n}p$ and $D_n=n\prod_{p\le n}(p+1)$, with both products over primes.
The [OEIS formula](https://oeis.org/A086811) for the scaled mean is

$$
b(n,q)=\frac{M_n}{2}\sum_{d\mid M_n}\frac{a_d(n)+a_{dq}(n)}{d}.
$$

By [Gallot, Moree and Hommersom, Theorem 4](https://pcwww.liv.ac.uk/~karpenk/JournalUDT/vol06/no2/13GaMoHo11-2.pdf#page=16),
the mean of $a_k(n)$ over positive integers $k$ is $b(n,q)/(\zeta(2)D_n)$.
For $n=3076=4\cdot769$ and $q=3079$ the exact outputs give

$$
-3137760488857705\,D_{3076} < 10^{18} b(3076,3079) < -3137760488857704\,D_{3076}.
$$

Thus $b/D_{3076}$ is approximately $-0.003137760488857705$ and the mean coefficient
is approximately $-0.00190752964030334$. Only integer comparisons are needed for the sign.
Trial division confirms that 769 and 3079 are prime.

## Reducing the divisor sum

Let $P$ be the set of primes up to $n$ and let $R(t)$ be the set of distinct prime
divisors of $t$. Write $d_S=\prod_{p\in S}p$.
Every divisor $d$ of $M_n$ has a unique expression $d=d_S t$ with $t\mid n$
and $R(t)\subseteq S\subseteq P$. Indeed, take $S=R(d)$ and remove one copy
of each prime from $d$. The remaining exponents are bounded by those of $n$.
Consequently $M_n/d=(n/t)\prod_{p\in P\setminus S}p$.

Set $C_1=1-X$ and $C_d=\Phi_d$ for $d>1$. These series have constant coefficient one.
For prime $p$ we have

$$
C_{dp}(X) C_d(X)=C_d(X^p) \quad (p\nmid d),\qquad
C_{dp}(X)=C_d(X^p)\quad (p\mid d).
$$

The second identity removes $t$ from both orders $d_S t$ and $d_S t q$, reducing
the coefficient index to $L=n/t$. The first identity with $p=q$ then gives
$C_{d_S q}\equiv C_{d_S}^{-1}\pmod{X^{L+1}}$ since $q>L$.
Changing the sign at order one is harmless because $d=1$ implies $t=1$ and $L=n\ge 2$.

Define

$$
F_S(X)=\prod_{U\subseteq S}(1-X^{d_U})^{(-1)^{|U|}}.
$$

The empty support gives $F_{\varnothing}=1-X$. Adjoining $p$ replaces $F_S(X)$
by $F_S(X)/F_S(X^p)$. Thus by induction $C_{d_S}$ equals $F_S$ or its reciprocal.
Adding the two orientations removes that choice and gives, with $L=n/t$ in each summand,

$$
2b(n,q)=\sum_{t\mid n} L
\sum_{R(t)\subseteq S\subseteq P}
\left(\prod_{p\in P\setminus S}p\right)
[X^L](F_S+F_S^{-1}).
$$

At the witness the six possible values of $t$ are 1, 2, 4, 769, 1538 and 3076.
Each line of the [contributions file](checks/A086811-parts.txt) gives $t$ and its
signed integer contribution to $2b$.

## Why the large-prime calculation is exact

For each $t$, put $A=\{p\in P:p^2\le L\}$ and $U=P\setminus A$.
For a fixed choice $S\subseteq A$, let $w_p=0$ if $p\mid t$ and $w_p=p$ otherwise.
For either sign $z\in\{1,-1\}$, compute modulo $X^{L+1}$ the product

$$
\left(\prod_{p\in A\setminus S} w_p\right)F_S(X)^z
\prod_{p\in U}\left(w_p+F_S(X^p)^{-z}\right).
$$

For different $p,r\in U$ we have $pr>L$. Hence adjoining $r$ to $S$
changes $F_S(X^p)$ by a factor congruent to 1 in this quotient.
Expanding the product therefore gives exactly the sum over the choices
of large primes. The zero omission weights enforce the support condition.
The same argument lets the code process a prime early when its product with
every other unassigned prime exceeds $L$.

The largest branch has 16 small primes and 423 large ones. It enumerates
65,536 small subsets. All polynomial arithmetic in the full scan uses
integers truncated through degree 3076 or less.

## Reproducing the sign

Run these commands in `notes/a086811` with Python 3, a C++17 compiler, GMP with C++ support and `pkg-config` installed. These commands use a scratch directory and
compare new outputs byte for byte with the saved ones. The single-index
run took about one minute here. The complete scan took about nine minutes.

```sh
work=$(mktemp -d)
c++ -std=c++17 -O3 a086811_pairs.cpp $(pkg-config --cflags --libs gmpxx) -o "$work/pairs"
"$work/pairs" 3076 --terms > "$work/witness" 2> "$work/parts"
cmp "$work/witness" checks/A086811-3076.txt
cmp "$work/parts" checks/A086811-parts.txt
c++ -std=c++17 -O3 a086811_scan.cpp $(pkg-config --cflags --libs gmpxx) -o "$work/scan"
"$work/scan" 3076 > "$work/all"
cmp "$work/all" checks/A086811-1-3076.txt
python3 check_a086811.py --scan "$work/all" --witness "$work/witness" --parts "$work/parts"
```

Running `python3 check_a086811.py` alone recomputes the small divisor sums,
checks the stored values, adds the six contributions, and verifies both
strict integer bounds. Regenerating the large values requires the C++ steps.

| t | L | Contribution to b/D₃₀₇₆, rounded |
|---:|---:|---:|
| 1 | 3076 | −0.0125764057045 |
| 2 | 1538 | +0.0149308644698 |
| 4 | 769 | −0.0054927821936 |
| 769 | 4 | +0.0000004222046 |
| 1538 | 2 | +0.0000001407349 |
| 3076 | 1 | 0 |

The squarefree part (t = 1) is already negative. The t = 2 contribution
would reverse its sign on its own. The t = 4 contribution makes the
total negative again. The last three terms are too small to change it.

### Two ways to evaluate

[The full scan](a086811_scan.cpp) uses the large-prime product directly.
It computes all n ≤ N together using the primes through N. At fixed t it
retains degrees up to ⌊N/t⌋ and each coefficient at i contributes to n = it
with multiplier i. For n < p ≤ N, p cannot divide t and p > i, so all terms
are multiplied by p + 1. The final exact division removes these extra factors
and the initial factor of two. At index 1 the two linear coefficients cancel, giving the OEIS convention of zero.

[The faster verifier](a086811_pairs.cpp) handles the prime 2 separately.
For odd support S, F_{S∪{2}}(X) = 1/F_S(−X), since every subset product
is odd. Pairing the two signs gives the factor (−1)^L plus 2 if t is odd.
For the remaining odd primes it branches only below 37. A pair p,r ≥ 37
can contribute a factor (1 − X^{pr})^z. Two distinct pairs would cost
at least 37(41 + 43) = 3108 > 3076 in degree. Even the smallest triple
containing such a pair costs at least 3 · 37 · 41 > 3076. Thus the
calculation with all single-prime factors needs only one pair at a time.
For the correction, force both involved primes to be present by dividing
out their weighted factors and multiplying by the corresponding included
factors. The code clears denominators before doing the final exact divisions.
For z = −1 it also includes X^{2pr} when that power fits.

The two calculations agree on all 1,307 digits. The same comparison passed
at 42 additional indices including 2 through 35, 769 and 1538.

## Lean verification and scope

[The Lean file](checks/A086811.lean) imports the
[upstream statement](https://github.com/lefttosolve2/open-math-agents/blob/e34707ee8cbd0ef5c8c4ff06e7f9dd1df197afdc/statements/oeis-a086811-c2.lean).
With that statement staged as OMAStatements.S_oeis_a086811_c2 in the
[pinned formal-conjectures project](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66), the file builds using Lean 4.33.1.
The [build and axiom log](checks/A086811-lean.txt) records the exact file hash.
All 45 local lemmas and theorems are free of placeholders. The warning
in the log is for the upstream open statement. The checked dependency lists
contain only propext, Classical.choice and Quot.sound.

* `Moeller.twice_b` proves the squarefree support formula.
* `Moeller.grouped` proves the large-prime identity for arbitrary integer exponents.
* `Moeller.twice_b_scan` proves 2 b(n,q) = scan(n) for every admissible pair.
* `Moeller.refute_of_scan` takes the hypothesis `Moeller.scan 3076 < 0` and concludes
  the negation of the exact upstream type. It also verifies that 3079 is prime.

To check this standalone file, set `NOTE` to the absolute path of this directory.
In the pinned project with the linked statement staged, run

```sh
lake build OMAStatements.S_oeis_a086811_c2
lake env lean "$NOTE/checks/A086811.lean"
```

The formal obligation left open is `Moeller.scan 3076 < 0`.
This file targets [Left to Solve A086811-C2](https://lefttosolve.com/p/oeis-a086811-c2)
and is separate from the main Lean library in this repository.

## Sources and computational assistance

The question and finite formula come from [OEIS A086811](https://oeis.org/A086811)
and [Gallot, Moree and Hommersom, *Value distribution of cyclotomic polynomial coefficients*](https://arxiv.org/abs/0803.2483).
The nonnegativity question is distinct from the conjecture about consecutive terms
and from [Gong's integrality theorem](https://doi.org/10.1016/j.jnt.2009.04.008).
The reference values at indices 1–35 in the Python check come from
[OEIS A086811](https://oeis.org/A086811), OEIS Foundation Inc.,
[CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/).

OpenAI Codex assisted with the search, derivation, implementations, Lean proofs
and preparation of this note. The two implementations share the support formula
and basic polynomial arithmetic. They handle the large-prime terms differently.
