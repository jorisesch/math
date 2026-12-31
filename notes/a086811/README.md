# A negative mean for the coefficient of degree 3076 in cyclotomic polynomials

*A counterexample to Möller’s conjecture*

By [@jorisesch](https://github.com/jorisesch)

*First published 29 December 2026. Paper revised 2026-12-31 12:45 UTC.*

[Paper (PDF)](a086811.pdf) · [LaTeX](a086811.tex) · [Lean proof](proofs/oeis-a086811-c2.lean) · [Local verdict](checks/verdict.json) · [Remote verdict](checks/remote-verdict.json)

**Lean proves that [OEIS A086811](https://oeis.org/A086811) has a negative
term at index 3076.** Write $e_n$ for the limiting mean multiplied by $\pi^2/6$.
The negative term refutes [Möller’s 1970 lower bound](https://doi.org/10.1007/BF01435412)
$e_n\ge 0$, restated by [Gallot, Moree and Hommersom in Conjecture 1](https://pcwww.liv.ac.uk/~karpenk/JournalUDT/vol06/no2/13GaMoHo11-2.pdf#page=8).
The subsequent [preprint on both bounds](../../papers/mean-cyclotomic-coefficients/)
also gives the first counterexample to the upper bound, $e_{5040}>1/2$.

Möller also proposed the see-saw rule $(-1)^n(e_n-e_{n+1})>0$.
[Moree and Hommersom](https://arxiv.org/pdf/math/0307352#page=29)
disproved it in 2003 at $n=34$, where $e_{34}-e_{35}=-18059/4626720$.

## A faster algorithm

The divisor sum ranges over $2^{438}$ sets of odd primes at degree 3076.
Primes from $\theta=37$ on can meet only in pairs $pq\le 3076$, and no
coefficient through that degree sees two pairs at once. Their choices
therefore collapse into one product with pair corrections, leaving a walk
over $2^{10}$ sets. [Galileo](https://github.com/cascala/galileo) implements
this as `cyclomean(k)`. It gives the mean at degree 3076 in 0.31 s in floating
point and exactly in about 27 s, by the Chinese remainder theorem over
word-size primes. Earlier reported computations stopped at degree 128.
See Section 6 of the paper.

The [original computational note](https://github.com/jorisesch/math/blob/940958ff4229b0fb49835e140957198d3942bebe/notes/a086811/README.md)
predates the complete Lean proof.

The two C++ implementations using GMP agree on the [negative 1,307-digit
integer](checks/A086811-3076.txt). The [scan through 3076](checks/A086811-1-3076.txt)
gives zero at 1 and strictly positive values from 2 through 3075. The exact
decimal expansion and the assertion that 3076 is the first negative index
come from these computations.

## The counterexample

Write $a_k(n)=[X^n]\Phi_k(X)$, where $\Phi_k$ is the cyclotomic polynomial of order $k$.
Fix a degree $n\ge 2$, take a prime $q>n$, and put
$M_n=n\prod_{p\le n}p$ and $D_n=n\prod_{p\le n}(p+1)$, with both products over primes.
The [OEIS formula](https://oeis.org/A086811) for the scaled mean is

$$
b(n,q)=\frac{M_n}{2}\sum_{d\mid M_n}\frac{a_d(n)+a_{dq}(n)}{d}.
$$

[Theorem 4 of Gallot, Moree and Hommersom](https://pcwww.liv.ac.uk/~karpenk/JournalUDT/vol06/no2/13GaMoHo11-2.pdf#page=16)
pairs coefficients of $C_d$ and $1/C_d$, where $C_1=1-X$ and $C_d=\Phi_d$
for $d>1$. At $n\ge 2$ the coefficient in row 1 is zero with either sign.
Their [Lemma 1](https://pcwww.liv.ac.uk/~karpenk/JournalUDT/vol06/no2/13GaMoHo11-2.pdf#page=3)
identifies the coefficient of $X^n$ in $1/C_d$ with $a_{dq}(n)$.
Indeed, $q$ cannot divide $d$, so $C_{dq}(X)C_d(X)=C_d(X^q)$,
which equals 1 through degree $n$. The product
$\prod_{p\le n}\frac{p}{p+1}$ in Theorem 4 equals $M_n/D_n$. Thus $e_n=b(n,q)/D_n$ and the
mean of $a_k(n)$ over positive integers $k$ is $6e_n/\pi^2$.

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

For any prime $p$ the polynomials $C_d$ satisfy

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

In the full C++ scan the largest branch has 16 small primes and 423 large ones. It enumerates
65,536 small subsets. All polynomial arithmetic in the full scan uses
integers truncated through degree 3076 or less.

## Calculating the mean with Galileo

[Galileo 0.7.11](https://github.com/cascala/galileo/releases/tag/0.7.11)
computes the mean $\mathcal M_{3076}=6b(3076,3079)/(D_{3076}\pi^2)$ directly.
Try the commands in the [Galileo Online playground](https://cascala.github.io/igalileo/playground/).

| Mode | Galileo command | Median wall time |
|---|---|---:|
| Floating point | `eval(cyclomean(3076))` | 0.314 s |
| Exact | `cyclomean(3076)` | 26.701 s |

The floating-point result was $-0.0019075296403031088$, with absolute
error below $2.30\times 10^{-16}$. The [exact output](checks/galileo-3076.txt)
is a rational multiple of $1/\pi^2$, computed using arbitrary-precision
arithmetic. Multiplying by $D_{3076}\pi^2/6$ gives the same negative
1,307-digit integer as both C++ programs. The exact comparison uses integer
arithmetic throughout.

The [timing log](checks/galileo-0.7.11.txt) records three runs per command
of the native release build on a 10-core Apple M4 with 16 GiB of memory
running macOS 27.0.1. Each run starts a fresh process and includes input
and output. Compilation and Python checks are excluded. The exact runs took
26.003, 27.139 and 26.701 seconds. Browser performance may differ.

To reproduce the comparison, run the [Python script](check_galileo.py)
from this directory with the path to the native Galileo executable.

```sh
python3 check_galileo.py /path/to/galileo --runs 3
```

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

The [complete file](proofs/oeis-a086811-c2.lean) proves the negation of the
[Left to Solve A086811-C2](https://lefttosolve.com/p/oeis-a086811-c2)
[statement](https://github.com/lefttosolve2/open-math-agents/blob/20a674cf4734bccb7eb8854d41c3786838d78272/statements/oeis-a086811-c2.lean)
credited to Sudharsan Rajendiran. It uses $n=3076$ and the prime $q=3079$.
The [original Lean reduction](checks/A086811.lean) and its [audit](checks/A086811-lean.txt)
remain available for comparison.

Let $H_L$ denote the weighted sum over products of distinct odd primes in Section 4 of the paper,
and let $W$ be the product of $p+1$ over primes through 3076 other than
2, 3 and 769. The lemma `Moeller.total_odd` gives the identity

$$
2b(3076,q)=769(12H_{3076}+2H_{1538}-H_{769})+32W.
$$

| Degree | Certified bound | Signed blocks |
|---:|---:|---:|
| 3076 | $H_{3076}\le -59W$ | 128 |
| 1538 | $H_{1538}\le 552W$ | 128 |
| 769 | $H_{769}\ge 406W$ | 8 |

Thus $2b(3076,q)\le -7658W<0$. The Lean kernel checks each block and the
recombination.

The [Lean proof](proofs/oeis-a086811-c2.lean#L1751-L1755) treats 2 separately
and splits odd primes up to $L$ at $\sqrt L$. Each block fixes the
starting series and some choices of small primes. If $u$ is the smallest
undecided prime, the factor for a large prime $p$ can be shared across the
block whenever $up>L$. The first change would occur above degree $L$.

| Degree $L$ | Next prime $u$ | Large primes with $up\le L$ | Large primes with $up>L$ |
|---:|---:|---:|---:|
| [3076](proofs/oeis-a086811-c2.lean#L2792-L2795) | 19 | 59–157 | 163–3067 |
| [1538](proofs/oeis-a086811-c2.lean#L2577-L2580) | 19 | 41–79 | 83–1531 |
| [769](proofs/oeis-a086811-c2.lean#L4944-L4946) | 7 | 29–109 | 113–769 |

At 3076 and 1538 these ranges correspond to `inner3076`, `outer3076`,
`inner1538` and `outer1538`. At 769 the calculation starts with `allLarge769`.
[`zzTree`](proofs/oeis-a086811-c2.lean#L3533-L3541) repeats the test with each new choice.

The [final declaration](proofs/oeis-a086811-c2.lean#L12922-L12923)
has no hypotheses. The [local checker verdict](checks/verdict.json) is
`accepted`. The [audit](checks/A086811Disproof-lean.txt) reports only
`propext`, `Classical.choice` and `Quot.sound`. The [remote checker](https://github.com/lefttosolve2/open-math-agents/actions/runs/52653357486/job/162943750187)
[accepted](checks/remote-verdict.json) this file in
[PR #407549](https://github.com/lefttosolve2/open-math-agents/pull/407549).
The [remote compile and axiom audit](checks/remote-run.json) took 831 seconds.

### Reproducing the Lean check

Use a prepared [Open Math Agents checkout](https://github.com/lefttosolve2/open-math-agents/tree/20a674cf4734bccb7eb8854d41c3786838d78272)
with its [pinned formal-conjectures project](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53),
Lean 4.33.1 and [Mathlib](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474).
Set `NOTE` to the absolute path of this note's directory. Run these commands
from the root of the Open Math Agents checkout.

```sh
cp "$NOTE/proofs/oeis-a086811-c2.lean" proofs/
export LEAN_NUM_THREADS=3
OMA_LINT_MERGED=1 bash tools/check.sh proofs/oeis-a086811-c2.lean verdict.json
```

The checked file has SHA-256
`a13899cc73acbf81ba1a960fbb493aef4f504d2c5fbbb8d86c4a0b2f567c3ded`.
The local run took 423.98 seconds including staging and the upstream build.
The proof imports the statement module and uses no separate data files.

To rebuild the paper, run `pdflatex a086811.tex` twice in this directory.

## Sources and computational assistance

H. Möller proposed the bounds in [*Über die i-ten Koeffizienten der Kreisteilungspolynome*](https://doi.org/10.1007/BF01435412),
*Mathematische Annalen* **188** (1970), 26–38.
P. Moree and H. Hommersom discuss both conjectures in
[*Value distribution of Ramanujan sums and of cyclotomic polynomial coefficients*](https://arxiv.org/abs/math/0307352),
arXiv:math/0307352 (2003), p. 29.

For the finite mean formula see Y. Gallot, P. Moree and H. Hommersom,
[*Value distribution of cyclotomic polynomial coefficients*](https://pcwww.liv.ac.uk/~karpenk/JournalUDT/vol06/no2/13GaMoHo11-2.pdf),
*Uniform Distribution Theory* **6** (2011), no. 2, 177–206, Lemma 1 and Theorem 4
([preprint](https://arxiv.org/abs/0803.2483)).
[Gong's theorem](https://doi.org/10.1016/j.jnt.2009.04.008) establishes integrality.
The reference values at indices 1–35 in the Python check come from
[OEIS A086811](https://oeis.org/A086811), OEIS Foundation Inc.,
[CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/).

@jorisesch directed the investigation. OpenAI Codex (GPT-6) and ChatGPT
contributed substantially to the derivation, search, programs, Lean proofs
and writing. [Galileo 0.7.11](https://github.com/cascala/galileo/blob/0.7.11/CITATION.cff)
computed the mean and checked the algebra in the sign estimate and a polynomial identity used
for the inverse factors. Lean verified the formal disproof.
