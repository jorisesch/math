# Attempted coordinated proof of Elder's five-prime conjecture

This file is the shared outline for everyone working towards the conjecture in this repository:
people, Claude threads and other models. It records the reduction, the open lemmas with their
exact statements, the routes being tried and what has been decided about them. Read it before
starting work, and update the ledger at the end when a lemma changes status.

**Conjecture** (Elder, Conjecture 8). For odd primes p < q < r < s < t, the cyclotomic
polynomial Φ_pqrst has a coefficient a with 2 ≤ |a|.

**Done** means a Lean theorem in this repository, standard axioms only, with no condition on the
primes, plus a note that explains the proof and the Lean code.

Notation: m = pqr, D = φ(m), E = m − D, g = φ(pq), A(n) = height of Φ_n. Every claim below is
tagged **Lean**, **paper** (a written proof, checked by at least one other reader) or
**evidence** (computations; never counted as progress towards the proof).

## 1. What is already proved

| Result | Status | Where |
| --- | --- | --- |
| No flat Φ_pqrst when t ≡ ±1 mod pqrs, every base, 3 ≤ p | Lean | `exists_coeff_two_of_pm_one`, Quinary/PmOne.lean; notes/quinary-pm-one |
| A flat Φ_pqrst has A(pqrs) ≤ 2 and A(pqrt) ≤ 2 when 2DE < s | Lean | `quinary_parents`, Quinary/Parent.lean |
| The same when 6Dg(p + q − 1) < s or 24Dg(p − 1) < s (lone vertex of a box, Minkowski; idea: a model of OpenAI) | Lean (PR 72, merged) | Quinary/Lone.lean, Quinary/ParentLone.lean |
| One-sided parent: pqrs − φ(pqrs) < t and Φ_pqrst flat give A(pqrs) ≤ 2, any s | Lean | `parent_height`; `tower_of_flat`, Quinary/Spine.lean |
| Families: four corners, corner family, close primes (t < s + p), t ≡ ±2, t ≡ ±ℓ via Φ_pqℓ | Lean | see the README table |
| Four primes: s ≡ ±1 and r ≢ ±1 mod pq (ElderSix), s ≡ 2 (ClassTwo), Elder Thm 47 necessary half | Lean | see the README table |
| Column sums C_j of the walk; flat implies \|C_j\| ≤ φ(M); class unit is a root of unity only for u ≡ ±1 | paper | notes/moments §12 |

## 2. The spine

The conjecture splits by which of the two large primes is large compared with the rest. For
5 ≤ p, Quinary/Spine.lean (PR 72) proves the two large cases from four open lemmas, stated
there as `Prop`s, so that closing one in Lean removes it from the statements.

- **Case II** (`case_two`): if s is above one of 2DE, 6Dg(p + q − 1), 24Dg(p − 1), the
  parents Φ_pqrs and Φ_pqrt of a flat Φ_pqrst have height at most 2. **A2** then puts s and t in
  the classes ±1 mod pqr, and **A4** rules that pair of classes out.
- **Case I** (`case_one`): if pqrs < t, the parent Φ_pqrs has height at most 2 with no
  condition on s. **A2** (or **A2low** when s < pqr) makes pqrs a tower base,
  s ≡ ±1 mod pqr. **T5** handles every class of t except ±1 mod pqrs, which is PmOne.
- **Case III** (`flat_case_three`): what is left is s at most each threshold and t < pqrs.
  No spine yet.
- **p = 3** is outside the spine: A2 fails there (height-two classes other than ±1 exist), so
  it needs an explicit list X(m) of classes and the corner identities (A3) on X(m) × X(m).

The open lemmas, as stated in Spine.lean:

- **A2** (four primes, height two). For primes 5 ≤ p < q < r and a prime s with pqr < s:
  if A(pqrs) ≤ 2 then s ≡ ±1 mod pqr.
- **A2low** (small fourth prime). For primes 5 ≤ p < q < r < s with s < pqr: A(pqrs) is at
  least 3.
- **A4** (two ±1 classes). For primes 5 ≤ p < q < r < s < t with s ≡ ±1 and t ≡ ±1 mod pqr,
  and t ≢ ±1 mod pqrs: Φ_pqrst is not flat.
- **T5** (tower bases). For primes 5 ≤ p < q < r < s < t with s ≡ ±1 mod pqr, pqrs < t and
  t ≢ ±1 mod pqrs: Φ_pqrst is not flat.

A fallback for A2 is **P2→1 + C6**: a flat child forces its height-two parent to be flat, and
the open half of Elder's Conjecture 6 (a flat Φ_pqrs has s ≡ ±1 mod pqr).

## 3. Routes

| Route | Target | Idea | Status |
| --- | --- | --- | --- |
| R0 | the spine | Lean reduction with the lemmas as hypotheses | Lean (PR 72, merged) |
| R1 | A2 | large ratio height of u mod r forces column energy above 4φ(m)² | **refuted** (paper, a model of OpenAI): for fixed 5 ≤ p < q there are infinitely many r and inverse classes u, w mod pqr with ratio height going to infinity and energy o(φ(pqr)²), namely w small against r, where E(u) = O(rw) |
| R2 | A2 | explicit witnesses of size 3 for the classes energy cannot see | redesigned: first the classes u ≡ 1/w mod pqr with w ≡ 1 mod pq, where no column can certify height 3 |
| R3 | A4 | extend the four rows of quinary-not-flat/wraps.tex to every residue of w = t⁻¹ mod s; leftover Farey arcs by the two-term lemma | Direct witnesses also reach s < t < pqrs. See §§4.2–4.4 for SignStrip and the first wrap. |
| R4 | T5 | lifting of column sums from base n to base ns | **promoted**, see §4 |
| R5 | Case III, A2low | lone monomials below the thresholds | first part in Lean (PR 72); next: lower thresholds |
| R6 | A2 via P2→1 | a parent coefficient ±2 next to a flat child | started: one block of the child gives no contradiction (the forced pattern extends by an n-periodic correction), so a proof must use two blocks or the whole walk |

**Dead, do not restart:** R1 as stated; mean square or energy alone; sup norm and values on the
unit circle; Kronecker-type caps on conjugates; weight mod 2; one-frequency tests; residue
families one at a time; computations on fixed bases presented as progress.

### W2 handoff for A4 and T5

**A4 and T5 remain open.** For $m=pqr$ and $s\equiv x\pmod m$ with $x=\pm1$,
choose the test according to the information available about $t$.

| Available information | What to try | What it gives |
| --- | --- | --- |
| $ms<t$ and $D<L_m(t)$ | R4, §§4–4.1 | Lift the lower column. The first overlap is a draft for review. |
| $ms<t$ and $t\equiv y=\pm1\pmod m$ | The last argument in §4.1 | An exact column in a restricted range, even though $L_m(t)=D$. |
| $t\equiv y=\pm1\pmod m$ and $s<t$ | R3, §§4.2–4.3 | A coefficient directly, including when $t<ms$. See §4.4 for the Lean handoff. |

**Keep the two inverses separate.** The column calculation uses $w=t^{-1}\bmod ms$.
For the direct coefficient, first take $w_s=t^{-1}\bmod s$ in $[1,s)$.
Use $U=w_s$ for equal signs and $U=s-w_s$ for opposite signs. Test
$\lambda=xU\bmod m$. In the matching-sign case $1<w<s$ implies $U=w$ and
$\lambda=1$. Section 4.2 removes the earlier size bound for **non-flatness**
there. The exact column value in §4.1 still has its own hypotheses.

## 4. The lifting theorem (R4)

**Theorem** (paper; proof by a model of OpenAI, identity and proof checked by a Claude thread
on 2026-12-23, no Lean yet). Let 1 < n be odd and squarefree, g = φ(n), s a prime with
s ≡ ±1 mod n, and u a unit mod ns whose positive inverse w mod ns satisfies 2 ≤ w. Put
B_w = Φ_n(X^w)/Φ_n(X) = Σ b_i X^i. If g(w + 1) < 2s and K·g < max_k |C_k(n, u)| for an integer
1 ≤ K, then K·φ(ns) < max_j |C_j(ns, u)|.

The proof is the exact identity
C_j(ns, u) = s·Σ_{i ≡ wj mod s} b_i·C_{(wj − i)(ws)⁻¹}(n, u) − w·c_n(wj − τ)
(τ = 0 for s ≡ 1, τ = (1 − w)(n − g) for s ≡ −1, c_n a Ramanujan sum), and a support index of
B_w alone mod s. Since |C_j(N, u)| ≤ φ(N)·A(Nt) for a prime N < t in class u, the case n = pqr,
K = 1 proves Φ_pqrst non-flat for every such t: an infinite family inside T5.

**On the ±1 slice** (paper, [PR 74](https://github.com/jorisesch/math/pull/74)).
For $u\equiv1\pmod n$ put $J=wj$. Then $C_j(ns,u)=\sum_i b_i c_{ns}(J-i)$.
For $u\equiv-1\pmod n$ first use $C_j(ns,-u)=-C_{j+u\varphi(ns)}(ns,u)$
and take the inverse of the reflected class in the convolution.

**Open question:** does the column at level ns exceed φ(ns) when several terms of B_w overlap
mod s, that is past g(w + 1) < 2s? Evidence so far says yes and more: on n = 105, s = 211 and
n = 231, s = 461 every class except ±1 has a column above φ(ns), including the classes
u ≡ ±1 mod n where the lower column is blind; with n a product of two primes some classes stay
blind (for example w = n + 1). The lemma T5 needs, in letters: for n = pqr, s ≡ ±1 mod n and
u ≢ ±1 mod ns, some column exceeds φ(ns). It must exclude u ≡ ±2 and ±1/2, where the column can stay below φ(ns) (evidence). The column test only reaches pqrs < t.

### 4.1. The first overlaps (R4, W2)

**Draft for review**, a model of OpenAI. Take $n=m=pqr$, $5\le p$, and now use
$g=\varphi(pq)$ as in the introduction, so $D=(r-1)g$. Write $L_N(u)=\max_j|C_j(N,u)|$.
For $s\equiv\pm1\pmod m$, $w=u^{-1}\bmod ms$ in $[1,ms)$ and integer $1\le K$, the claim is

$$
rgw<3s,\qquad KD<L_m(u)\quad\Longrightarrow\quad KD(s-1)<L_{ms}(u).
$$

This reaches part of $2s\le G=D(w-1)<3s$, where no term is isolated by degree.
The hypothesis on $L_m$ excludes $u\equiv\pm1\pmod m$. The last argument of
this subsection treats some of those classes directly.

**Argument to check.** Suppose the conclusion fails. Off $wj\equiv\tau\pmod m$,
the sum multiplying $s$ in §4 has magnitude at most $KD$ by integrality,
$4|c_m(wj-\tau)|\le D$ and $wD<3s$. For $w=1$ the premise fails, and for $w=2,3$
the isolated indices $0,1$ suffice since $G\le2D<s$ and $b_0=1,b_1=-1$.

For $4\le w$, choose $k$ attaining the lower maximum and put
$X_0=C_k(m,u)$, $Y=C_{k-u}(m,u)$, $Z=C_{k+u}(m,u)$. Pad $b_i$ by zeros.
For $G-2s<i<s$, take $wj$ congruent to $i+wsk$ and $i+s+wsk$ in turn modulo $ms$.
Except at the adjacent residues $\tau-wsk,\tau-wsk-s$ modulo $m$, this gives

$$
|b_i X_0+b_{i+s}Y|<|X_0|,\qquad |b_{i+s}X_0+b_i Z|<|X_0|.
$$

The first forces $|b_i|\le |b_{i+s}|$ and the second the reverse. Since one of
$|X_0+Y|,|X_0-Y|$ is at least $|X_0|$, one fixed sign $\epsilon$ gives
$f_i=b_i+\epsilon b_{i+s}=0$ throughout the interval except at the two residues.

Set $a=\min(r,w)$, $b=\max(r,w)$, $P=\Phi_{pq}$, $F=P(X^a)/P(X)$ and $h=(a-1)g$.
Then $B_w F=F(X^b)$, $G=(b-1)h$ and $h+1<m$. Truncate $f$ to the indicated
interval. On $J=[G-2s+1+h,s-1]$ the product $Ff$ agrees with
$(1+\epsilon X^{-s})F(X^b)$, supported on two distinct residues modulo $b$.

There are at least $bg+2q$ places in $J$. Indeed $3s-rgw$ is positive and
congruent to $\pm3$ modulo $2r$. Equality to $3$ would give $s\equiv1\pmod m$
and hence $q\mid rgw$, impossible. Thus $2q+1\le2r-3\le3s-rgw$.
After trimming $q$ places at both ends, the interval contains zero or lies in
$[0,bh]$. It meets the support of $F(X^b)$ since gaps in $F$ are at most $g$.
A longer gap would split $PF=P(X^a)$ into disjoint ordered products, making a
proper nonzero prefix of $P$ vanish at a primitive $pq$-th root raised to $a$.

At this hit a single pair $X^c(\alpha+\beta X)F$ contributes, since pairs are
spaced by $m$. Its first or last $q+1$ positions lie in $J$ since $h+2\le |J|$.
Reverse by reciprocity if necessary. If $\alpha+\beta\ne0$, offsets $1,2,3$
are nonzero since $F$ begins with four ones. Otherwise offsets $0,p,\min(a,q)$
are nonzero by $(1-X)F=(1-X^p)(1-X^q)P(X^a)/(1-X^{pq})$ and $\gcd(a,pq)=1$.
These are three distinct residues since $q<b$, a contradiction.

**When the lower column is exactly at the threshold** (R4, draft for review,
a model of OpenAI). Keep $5\le p$. Write $s\equiv x$, $u\equiv y\pmod m$
with $x,y\in\{1,-1\}$, and put $d=p+q$. Then $L_m(u)=D$, but

$$
1<w,\quad(q+5)w\le s,\quad (x=y\ \text{or}\ G<ds)
\quad\Longrightarrow\quad C_J(ms,u)=sD+w\quad\text{for some }J.
$$

Here is a way to reconstruct $J$. Let $A=\Phi_m$, $A_l$ its prefix through degree
$l$, and $H=(1-X^m)/A$. Choose $j\in\{1,2,3\}$ with $p\nmid q+j$ and $q+j\ne r$,
and put $k=p-j-1$. Each exclusion costs at most one choice. Below $pq$,
$H/(1-X)$ counts representations by $p,q,r$. There is one at $d$ and none
at $q+j$. Since $A_k=1+\cdots+X^k$, this gives $[X^d]HA_k=1$.

Put $e=E(1-y)/2$ and $i=kw+e+y(d-k)$. Since $m-1\le w$ and
$E=g+r(p+q-1)$, we have $kw\le i<(k+1)w<s$. For $0\le v\le G$ set
$l=\lfloor v/w\rfloor$. Expanding $B_w=A(X^w)H/(1-X^m)$ and using
$H(X^{-1})=-X^{-E}H(X)$ gives $b_v=y[X^{[y(v-e)]_m}]HA_l$, where brackets
in the exponent denote the least residue. Thus $b_i=y$. At $v=i+as\le G$
with $1\le a$, the requested degree is $d+xya$. It is positive by the sign
or degree condition and at most $d+a\le k+a(q+5)\le l$. Here $HA_l$ agrees
with $1-X^m$, so every later term vanishes. Take $wJ\equiv i+wse\pmod{ms}$.
Then $C_e(m,u)=yD$ and $wJ-\tau\equiv yd\pmod m$. Since $\gcd(d,m)=1$,
the correction in §4 is $-w c_m(yd)=w$. This gives the stated column.

### 4.2. A direct coefficient across the whole interval (A4, R3, W2)

**Draft for review**, a model of OpenAI, Café Galois line 578. Allow $3\le p$.
Write $s\equiv x$, $t\equiv y\pmod m$ with $x,y\in\{1,-1\}$, and $\delta=xy$.
Here $w_s$ is the least positive inverse of $t$ modulo $s$. Set $U=w_s$
for $\delta=1$ and $U=s-w_s$ otherwise. Assume $1<U$ and $U\equiv x\pmod m$.

| Signs | Earlier residues of $w_s$ modulo $m$ in [wraps.tex](../quinary-not-flat/wraps.tex), $5\le p$ | Direct coefficient, $3\le p$ |
| --- | --- | --- |
| $x=y$ | $0,2x$ | $x$ |
| $x=-y$ | $x,-x$ | $0$ |

The excluded endpoint $U=1$ under the congruence gives $t\equiv\delta\pmod{ms}$
and is covered by PmOne. There is no further bound on $U/s$ or on the spacing of
$t$. In particular this argument applies also when $s<t<ms$.

**Proof to check.** Write $Ut-Vs=\delta$, $c_1=m$, $c_{-1}=D$,
$I=U-c_x$, $J=t-V-c_y$, $B=D(1-\delta)/2$. Then

$$
[X^{B+It+Js}]\Phi_{mst}=2\delta .
$$

Indeed $0<V<t$, $V\equiv s-U\equiv0\pmod m$ and $t-V\equiv y\pmod m$.
Thus $c_x\le\min(U,s-U)$ and $c_y\le\min(V,t-V)$. The degree is
$st+B+\delta-c_xt-c_ys<st$. Put $A=\Phi_m$ and use the periodic coefficients
$h_i$ of $H=(1-X^m)/A$ padded to length $m$. In
$A(X)A(X^{st})/(A(X^s)A(X^t))$, taking $B+\delta e$ from $A$ has weight
$a_e$ by reciprocity and leaves indices $I-eU+zs,J+eV-zt$ in the reciprocal
series. Nonnegativity forces $0\le z\le e\le D$.

For $\xi=\pm1$, the list $h_{\xi-c_\xi-\xi k}$ for $0\le k\le D$ is
$(-\xi,\xi,0,\ldots,0)$ by $h_0=1,h_1=-1$, the zero gap and
$h_{E-i}=-h_i$. Apply this with $(\xi,k)=(x,e-z),(y,z)$.
The pairs $(e-z,z)=(1,0),(0,1)$ have a negative index. The pairs $(0,0),(1,1)$
both survive. The latter has indices $s-U-c_x,V-c_y$. Since $A$ starts with
$1+X+X^2$ for three odd primes, $a_0=a_2=1$ and each contributes $\delta$.

**Evidence.** Standalone Galileo and the café checked one coefficient for each
sign pair in line 578. Independent review and a Lean proof are still needed.

### 4.3. An interval of inverse residues (A4, R3, W2)

**Draft for review**, a model of OpenAI. **Lean** checks the finite sum under
explicit hypotheses in [SignStrip.lean](../../lean/Math/NumberTheory/Cyclotomic/Quinary/SignStrip.lean),
theorem `Quinary.SignStrip.rawSum`. The passage from primes and cyclotomic
coefficients to these hypotheses is a paper argument awaiting a second reader.

Use $x,y,\delta,B,U,V$ from §4.2 with $0<U<s$, without assuming $U\equiv x$.
Write $\lambda=xU\bmod m$. For $5\le p$, the two rows of
[wraps.tex](../quinary-not-flat/wraps.tex) per sign pair give $\lambda=0,2$,
and §4.2 with PmOne gives $\lambda=1$. The following extends both ends at once.

**Claim.** For every integer $k$ with

$$
1\le k,\qquad (k+2)(E+p-2)<m,
$$

both $\lambda\equiv-k$ and $\lambda\equiv 2+k\pmod m$ give a coefficient
$2xy$ of $\Phi_{mst}$. No condition on $U/s$ is needed. This includes $s<t<ms$.
Indeed, swapping $s,t$ replaces $(U,V)$ by $(t-V,s-U)$ and $\lambda$ by
$2-\lambda$, since $V\equiv(\lambda-1)y\pmod m$. The argument below needs no ordering
of $s,t$. The bound $2m-1\le\min(s,t)$ follows by parity,
so we may take $\lambda=-k$.

**Size of the interval.** Put $R=\max(0,\lfloor(m-1)/(E+p-2)\rfloor-2)$.
The combined exclusions are all residues from $-R$ through $2+R$ modulo $m$.
These are $2R+3$ residues of $\lambda$, not a count of primes or of classes
modulo $ms$. Since $m/p<E$ and $E+p-2=pq+pr+qr-q-r-1<3m/p$, we have
$R\le p-3$, and $3(k+2)\le p$ suffices for the claim. In particular the
number of excluded residues grows with $p$ for arbitrary $q,r$.

**Construction.** We have $U\equiv-kx$ and $V\equiv-(k+1)y\pmod m$.
Let $\beta=1$ if $y=1$ and $t-V=k+2$, and zero otherwise. Take

$$
K=p-3-\beta,\qquad b=k+2+\beta,\qquad
I=U+E[x=1],\qquad J=\begin{cases}b&y=1,\\ E-b&y=-1.\end{cases}
$$

Here brackets denote indicators. Then $0\le J\le E$ and $[t\le J+V]=\beta$,
since $t-V\equiv(k+2)y\pmod m$ and $k+3\le p$. At degree
$N=B+It+Js+Kst$, take $B+\delta e$ from $A(X)$ and $cst$ from $A(X^{st})$.
By reciprocity their weight is $a_e a_c$. All reciprocal indices are

$$
I-eU+zs,\qquad J+eV+(K-c-z)t,
$$

with $0\le e,c\le D$ and integral $z$ making both indices nonnegative.
This parametrization is exact by $Ut-Vs=\delta$ and coprimality. As
$I<s+E$, $J\le E$ and $D+E=m$, we have $N<(K+2)st$, so $c\le K+1$. Also $-1\le z\le K+e-c$, and $0\le z$
if $1\le e$. By periodicity and $h_{E-i}=-h_i$ the product of the two
reciprocal coefficients is $xy\,h_P h_Q$ where

$$
P=E-k+ke+z,\qquad Q=p+k-1-(k+1)e-c-z.
$$

**Why only two terms survive.** For a nonzero product the least residues
of $P,Q$ lie in $[0,E]$. Yet $P+Q=E+p-1-e-c$ and $2E<P+Q+m$, since
$c\le p-2$. A negative sum would therefore have residue greater than $2E$,
which is impossible. Hence $e+c\le E+p-1$, and

$$
0\le P\le E-k+(k+1)(E+p-1)+p-3=(k+2)(E+p-2)<m.
$$

Thus $P\le E$. This rules out $2\le e$ and forces $z=0$ when $e=1$.
At the two edges use $a_i=1$ for $0\le i<p$, $h_0=h_p=1$, $h_1=-1$ and
$h_i=0$ for $2\le i<p$. These follow from $A(X)\equiv 1+\cdots+X^{p-1}$
modulo $X^{p+1}$ and $AH=1-X^m$.

- If $e=0$, the first edge requires $z=k-1$ or $z=k$. The second index is
  then $p-c$ or $p-1-c$. With $z\le K-c$ only $(e,c,z)=(0,0,k-1)$ survives,
  giving $(P,Q)=(E-1,p)$.
- If $e=1$, then $z=0$ and $c\le K+\beta=p-3$. Now $Q=p-2-c$ leaves
  only $(1,p-3,0)$, giving $(P,Q)=(E,1)$.

Both triples are admissible by $k-1\le K$ and the definition of $\beta$.
Each contributes $xy$. This proves the claim subject to review.

### 4.4. SignStrip review and next calculation (W2)

**Lean.** In [SignStrip.lean](../../lean/Math/NumberTheory/Cyclotomic/Quinary/SignStrip.lean),
the namespace is `Quinary.SignStrip`. The symbols `A` and `H` in the file are
integer coefficient functions. The latter is periodic. The proof can be read in three steps.

| Lemmas | What Lean verifies |
| --- | --- |
| `bounds`, `hits` | Every admissible triple satisfies the index bounds. Both proposed triples are admissible, including the case $\beta=1$. |
| `noNegativeSum`, `isolate`, `coefficient` | The support restrictions leave only $(0,0,k-1)$ and $(1,p-3,0)$. Each contributes $xy$ after orientation. |
| `signStrip`, `oriented`, `rawSum` | The sum at the original reciprocal indices equals $2xy$ under the stated hypotheses. |

To check from `lean/` run `lake env lean Math/NumberTheory/Cyclotomic/Quinary/SignStrip.lean`.
The axiom check for `Quinary.SignStrip.rawSum` gives only `propext`, `Classical.choice`
and `Quot.sound`.

**Remaining formalization.** Instantiate `Choices` from the primes and the two
cases for $\beta$. Derive `Edge`, `front`, periodicity and reversal from
$\Phi_m$ and $H$. Construct the finite set `S` of exactly the `Admissible`
triples and prove that the coefficient at $N$ is the sum in `rawSum`.
Finally transport the result to $\lambda=2+k$ by swapping $s,t$. This would
formalize the interval in §4.3. The full `A4` hypothesis in
[Spine.lean](../../lean/Math/NumberTheory/Cyclotomic/Quinary/Spine.lean) would still remain.

**First wrap to investigate** (draft calculation, a model of OpenAI).
Keep $1\le k\le p-3$ and the construction for $\lambda=-k$, but allow
$\Delta=(k+2)(E+p-2)-m$ to be nonnegative. The terms with $P<m$ still
give the same two contributions. Let $W$ be the sum of $a_e a_c h_P h_Q$
over admissible triples with $m\le P$. The coefficient is $xy(2+W)$,
so **flatness requires $W\in\{-3,-2,-1\}$** at this degree.

For each extra nonzero term write $P=jm+u$ with $1\le j$ and $0\le u\le E$.
Set $T=P+Q=E+p-1-e-c$ and $d=K+e-c-z$. Both are nonnegative by the
bounds preceding the estimate on $P$. Since $T<m$ and $2E<m$ for $5\le p$,
the two least residues add to $T$, so $0\le T-u\le E$.
Substituting $z=K+e-c-d$ and $e=E+p-1-c-T$ in $P=jm+u$ gives

$$
\Delta=(j-1)m+u+(k+1)T+(k+2)c+\beta+d.
$$

In the first range $0\le\Delta<m$, only $j=1$ is possible. This restricts
the extra terms to $(k+1)T\le\Delta$ and $(k+2)c\le\Delta$. The next step
is to use the signs of $a_e a_c h_u h_{T-u}$ over that range to rule out
the three values of $W$, or to find where this particular coefficient fails.
A failure at one degree would leave other coefficients to check.

## 4A. Four primes: state of A2, A2low and P2→1 (W1)

Nothing in this section closes a lemma. It records what was derived on 2026-12-23 so that it is
not derived again. Notation: $n=pq$, $g=\varphi(n)$, $m=nr$, $b_e=[X^e]\Phi_n$,
$\gamma(z)=-[X^{z \bmod m}]\psi_m$, and for a prime $s>m$ in the class $u$ the walk
$V_k(x)=\sum_{l\le k}a_m(l)\,\gamma(x-lu)$, whose entries are the coefficients of $\Phi_{ms}$.

### 4A.1. P2→1: one block of the child is consistent (paper)

Let $n\ge2$, let $t$ be a prime with $n-\varphi(n)<t$, write $c$ for the coefficients of
$\Phi_{nt}$, and suppose $c$ takes values in $\{-1,0,1\}$ while $a_n(i_0)=2\sigma$ with
$\sigma=\pm1$. Since $t$ exceeds $\deg\psi_n$, the identity
$\Phi_{nt}(X)(X^n-1)=\Phi_n(X^t)\psi_n(X)$ gives, for $0\le e<t$,

$$
c(ti_0+e-n)-c(ti_0+e)=2\sigma\,\psi_n(e),
$$

so on $S=\operatorname{supp}\psi_n$ the child is forced: $c(ti_0+e)=-\sigma\psi_n(e)$ and
$c(ti_0+e-n)=\sigma\psi_n(e)$. Put $\delta(y)=c(ti_0+y)+\sigma\psi_n(y)$ for $-\varphi(n)\le y<t$.
The identity $\Phi_{nt}\Phi_n=\Phi_n(X^t)$ at the degrees $ti_0+e$, $0\le e<t$, together with
$\Phi_n\psi_n=X^n-1$, gives $\sum_k a_n(k)\delta(e-k)=\sigma([e=0]+[e=n])$, and the block
$ti_0-n+y$ gives the same equation for the same $\delta$ on $[0,t)$. Solving with $a_n(0)=1$:
on $[0,t)$, $\delta$ is $-\sigma\psi_n(y)$ for $y<n$ and $-2\sigma\psi_n(y \bmod n)$ for $n\le y$,
plus an $n$-periodic correction $H=P\psi_n$ with $\deg P<\varphi(n)$ fixed by the values of
$c$ on the $\varphi(n)$ places before the block. The forcing asks $H=\sigma\psi_n$ on $S$ and
$|H|\le1$ elsewhere, and $P=\sigma$ satisfies both. **So no contradiction comes from one
block.** A proof of P2→1 must couple at least two blocks $i_0$, $i_1$ (for instance two
parent coefficients, or a parent coefficient and the end $W_{\varphi}=0$ of the walk).

### 4A.2. R2: the classes $u\equiv1/w$ with $w\equiv1 \pmod n$, rows below $r$ (paper)

Assume $2\le w$, $w\equiv1\pmod n$, $gw<r$, and let $u=w^{-1}\bmod m$, so $u\equiv1\pmod n$.
For $k<r$ we have $a_m(l)=-\psi_n(l \bmod n)$, and $\gamma(ir+e)=-b_e\psi_n(i)$ for
$0\le e\le g$, zero otherwise. Write $x=ku+y$. For each $0\le e\le g$ exactly one
$0\le j<r$ has $(y+ju)\bmod r=e$, namely $j_e=(e-y)w \bmod r$. As $e$ runs over $[0,g]$ these
form one progression of step $w$ that wraps modulo $r$ at most once, and because
$w\equiv1\pmod n$ the index $i$ of $\gamma$ is constant on each of the two pieces, $i_1$ and
$i_1+1$. Hence

$$
V_k(ku+y)=-\psi_n(i_1)\,P_1-\psi_n(i_1+1)\,P_2,\qquad
P_\nu=\sum_{e\in I_\nu}b_e\,\psi_n\bigl((\kappa-e)\bmod n\bigr),
$$

where $I_1$ is an initial segment of $[0,g]$, $I_2$ an interval, and $\kappa$ depends only on
$k$, $y$, $r$ modulo $n$. In the column $y=g$ this is
$V_k(ku+g)=-\psi_n(k)-\sum_{e\le e_0}b_e\psi_n(\kappa-e)$ with $\kappa=k-r+g$ and
$e_0=g-\lceil(r-k)/w\rceil$. The prefix sums $\sum_{e\le e_0}b_e\psi_n(\kappa-e)$ lie in
$\{-1,0,1\}$ (the prefix bound on page 3 of the note behind §1 of R1, paper), so
**$|V_k(ku+g)|\le2$ for every $k<r$**. A coefficient 3 below row $r$ would need both pieces,
with $P_2$ an interval sum of size 2. Evidence: in the computed cases with $gw<r$ the first
coefficient of size 3 lies above row $r$ and is a sum of many terms, so a witness for this
family has to be found in the rows $r\le k$, where $a_m(l)=-\sum_i b_i\psi_n(l-ir)$ has several
layers. When $r<gw$ the progression is cut short and the column $y=g$ can reach 3 below row
$r$ (evidence).

### 4A.3. A2low: the low rows (paper) and a test (evidence)

For $r<s<m$ and $N<\min(ps,m)$, since $a_m(i)=1$ for $i<p$ and $1/\Phi_m$ has the $m$-periodic
coefficients $\gamma$,

$$
a_{ms}(N)=\sum_{0\le j\le N/s}\gamma(N-js),\qquad \gamma(ir+e)=-b_e\,\psi_n(i).
$$

Two terms $j<j'$ can both be nonzero only if $(j'-j)s$ is within $g$ of a multiple of $r$,
with $j'-j<p$, so these rows give a coefficient 3 only for $s$ whose multiples $hs$,
$1\le h<p$, come that close to $r\mathbb Z$. The general $s<m$ needs the deeper rows as in §4A.2.
Evidence: for $(p,q,r)=(5,7,11)$ and $(5,7,13)$ every prime $r<s<m$ gives $3\le A(pqrs)$.

## 5. How to contribute

- Claim one ledger lemma at a time and say which route you use.
- Primes as letters. Computations on fixed bases may test a letters statement, never replace it.
- Tag every claim Lean, paper or evidence. A paper claim needs a second reader before it is
  marked checked.
- Read the notes that touch your lemma first (quinary-not-flat alone is long), so as not to
  re-derive what is there.
- Write inequalities with < and ≤ only, smaller side on the left, as in Lean.
- New Lean goes in `lean/Math/NumberTheory/Cyclotomic/Quinary/`; a proved lemma replaces its
  hypothesis in Spine.lean. Credit outside models as "a model of OpenAI".

## 6. Ledger

| Lemma | Status | Workstream | Where |
| --- | --- | --- | --- |
| R0 spine | Lean (PR 72, merged) | W3 | Quinary/Spine.lean |
| Parents without spacing | Lean (PR 72, merged) | W3 | Quinary/ParentLone.lean |
| A2 | open. R1 refuted; R2: below row r the family u ≡ 1/w, w ≡ 1 mod pq gives at most 2 in the column ku + g, so witnesses lie deeper (§4A.2) | W1 | §4A |
| A2low | open. Low rows give 3 only when some hs, h < p, is within g of a multiple of r (§4A.3) | W1, W3 | §4A.3 |
| A3 (p = 3) | open | later | |
| A4 | open. Interval of inverse residues in draft, including s < t < pqrs. Cancellation in the first wrap remains unresolved. | W2 | §§4.2–4.4 |
| SignStrip | Lean checks the conditional finite sum. Deriving it from the cyclotomic coefficient remains open. | W2 | [§4.4](#44-signstrip-review-and-next-calculation-w2) |
| T5 | open. The original lift is checked. The exact column on part of the ±1 slice is a draft. The full convolution inequality remains open. The column lemma must exclude u ≡ ±2, ±1/2 | W2 | §§4–4.3 |
| Lifting theorem | paper, checked in the original range. First overlaps for 5 ≤ p and rgw < 3s (draft for review) | W2 | §§4–4.1, notes/moments §13 (PR 74) |
| P2→1 | open. One block of the child is consistent (paper, §4A.1); a proof must couple two blocks | W1 | §4A.1 |
| C6 (four primes) | open | W1 | |
| Case III | no spine | W3 | |

Workstreams: W1 four primes (A2, A2low, P2→1, C6), W2 five primes from the ±1 slice outward
(A4, T5), W3 the spine and parents in Lean (R0, R5, Case III).
