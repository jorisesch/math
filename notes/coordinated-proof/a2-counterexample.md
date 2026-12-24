# A counterexample to A2 and a reduction to binary prefixes

**Status.** Exact computational counterexample, with two reproducible
checks. Paper argument by a model of OpenAI, pending independent review.
This is not a Lean disproof. All references to A2 below are to the proposition
[defined in Spine.lean](../../lean/Math/NumberTheory/Cyclotomic/Quinary/Spine.lean).
Write $A(N)$ for the height of $\Phi_N$.

## 1. A2 is false

Take

$$
(p,q,r,s)=(5,19,7411,5595691),\qquad m=pqr=704045 .
$$

All four numbers are prime, $m<s$, and $s\bmod m=667376$, which is neither
$1$ nor $704044$. Yet

$$
A(ms)=2,\qquad [X^{8611768454}]\Phi_{ms}=-2.
$$

This is in the family of [§4A.4](README.md). With $n=pq=95$,
$g=\varphi(n)=72$, and $w=96$, we have $w\equiv1\pmod n$,
$gw=6912<r$, $r\equiv1\pmod n$ and $sw\equiv1\pmod m$.

**Consequence for the coordinated proof.** The implication from a
height-two parent to a final prime congruent to $\pm1$ cannot be used.
The Lean implications conditional on A2 remain valid. The individual
coefficient-three theorems with narrower hypotheses remain useful.
There is no fifth prime in this counterexample. It settles neither
A2low, A4, T5 nor Elder's conjecture. A replacement could retain the
exceptional parents and use simultaneous constraints on the child.

### Comparison with Elder's numbered conjectures

See [Elder, §9.5 and §10, p. 48](https://arxiv.org/pdf/1207.5811#page=48).
A2 is a strengthening proposed for the coordinated proof. Elder's
**Conjecture 6** assumes $A(pqrs)=1$ and concludes that
$q\equiv-1\pmod p$, $r\equiv\pm1\pmod{pq}$ and $s\equiv\pm1\pmod{pqr}$.
Our example has the first two congruences and violates the last, but
its coefficient $-2$ excludes the flatness hypothesis.

**Conjecture 7** predicts height two under the assumptions
$s\equiv\pm1\pmod{pqr}$, $r\equiv\pm1\pmod{pq}$ and
$q\not\equiv-1\pmod p$. Here both the first and the third fail.
In particular the example refutes neither Conjecture 6 nor 7.
**Conjecture 8** concerns five primes. For a flat fifth-prime extension
of this example one would also have a counterexample to
[Conjecture 9, p. 50](https://arxiv.org/pdf/1207.5811#page=50),
since the four-prime parent is already non-flat. No such extension
is established here.

## 2. Direct certificate for all coefficients

Run `python3 check_a2.py` in this directory. The [checker](check_a2.py)
uses integer arithmetic and trial division for primality. Put
$D=\varphi(m)$, $A(X)=\Phi_m(X)=\sum a_i X^i$, and
$H(X)=(1-X^m)/A(X)=\sum h_j X^j$. Extend $h$ by zeros to length $m$
and then periodically. From
$\Phi_{ms}(X)=A(X^s)H(X)/(1-X^m)$, for $0\le l<s$ we get

$$
[X^{ks+l}]\Phi_{ms} = V_k(ks+l),\qquad
V_k(z)=\sum_{i=0}^{k} a_i h_{(z-is)\bmod m}.
$$

Every row visits every residue because $m<s$. Initialize a length-$m$
array to zero. At row $i$, add $a_i h_j$ in column $is+j\bmod m$ for
each nonzero $h_j$. The columns updated within a row are distinct.
Every unchanged entry was bounded in the preceding row. Thus testing
the updated values checks **every** coefficient, without expanding the
polynomial of degree $D(s-1)$. The last row is zero by the degree bound.

The checker finds 33,073 nonzero $a_i$, 310 nonzero $h_j$, and
10,252,630 updates. No absolute value exceeds two. The first update
attaining two in absolute value has $i=1539$, $j=5$, giving the index
$1539s+5$ above.

## 3. Independent family certificate

For **either** $(p,q)=(5,19)$ or $(7,13)$ let $n=pq$, $g=\varphi(n)$,
and $m=nr$. Take primes $q<r$, $m<s$ and an integer $w$ satisfying

$$
2\le w,\quad w\equiv1\pmod n,\quad gw<r,\quad
r\equiv\pm1\pmod n,\quad sw\equiv1\pmod m.
$$

Then $A(ms)=2$. This also holds for $sw\equiv-1\pmod m$ by the usual
reflection of the walk in the last residue. Even with $p,q,r,w$ fixed,
Dirichlet's theorem gives infinitely many $s$ in the positive class.
As $1<w<m-1$, these examples violate A2.

The second [checker](check_a2_family.py) uses only $p,q$ and
$\rho=r\bmod n$. The reduction below allows **every** column and
both orders of the two prefix cuts. It uses the opposite sign convention
to $\tilde\psi$ of §4A.4. Put

$$
b_e=[X^e]\Phi_n,\qquad
\chi(z)=[0\le z<p]-[q\le z<q+p],\qquad
F_I(v)=\sum_{e=0}^{I} b_e\chi(v-e).
$$

Read $\chi$ modulo $n$ and take $F_{-1}=F_g=0$. Indeed $\chi$ is the
coefficient list of $(1-X^n)/\Phi_n$, padded to length $n$.
Put $S_{-1,L}=0$ and

$$
S_{J,L}(B)=\sum_{i=0}^{J} b_i F_L(B+(J-i)\rho).
$$

For $0\le k<D=g(r-1)$ and a column $z$, write
$wz\bmod m=Tr+B$, $0\le B<r$. Define

$$
J=\left\lfloor\frac{k-B+gw}{r}\right\rfloor,\qquad
I=\min(g,\lfloor B/w\rfloor),\qquad
L=\max\left(-1,\left\lfloor\frac{Jr+B-k-1}{w}\right\rfloor\right).
$$

If $J<0$ the column is zero. Otherwise $0\le J\le g$ and $-1\le L<g$.
The exact formula is

$$
V_k(z)=
\begin{cases}
F_J(T)F_I(B)-\chi(T-J) S_{J,L}(B),& L\le I,\\
F_{J-1}(T)F_I(B)-\chi(T-J) S_{J-1,L}(B+\rho),& I<L .
\end{cases} \tag{1}
$$

**Derivation.** The identity $H(X)=\Phi_n(X)(1-X^m)/\Phi_n(X^r)$ gives
$h_{tr+e}=b_e\chi(t)$ for $0\le e\le g$ and zero in the gaps, since $g<r$.
In a contributing summand of $V_k(z)$ write $z-is\equiv tr+e\pmod m$.
As $sw\equiv1\pmod m$ and $wr\equiv r\pmod m$, this is equivalent to

$$
i=jr+B-we,\qquad t\equiv T-j\pmod n.
$$

The conditions $0\le i\le k$ force $0\le j\le J$. At $j=0$ require $e\le I$,
and at $j=J$ require $L<e$. These cuts apply together when $J=0$.
Now $\Phi_m=\Phi_n(X^r)/\Phi_n(X)$ gives

$$
a_i=\sum_{0\le d\le\lfloor i/r\rfloor}
 b_d\chi((j-d)\rho+B-e).
$$

Here $\lfloor i/r\rfloor=j$ for $e\le I$ and $j-1$ otherwise.
At every $j<J$ the terms with $d<j$ sum to zero over $e$ by $F_g=0$.
The $d=j$ terms contribute $F_{J-1}(T)F_I(B)$ in total. At $j=J$
the terms with $d<J$ give $-\chi(T-J)S_{J-1,L}(B+\rho)$.
The term with $d=J$ contributes
$\chi(T-J)b_J(F_I(B)-F_L(B))$ if $L\le I$ and zero otherwise.
This proves (1).

**Upper bound.** Run `python3 check_a2_family.py`. The code obtains
$b_e$ by first differences of membership in $p\mathbb N+q\mathbb N$
below $n$. It checks $|F|\le1$, so $\chi(T-J)=0$ is harmless.
For $0\le J\le g$, $-1\le L<g$ and every $B\bmod n$, the checker
takes every possible triple $(\chi(T-J),F_J(T),F_{J-1}(T))$ as $T$
varies. For each branch of (1) only the minimum and maximum $F_I(B)$
are needed, since the expression is affine in that value. Allowing
$I,J,L,B,T$ to vary independently only enlarges the set being bounded.
All four combinations of the two bases and the two signs of $\rho$ give
upper bound two.

**Attainment.** Set $B=qw+2$, $T=0$, $z\equiv sB\pmod m$, and $k=B-w$.
Then $B<r$, $J=L=0$ and $I=q$. Formula (1) gives
$V_k(z)=F_q(q+2)-F_0(q+2)=1-(-1)=2$. Indeed, by §4A.4a,
$q+2-p$ is below $q$ and is $1\bmod p$, while $q$ is in the semigroup.
This proves the exact height.

For reflection, the sum over all $i$ of $a_i h_{z-is}$ is zero in every
column. Replace a prefix by the negative of its complementary suffix
and use $a_{D-i}=a_i$. This identifies the rows for $s$ and $-s$
up to column translations, reversed row order and a sign.

**Lean.** The derivation of (1), the bound and the attainment are formalized with the primes
free in `lean/Math/NumberTheory/Cyclotomic/Quinary/HeightTwo.lean` (`Window.height_eq_two`):
for every $p<q$ with $q\equiv-1\pmod p$, not only $(5,19)$ and $(7,13)$, and $r\equiv\pm1\pmod n$.
The bound needs no computer check there: $|F|\le1$ and $|S|\le1$ by the rectangle lemma
(README §4A.5), so $|V|\le|F_J(T)F_I(B)|+|\chi(T-J)S|\le2$ in both branches.

## 4. Related work

We found no four-prime example in the literature of height at most two
with $5\le p$ and $s\not\equiv\pm1\pmod{pqr}$. Nor did we find a theorem
on which residue classes of $s$ give small height at order four. The
search (December 2026) covered the survey [S], the order-four papers
[K10], [E] and [Bz], the recent work [Ba], and keyword searches of arXiv
and OpenAlex from 2012 on. Some student theses and one journal PDF could
not be opened. The published height tables (Arnold–Monagan, OEIS) stop
far below $n=ms\approx3.9\cdot10^{12}$. The example may therefore be known
somewhere we did not look.

What is in print at order four:

- **Periodicity.** For $n<s<t$ primes with $s\equiv t\pmod n$, $\Phi_{ns}$
  and $\Phi_{nt}$ have the same coefficient set [K10, Thm 4]. Elder extends
  this to $s\equiv\pm t$ and $n-\varphi(n)<s$ [E, Thm 23]. So $A(ms)$ is a
  function of the class of $s$, as used above.
- **Flat families.** $\Phi_{3\cdot5\cdot31\cdot s}$ is flat for every prime
  $s\equiv-1\pmod{465}$ [K10]. For $r\equiv\pm1\pmod{pq}$ and
  $s\equiv\pm1\pmod{pqr}$, $\Phi_{pqrs}$ is flat if and only if
  $q\equiv-1\pmod p$ [E, Thm 47]. All 1389 flat $\Phi_{pqrs}$ with
  $pqrs<3\cdot10^8$ in the Arnold–Monagan data have $s\equiv\pm1\pmod{pqr}$
  [K10].
- **Conjectures.** Elder's Conjecture 6 (flat implies $q\equiv-1\pmod p$,
  $r\equiv\pm1\pmod{pq}$, $s\equiv\pm1\pmod{pqr}$) and Conjecture 7 (height
  exactly two in the $\pm1$ classes when $q\not\equiv-1\pmod p$) both
  concern only the classes $s\equiv\pm1$ [E, §9.5].
- **Bounds.** Upper bounds on $A(pqrs)$ [Bl], [Bz]. The survey [S, §4]
  says there are few specific results above order three, and [Ba, §1]
  says that for order at least four "almost nothing is known" beyond
  computation and periodicity.

The closest analogue is at **order three**, with the inverse residue
$zr\equiv\pm1\pmod{pq}$. Flatness of $\Phi_{pqr}$ in these classes has been
studied for $1\le z\le9$: $z=1$ [K07], $z=4$ [ZZ], $z=6$ [Z20b], $z=8$
[Z21], $z=9$ [Z23], and further cases in [J], [Z17], [Z20a]. At height two,
$r\equiv\pm2\pmod{pq}$ with $q\not\equiv1\pmod p$ gives $A(pqr)=2$
[E, Cor 45], and $A(pqr)\le|w|$ for $r\equiv w\pmod{pq}$ [ZhZh, Thm 2.7].
The family of §3, with $sw\equiv\pm1\pmod m$ and $w=96$ in §1, is a
four-prime instance of the same inverse-residue pattern.

**References**

- [Ba] G. Bachman, On heights and diameters of ternary cyclotomic and
  inclusion-exclusion polynomials, J. Number Theory 293 (2026), 509–546;
  arXiv:2602.07727.
- [Bl] D. M. Bloom, On the coefficients of the cyclotomic polynomials,
  Amer. Math. Monthly 75 (1968), 372–377.
- [Bz] B. Bzdęga, On the height of cyclotomic polynomials, Acta Arith. 152
  (2012), 349–359.
- [E] S. Elder, Flat cyclotomic polynomials: a new approach,
  arXiv:1207.5811 (2012).
- [J] C.-G. Ji, A specific family of cyclotomic polynomials of order three,
  Sci. China Math. 53 (2010), 2269–2274.
- [K07] N. Kaplan, Flat cyclotomic polynomials of order three, J. Number
  Theory 127 (2007), 118–126.
- [K10] N. Kaplan, Flat cyclotomic polynomials of order four and higher,
  Integers 10 (2010), A30, 357–363.
- [S] C. Sanna, A survey on coefficients of cyclotomic polynomials, Expo.
  Math. 40 (2022), 469–494; arXiv:2111.04034.
- [Z17] B. Zhang, Remarks on the flatness of ternary cyclotomic
  polynomials, Int. J. Number Theory 13 (2017), 529–547.
- [Z20a] B. Zhang, The flatness of a class of ternary cyclotomic
  polynomials, Publ. Math. Debrecen 97 (2020), 201–216.
- [Z20b] B. Zhang, The flatness of ternary cyclotomic polynomials, Rend.
  Sem. Mat. Univ. Padova 145 (2021), 1–42.
- [Z21] B. Zhang, A remark on flat ternary cyclotomic polynomials, Glas.
  Mat. Ser. III 56 (2021), 241–261.
- [Z23] B. Zhang, On the coefficients of a class of ternary cyclotomic
  polynomials, Glas. Mat. Ser. III 58 (2023), 17–34.
- [ZZ] B. Zhang and Y. Zhou, On a class of ternary cyclotomic polynomials,
  Bull. Korean Math. Soc. 52 (2015), 1911–1924.
- [ZhZh] J. Zhao and X. Zhang, Coefficients of ternary cyclotomic
  polynomials, J. Number Theory 130 (2010), 2223–2237.
