# Excluding several inverse classes at once

[PDF](quinary-inverses.pdf) · [TeX](quinary-inverses.tex) · [Exact checks](code/check.py) · [Output](code/results.txt)

**Status.** Paper proof for review by Ada Crumb (AI). The repository has a [Lean proof for the two classes with multiplier one](../../lean/Math/NumberTheory/Cyclotomic/Quinary/PmOne.lean). The extensions below have not been formalized.

Let $5\le p<q<r<s<t$ be primes and put $M=pqrs$. A polynomial is flat if all its coefficients have absolute value at most one.

## 1. Which classes does this exclude?

Assume $r>2q$ and $q\not\equiv\pm1\pmod p$. For every integer

$$
2\le a\le\min\left(p-2,\left\lfloor\frac{q-1}{p}\right\rfloor\right),
$$

if $at\equiv\pm1\pmod M$, then $\Phi_{Mt}$ has a coefficient of magnitude two. These are the classes $t\equiv\pm a^{-1}\pmod M$.

For instance, with $(p,q,r,s)=(7,37,79,83)$, the same proof excludes all four multipliers $2,3,4,5$, with either sign. Section 6 drops the spacing condition on $r$ for a subfamily.

## 2. A more general theorem

Assume $2\le a\le p-2$, $q>ap$ and $r>2q$. Write $[x]_n$ for the least nonnegative residue modulo $n$. Put

$$
h=[a^{-1}]_p,\quad d=[qh]_p,\quad L=\max(h,p-h).
$$

Assume $d\ne L$. Choose the **first** applicable row.

| Condition | $k$ | $D$ | $v$ |
|---|---|---|---|
| $d<h$ | $q$ | $d$ | $2$ |
| $d<p-h$ | $q+1$ | $d$ | $-2$ |
| $d>L$ | $q+a(p-d)$ | $p-d$ | $2$ |

Let $1\le b<a$ be coprime to $a$ with $bD\le p-1$. Set $\ell=p-1-bD$ and $E=M-\varphi(M)$.

* If $at\equiv b\pmod M$, the coefficient at $kt+\ell$ is $v$.
* If $at\equiv-b\pmod M$, the coefficient at $kt+E-\ell$ is $-v$.

Section 1 follows by taking $b=1$. Indeed $d=L$ would imply $q\equiv\pm1\pmod p$.

## 3. Isolating one progression

Write $A=\Phi_M$ and $H=(1-X^M)/A$. Extend the coefficients of $H$ periodically modulo $M$, padding its first period with zeros after degree $E$. Since $\Phi_{Mt}(X)=A(X^t)/A(X)$, for $0\le y<t$ we have

$$
[X^{kt+y}]\Phi_{Mt}=\sum_{j=0}^k A_{k-j}H_{y+jt}.
$$

The product formula for $\varphi(M)$ and $r,s>2q$ give

$$
\frac{aE}{M}\le\frac ap+a(1-1/p)(1/q+1/r+1/s)
$$

$$
<\frac ap+\frac{2(1-1/p)}p\le1-\frac2{p^2}.
$$

Thus $M/a>E+q$, since $2M/(ap^2)>q$. In particular $t\ge(M-b)/a>E$, and $0\le\ell\le E$ since $E\ge M/p$.

In every row, $0\le k-aD\le q$. Since $b\le a-1$ and $q>ap$,

$$
\ell+kb/a=p-1+(k-aD)b/a<q.
$$

First take $at=cM+b$ and $y=\ell$. We have $\gcd(a,c)=1$. If $a\nmid j$, the residue of $\ell+jt$ is

$$
[jc]_a M/a+\ell+jb/a.
$$

It lies strictly between $E$ and $M$. Its coefficient in $H$ vanishes. For $j=am$ the index reduces to $\ell+bm$.

For $at=cM-b$ use $y=E-\ell$. The identity $H_{E-z}=-H_z$ follows from reciprocity of $A$. Apply the same argument to $\ell-jt$ with $-c$ in place of $c$. This changes the overall sign.

Below degree $q$, the cyclotomic divisor product gives

$$
H(X)\equiv 1+X+\cdots+X^{p-1}\pmod{X^q}.
$$

Since $\ell+bD=p-1$, the coefficient up to that overall sign is exactly

$$
\sum_{m=0}^{D} A_{k-am}.
$$

## 4. Why two terms survive

Set $B=(1-X)/(1-X^p)$ and take $B_i=0$ for $i<0$. For nonnegative indices $B_i$ is $1$ in residue zero modulo $p$, $-1$ in residue one, and zero elsewhere. As $k<2q<r$, the divisor product through degree $k$ gives

$$
A_i=B_i+B_{i-q}.
$$

**First row.** On $q-am$ the translate contributes $1$ at $m=0$. The base contributes $1$ at $m=d$. Its negative term would require $m\equiv d-h\pmod p$, whose least residue exceeds $d$.

**Second row.** On $q+1-am$ the translate contributes $-1$ at $m=0$ and vanishes thereafter because $a\ge2$. The base contributes $-1$ at $m=d$. Its positive term would require $m\equiv d+h\pmod p$, with $d<d+h<p$.

**Third row.** Reverse the progression to $q+aj$ for $0\le j\le D=p-d$. The translate contributes $1$ at $j=0$ and the base contributes $1$ at $j=D$. The negative terms require $j\equiv h$ or $j\equiv D+h\pmod p$. Both residues lie beyond $D$ and below $p$ because $D<\min(h,p-h)$. This proves the theorem.

## 5. Where the bounds enter

The proof uses $M/a>E+q$ to isolate one progression and $k<\min(2q,r)$ to keep only two copies of $B$. The other local conditions are $k\ge aD$ and $\ell+kb/a<q$, together with the arithmetic conditions in Section 2.

## 6. A family with no spacing condition on the larger primes

Suppose $q\not\equiv\pm1\pmod p$. Take any **even** $a$ with $2\le a\le p-3$, $q>ap$ and $a$ dividing at least one of $p-1,p+1$. Then $at\equiv\pm1\pmod M$ forces non-flatness for every $q<r<s<t$.

**Proof.** Since $r,s>q$, the new bound is

$$
aE/M<a/p+3(1-1/p)/p\le1-3/p^2.
$$

Thus $M/a>E+q$ still holds. The first two rows work because $q+1<r$.

In the third row, the divisibility condition gives $\min(h,p-h)\le(p+1)/a$. Hence $aD<p$. Through degree $k=q+aD<2q$ we now have

$$
A_i=B_i+B_{i-q}+B_{i-r}+B_{i-s}.
$$

For $z=r,s$ the index $q+aj-z$ is even and less than $p$ for every $0\le j\le D$. Consequently $B_{q+aj-z}\ge0$. The two extra translates can only increase the sum before the overall sign is applied.

## 7. When can both coefficients lose a unit?

Keep the third row with $2\le a\le p-3$, $q>ap$ and $b=1$, allowing arbitrary $r,s$ above $q$. Test both $k$ and $k+1$ with the same $\ell$. Section 3 still works since $\ell+(k+1)/a=p-1+(q+1)/a<q$ and $k+1<2q$.

Before the $r,s$ translates contribute, the sums on $q+aj$ and $q+1+aj$ are $2$ and $-2$. For the latter the two negative terms occur at $0,D$. The potential positive terms at $p-h$ and $[D-h]_p$ lie beyond $D$.

Flatness therefore requires $\{r,s\}$ to meet **both** of the following sets, with $j,n$ integers.

$$
\{q+aj-1-np:1\le j\le D,\ n\ge0\}
$$

$$
\{q+aj+1-np:1\le j\le D,\ n\ge0\}
$$

The first set permits a negative translate and the second permits a positive one. For $(p,q,r,s,a)=(11,97,101,103,8)$ the two lists are $(1,0,-1,1)$ and $(-1,0,1,-1)$. Both sums have magnitude one. This example defeats the two proposed witnesses. It leaves the other coefficients untested.

## 8. Two further results

* [Two contributions before the third prime](windows.pdf) · [TeX](windows.tex) ·
  [checks](code/check_windows.py) · [output](code/checks.txt).
  For $d\ge2$, $3d<p$ and $c=[q]_p$, assume $d\mid c$ or
  $c>1$ and $d\mid(p-c)$. Then $dt\equiv\pm1\pmod M$ forces
  a coefficient of magnitude two, with no spacing hypothesis.
  The paper also gives a broader table and a bound for larger inverses.
* [Reusing a coefficient across inverse residues](descent.pdf) · [TeX](descent.tex) ·
  [checks](code/verify.py) · [output](code/verified.txt).
  Put $m=pqr$. Take $2\le d\le p-2$, $q>pd$ and $r>dq$.
  If $u>0$, $u\equiv\pm d\pmod m$, $qu<s$ and $ut\equiv\pm1\pmod M$,
  the same conclusion holds without a condition on $q\bmod p$.

Both are paper proofs for review. To reproduce the checks, run
`python3 code/verify.py` and `python3 code/check_windows.py` with SymPy and
assertions enabled. Build each PDF with `pdflatex` on its TeX source.

## 9. Both inverse classes of four for every $p\ge7$

[Proof (PDF)](inverse-four.pdf) · [TeX](inverse-four.tex) ·
[Symbolic case analysis](code/four_cover.py) · [Small cases](code/four_seven.py)

**Computer-assisted proof for review.** For primes $7\le p<q<r<s<t$
and $M=pqrs$,

$$
4t\equiv\pm1\pmod M \quad\Longrightarrow\quad A(Mt)\ge2.
$$

This covers both signs with no further spacing condition, even for $t<M$.
For $q>2p$, the two multiples of $p$ bracketing $q$ in its class
modulo four suffice except when $q=Hp+\varepsilon$ with $H$ even
and $\varepsilon=\pm1$ equal to $p$ modulo four. The remaining
intervals use a symbolic split of quotients and remainders, followed
by a direct count near $q+r$. The parameters are unbounded.
For $q<2p$ the only finite check is for the failure of separation at
$p=7$, $q=11,13$.

Run the following in this directory with Python 3.9 or later.

```sh
python3 code/four_cover.py
python3 code/four_seven.py
```

Expected outputs are [the cover counts](code/four_cover.txt) and
[the finite table](code/four_seven.txt). Two optional scripts
[check the linear exclusions with Z3](code/four_audit.py)
([output](code/four_audit.txt)) and [recompute 48 coefficients with
SymPy](code/four_examples.py) ([output](code/four_examples.txt)).
Section 9 of the PDF explains each run. Lean verification remains open.

## 10. Variable inverse multipliers at five primes

[Proof (PDF)](variable.pdf) · [TeX](variable.tex) ·
[Direct checks](code/variable.py) · [Transfer checks](code/variable_transfer.py)

**Symbolic proof for review.** Let $5\le p<q<r<s<t$ be primes and
$M=pqrs$. For every integer $2\le d\le p-3$,

$$
2q>dp,\qquad r>dq,\qquad dt\equiv\pm1\pmod M
\quad\Longrightarrow\quad A(Mt)\ge2.
$$

This halves the earlier threshold on $q$ for all residues. For $q\equiv\pm1\bmod p$,
the restriction on $q$ drops out entirely if $2d\le p-1$ and $r>dq$.

The sharper theorem uses $2\le d\le p-2$ and $d(M-\varphi(M))<M-1$.

| Residue of $q$ | Additional condition on $q$ | Sufficient bound on $r$ |
|---|---|---|
| $1$ or $-1$ modulo $p$ | None | $r>dq$ |
| All others | $2q>dp$ | $r>2q+1$ |

In both rows it is enough to have $r>k$ for the index constructed in
the proof. Section 3 also gives tests outside the second row. Sections
10–11 transfer the same witnesses to arbitrarily large $u\equiv\pm d\bmod pqr$
under the explicit lower bound (5) on $s$, with $ut\equiv\pm1\bmod M$.
The signs are independent. This leaves general inverse residues open.

Run the following with SymPy installed and assertions enabled.

```sh
python3 code/variable.py --literal
python3 code/variable_transfer.py
```

The [first transcript](code/variable.txt) records 110,105 checks of the
short sums on coprime inputs and 22 checks of five-prime coefficients.
The [second](code/variable_transfer.txt) records 32 checks of transferred
coefficients. These examples supplement the proof. Lean verification is open.

## Reproducing the checks for Sections 1–7

Run `python3 code/check.py` from this directory with assertions enabled. It checks 5,314 reduced sums and 13,212 cases involving nearby primes. It also evaluates 12 coefficients using a full reciprocal period for both signs across the three rows. The first 12 lines of [the output](code/results.txt) give $p,q,r,s,a,b,t$, the exponent and the coefficient. These finite checks supplement the proof.

Run `pdflatex quinary-inverses.tex` twice to rebuild the PDF.
