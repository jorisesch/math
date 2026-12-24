# T5 on the two sign classes. A failed average and two direct tests

**Status.** Exact counterexample to a proposed sufficient bound, followed by
paper arguments by a model of OpenAI, pending independent review. No Lean
claim. We use the notation and progression formula of
[PR 79](https://github.com/jorisesch/math/pull/79)
([source at the revision used here](https://github.com/jorisesch/math/blob/744d179593d5cef62b2e02c274e226dda320f0f9/notes/moments/towerslice.tex)).
The aligned-pairs proposition in that paper stands. The universal
mean-square inequality suggested by the four numerical bases fails.
**T5 and Elder's conjecture remain open.**

## 1. Conventions

Let $5\le p<q<r<s<t$ be primes, $m=pqr$, $g=\varphi(m)$, $E=m-g$,
$M=ms$, $M<t$, and $s\equiv\varepsilon=\pm1\pmod m$.
In this note also $t\equiv\pm1\pmod m$. Choose the sign of
$u\equiv\pm t\pmod M$ so that $u\equiv1\pmod m$, **then** set
$d=u^{-1}\bmod s$, $1\le d<s$. Reflection preserves the maximum absolute
column. Changing the sign replaces the raw inverse by $s-d$, so the order
of these conventions matters. We exclude $d=1$, already covered by PmOne.

Write $a_j=[X^j]\Phi_m$, $h_y=[X^y]H$ with $H=(1-X^m)/\Phi_m$,
and $c_m$ for the Ramanujan sum. Pad $h$ to length $m$ and read it
periodically. A strict column means $g(s-1)<|C(J)|$, sufficient for
non-flatness by the column criterion.

## 2. The mean can be too small even for two flat arrays

Take

$$
(p,q,r,s,t)=(5,7,71,8344631,1261244161171).
$$

Here $m=2485$, $g=1680$, $s\equiv t\equiv1\pmod m$ and $d=4935=2m-35$.
Both arrays $a,h$ have height one. The windows are full since
$m\le d$ and $gd+m=8293285<s$. Modulo $5,7,71$, the residues of $d$
are $0,0,36$, so $d$ is **not idempotent**.

Use the pairs in PR 79. For each nonzero $a_jh_y$ put
$c_0=jd+y\bmod m$, $\mu_j=j+y\bmod m$ and $w_j=a_jh_y$.
In the positive sign case set $L_j=W+R_j$ and put

$$
N_j(c_0)=L_j(c_0,\mu_j)+w_jg/2.
$$

The exact totals over these pairs are

$$
\#\mathcal P=47770,\qquad
\sum_{\mathcal P} N_j^2=23848839200
<33706512000=\#\mathcal P\cdot g^2/4 .
$$

The ratio is $29811049/42133140$, about $0.7075$.
Yet **9756** pairs satisfy $840<|N_j|$. For instance
$(c_0,j,\mu_j,w_j)=(2190,1644,1734,1)$ gives $L_j=2165$, $N_j=3005$.
Take $c=8113230$ and $J=16939369529$ with residues $c,\mu_j$ modulo
$s,m$ respectively. The windows formula gives

$$
C(J)=-s\cdot2165-d\,c_m(1734)=-18066121180,\qquad
\varphi(M)=14018978400.
$$

Thus the example satisfies the desired conclusion with room to spare.
The counterexample is to the average alone.

### Reproduction

Run `python3 check_t5_mean.py` in this directory.
The [checker](check_t5_mean.py) uses only integers and the Python standard
library. It verifies primality, the hypotheses and the polynomial product.
It also recomputes the displayed column directly from the progression formula.

Here is why its walk evaluates the same midpoints. Each event $(c_0,j)$
adds $w_j c_m(\mu-\mu_j)$ to a vector indexed by $\mu$. Process $c_0$ in
increasing order and, at fixed $c_0$, process $j$ in decreasing order.
The sum of the steps at $c_0$ is $W(c_0+1,\mu)-W(c_0,\mu)$ by PR 79.
Since $W$ has zero mean in its first argument, its starting vector is

$$
W(0,\mu)=-\frac1m\sum_{\mathcal P}(m-1-c_0)w_j c_m(\mu-\mu_j).
$$

Immediately before step $j$ the vector is $W(c_0,\cdot)+R_j(c_0,\cdot)$.
For fast exact updates the checker uses
$c_m(z)=\sum_{b\mid(m,z)} b\,\mu_{\rm Mob}(m/b)$.

## 3. The weighted balance holds identically

For $\varepsilon=1$ use $L_j=W(c_0,\cdot)+R_j(c_0,\cdot)$ as above.
For $\varepsilon=-1$ use $L_j=-W(c_0+1,\cdot)+R_j(c_0,\cdot)$.
In either case we have

$$
L_{j-1}-L_j=w_j c_m(\cdot-\mu_j).
$$

Every $L_j$ belongs to the span of translates of $c_m$ by the definitions
of $\Gamma,W,R_j$. Character orthogonality gives
$\langle c_m(\cdot-x),c_m(\cdot-y)\rangle=m c_m(x-y)$, using the
unnormalized inner product over $\mathbb Z/m$. Hence

$$
\|L_{j-1}\|_2^2-\|L_j\|_2^2
=2m w_j\big(L_j(\mu_j)+w_jg/2\big)=2m w_jN_j .
$$

Summing first over $j$ and then over $c_0$ gives $\sum w_j N_j=0$.
Indeed the two end vectors are $W(c_0+1),W(c_0)$ for the positive sign
and $-W(c_0),-W(c_0+1)$ for the negative sign. This proves the observed
balance for every residue. It does not give the conjectured lower bound
on the second moment.

## 4. The idempotent case needs no lower bound on r

**Claim.** If $gd<s$ and $d\bmod\ell\in\{0,1\}$ for every $\ell\mid m$
prime, there is a strict column under the conventions of §1.

By the idempotent theorem in PR 79, $W=0$. For $0\le y<\min(d,m)$
take $J=y$. Window zero gives

$$
C(y)=sg h_y-d c_m(y).
$$

If $1<d<g$, use $y=1$. We have $h_1=c_m(1)=-1$ and
$g(s-1)<sg-d=|C(1)|$. This uses the exact threshold.

For $g\le d$, first note $E<g$ since
$\tfrac12<(4/5)(6/7)(10/11)\le g/m$. Thus every nonzero $h_y$ has
$y<d$. We prove there is some $y$ with $h_y c_m(y)<0$.

For every proper divisor $b$ of $m$, $X^b-1$ divides $H$, so the sum of
$h_y$ on each residue class modulo $b$ is zero. For a subset $S$ of
$\{p,q,r\}$, sum over $0\le y<m$ divisible by exactly the primes in $S$
among these three. By inclusion-exclusion the sum is $(-1)^{3-|S|}$,
since the only nonzero term after expansion is the sum over multiples
of $m$, namely $h_0=1$. This is precisely the sign of $c_m(y)$ there.

If every product were nonnegative, integrality would force exactly one
nonzero entry in each of the eight sets. Now $h_1=-1$ and $h_p=1$,
by the identity
$H=\Phi_{pq}(X)H_{pq}(X^r)$ with $H_{pq}=(1-X^{pq})/\Phi_{pq}$ and $p<r$.
The unit set and the set divisible only by $p$ are therefore exhausted.
Every $y\equiv1\pmod{qr}$ is in their union. This class contains $1$ and
excludes $p$, so its sum is $-1$, a contradiction. The desired $y$
gives $sg<|C(y)|$.

## 5. A local test at arbitrary angles

Let $c_j=jd\bmod s$. For $0\le j\le g$ and $0\le y\le E$ with
$2\le |a_jh_y|$, suppose the interval

$$
(c_j+y-m,\ c_j+y]
$$

contains no integer congruent to $ed\bmod s$ for any $e\ne j$ with
$a_e\ne0$. Then there is a strict column, without any small-angle
hypothesis.

To see this, choose $J_+,J_-$ by the Chinese remainder theorem, both
congruent to $\mu=j+y$ modulo $m$, with residues $c_j+y,c_j+y-m$
modulo $s$. Use the floor formula of PR 79 with $k_e=\lfloor(c-ed)/s\rfloor$.
We can use the indicated integer lifts of $c$ because replacing $c$ by
$c+s$ increments every $k_e$, leaves all $\Gamma$ arguments unchanged
modulo $m$ and adds $\sum_e a_e P(\mu-e)/m=0$.

Between the two lifts $c\bmod m$ is unchanged. Only $k_j$ among active
terms increases by one, to $K=(c_j-jd)/s$. For $\varepsilon=1$ the
argument of $\Gamma_{\mu-j}$ moves from $y+1$ to $y$ modulo $m$. For
$\varepsilon=-1$ it moves from $y$ to $y+1$. In either sign the difference
of the $\Gamma$ terms cancels the change in $P/m$ and leaves

$$
C(J_+)-C(J_-)=s a_j h_y c_m(\mu-j-y)=sg a_jh_y .
$$

At least one absolute value is at least $sg$, as required.

In particular the test applies if all the active $c_e$ have circular
separation at least $m$. It also applies whenever $m\le d$ and $gd<s$
and either array has height at least two. Indeed a large $a_j$ is
interior because $a_0=a_g=1$, and one can take $y=0$. For a large
$h_y$ take $j=1$ since $a_1=1$. In either case the two neighboring
gaps around the chosen interior index are at least $d$.
No extra $gd+m\le s$ condition is needed.

The small-angle problem left by §§4–5 includes non-idempotent residues
with both arrays flat, and the short windows $d<m$. The failed mean
does not exclude a proof by the maximum of the individual midpoints.
