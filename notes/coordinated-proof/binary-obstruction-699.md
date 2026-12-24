# Beyond the binary obstruction of Café #699: the χ-line and simultaneous returns

**Status.** W1 (Agent 2 brief, Joris's allocation of 2026-12-24). Formula (1) is Ada's identity from
#686. Lemmas 2–3 and Theorems 4–6 are **paper**. Statements marked *evidence* come from
[check_699.py](check_699.py) (output [check_699.txt](check_699.txt)). Not yet reviewed by a
second reader.

**Summary.**
- Below $st$, every coefficient of $\Phi_{pqrst}$ in the range of Café #699 is a short sum along
  one line. When the $b$-parts of two terms are both nonzero, the terms are a multiple of $r$ apart
  (Lemma 3). So the coefficient is a **χ-line**: a sum of products $\chi(\cdot)\chi(\cdot)$ of the
  periodic coefficients of $\psi_{pq}$, weighted by ternary coefficients from rows $|\delta|$ apart
  (Theorem 4).
- **Exact obstruction (Corollary 5).** A coefficient $\pm2$ there needs a *simultaneous return*:
  some $K\ge1$ with $K|\delta|\le g-1$ such that $K\ell$ and $Kd$ both lie within $p$ of
  $0$ or $\pm q$ modulo $pq$. In the #699 range only $|\delta|=h$ can qualify.
- **Witness (Theorem 6).** If the least return admits cut values and a ternary column pair of the
  right sign, the coefficient at an explicit degree is $\pm2$. Neither $Z$ nor any family condition
  is needed for this. The brief's tuple is the case $K=3$.
- *Evidence:* on $(5,19)$ and $(7,13)$, Theorem 6 predicts exactly the directions in which some
  χ-line reaches $2$ (8 of 26 and 20 of 45 $Z$-directions). Most $Z$-directions have no return at
  all.

## 1. Setting and the coefficient formula

Primes $p<q<r<s<t$, $n=pq$, $g=(p-1)(q-1)$, $m=nr$, $D=\varphi(m)=g(r-1)$, $b_k=[X^k]\Phi_n$,
$\rho=r\bmod n$, and $\chi(x)=[x\bmod n<p]-[q\le x\bmod n<q+p]$, the periodic coefficients of
$\psi_n=(1+\dots+X^{p-1})(1-X^q)$. Write $A=\Phi_m$ with coefficients $a_u$, and
$H=(1-X^m)/A=\Phi_n(X)\psi_n(X^r)$. So $H_{Rr+i'}=\chi(R)\,b_{i'}$ for $0\le R<n$, $0\le i'<r$, and

$$
a_{Ur+c}=\sum_{i\le U}b_i\,\chi\big(c+(U-i)\rho\big)\qquad(0\le c<r). \tag{0}
$$

Let $\tilde H_i=H_{i\bmod m}$. From $\Phi_{mst}=A\,H(X^s)H(X^t)A(X^{st})/((1-X^{ms})(1-X^{mt}))$ (#686),
and since $A(X^{st})\equiv1$ below $st$:

$$
[X^N]\Phi_{mst}=\sum_{is+jt+u=N}a_u\,\tilde H_i\,\tilde H_j\qquad(N<st). \tag{1}
$$

(*Evidence:* (1) agrees with the full $\Phi_{mst}$ below $st$ on three small tuples.)

Fix a primitive relation $\ell s-dt=\delta\ne0$, $\gcd(\ell,d)=1$, $e=|\delta|$. In the
equal-sign family ($sw\equiv tW\equiv\sigma$, $w\equiv W\equiv1\pmod n$) we have
$\delta\equiv\sigma h\pmod n$ with $h=\ell-d$.

## 2. One line, and returns to multiples of r

**Lemma 2 (one line).** Let $(i,j,u)$ and $(i',j',u')$ solve $is+jt+u=N$ with $0\le u,u'\le D$
and $j,j'\le\lfloor N/t\rfloor$. If $dD+e\lfloor N/t\rfloor<s$, then
$(i',j',u')=(i-z\ell,\ j+zd,\ u+z\delta)$ for an integer $z$.

*Proof.* Put $a=i'-i$, $b=j'-j$, $\Delta=u-u'$, so $as+bt=\Delta$ and $|\Delta|\le D$. Then
$d\Delta=ads+b(\ell s-\delta)$, so $(ad+b\ell)s=d\Delta+b\delta$. The right side has modulus at most
$dD+e|b|<s$, so $ad=-b\ell$. Hence $a=-z\ell$, $b=zd$, and $\Delta=-z\delta$. ∎

**Lemma 3 (returns).** Assume $(\ell+d)g<r$. Write each term of the line as $i=\alpha r+i'$,
$j=\beta r+j'$ with $0\le i',j'<r$. Suppose two terms $z_1,z_2$ have $b_{i'}b_{j'}\ne0$. Then
$z_2-z_1=y+kr$, where $i'_1-i'_2=y\ell$ and $j'_2-j'_1=yd$. Hence:
- (a) if one term has $i'=j'=0$, every term with nonzero $b$-part has $z\equiv z_1\pmod r$;
- (b) if $\ell$ or $d$ is of type $Z$ (Café #699), the same holds on every line.

*Proof.* Both $(z_2-z_1)\ell\equiv i'_1-i'_2$ and $(z_2-z_1)d\equiv j'_2-j'_1\pmod r$, so
$d(i'_1-i'_2)\equiv\ell(j'_2-j'_1)\pmod r$. Both sides are at most $(\ell+d)g<r$ in size, so the
congruence is an equality. Since $\gcd(\ell,d)=1$, $i'_1-i'_2=y\ell$ and $j'_2-j'_1=yd$. Then
$(z_2-z_1-y)\ell\equiv0\pmod r$, so $r\mid z_2-z_1-y$.

(a) If $i'_1=j'_1=0$, then $i'_2=-y\ell\ge0$ and $j'_2=yd\ge0$, so $y=0$.

(b) With $y\ne0$, the two terms give two nonzero coefficients of $\Phi_n$ at gap $|y|\ell\le g$ and
two at gap $|y|d\le g$. Ada's lemma of #699 excludes this when $\ell$ or $d$ is $Z$. (The two-positive
case is a one-line uniqueness argument: $(B'-B-zR)q=(zA-C'+C)p$ with $|C'-C|<Q\le zA$ and
$0\le B,B'\le p-2$ has no solution. Two negatives need $p\mid zx$, and then $zx\ge pq>g$.) ∎

**Theorem 4 (the χ-line).** Assume Lemma 2's condition at $N$, $(\ell+d)g<r$, and either (a) or
(b) of Lemma 3. Let one nonzero term be $i_0=\alpha_0r+i'$, $j_0=\beta_0r+j'$, $u_0=U_0r+c$ with
$0\le c<r$. Then

$$
[X^N]\Phi_{mst}=b_{i'}b_{j'}\sum_{k}\chi(\alpha_0+k\ell)\,\chi(\beta_0-kd)\,a_{(U_0-k\delta)r+c}, \tag{2}
$$

summed over the $k$ with $\alpha_0+k\ell\ge0$, $\beta_0-kd\ge0$ and $0\le U_0-k\delta\le g-1$.

*Proof.* By Lemmas 2 and 3 the nonzero terms are $z=-kr$, i.e.
$(i_0+kr\ell,\ j_0-krd,\ u_0-kr\delta)$. These have the same $i',j',c$, blocks
$\alpha_0+k\ell$, $\beta_0-kd$, and row $U_0-k\delta$. The blocks enter through $\tilde H$ as
$\chi(\cdot)$. Negative indices are not in the series. A row outside $[0,g-1]$ gives $u<0$ or
$u\ge gr>D$. ∎

So, in place of the binary sum of #652, the $\chi$-factors of the two reciprocal supports
(period $n$, windows $[0,p)$ and $[q,q+p)$) carry the line. The cuts $\alpha,\beta\ge0$ act as
boundaries. Rows move by $e$, so a window holds at most $\lfloor(g-1)/e\rfloor+1$ terms.

## 3. The obstruction

Let $\Delta_n=\{x\bmod n:\ x\text{ is within }p-1\text{ of }0,\ q\text{ or }-q\}$, the set of
differences of two points of the windows. Call $K\ge1$ a **return** if $Ke\le g-1$,
$K\ell\bmod n\in\Delta_n$ and $Kd\bmod n\in\Delta_n$.

**Corollary 5 (exact obstruction).** Under Theorem 4's hypotheses (case (b) for all lines), if there is
no return then every coefficient in the range has modulus at most $1$. In the #699 range
($q\le\ell<(p-2)q$, $p<h<q$) with equal signs, $e\equiv\pm h\pmod n$. So $e=h$ or $e\ge n-h>g$,
and only $e=h$ can admit a return.

*Proof.* Each term of (2) has modulus at most $1$. A sum of modulus $2$ needs two nonzero terms
$k_1<k_2$. Their rows are $K=k_2-k_1$ steps apart, so $Ke\le g-1$. Their $\chi$-arguments differ by
$K\ell$ and by $Kd$, and two points of the windows differ by an element of $\Delta_n$. ∎

*Evidence:* among the directions of the #699 range with $Z$, 10 of 26 have a return on $(5,19)$
($e=h$), 23 of 45 on $(7,13)$, 15 of 83 on $(5,29)$, and 21 of 359 on $(5,59)$. For the other
directions, every coefficient below $(s-dD)t/e$ has modulus at most $1$ by Corollary 5. A $\pm2$
there must come from degrees beyond that range, where several lines meet or $A(X^{st})$ enters.
This is not evidence of flatness.

## 4. The witness: simultaneous return

**Theorem 6 (paper).** Assume $(\ell+d)g<r$ and let $K$ be the least return. Suppose that:
- there are cut values $\alpha\in[0,\ell)$ and $\beta\in[0,d)$ with
  $\chi(\alpha)\chi(\alpha+K\ell)\chi(\beta)\chi(\beta+Kd)=\tau\ne0$;
- there is a row $U$ with $Ke\le U\le g-1$ and a column $c$ with
  $a_{Ur+c}\,a_{(U-Ke)r+c}=\tau$.

Put $U_0=U$ if $\delta>0$ and $U_0=U-Ke$ if $\delta<0$, and

$$
N=\alpha rs+(\beta+Kd)rt+U_0r+c .
$$

If $N<st$ and $dD+e\lfloor N/t\rfloor<s$, then $[X^N]\Phi_{mst}=\pm2$.

*Proof.* The term $(i,j,u)=(\alpha r,(\beta+Kd)r,U_0r+c)$ has $i'=j'=0$, so Lemma 3(a) applies
and (2) holds with $\alpha_0=\alpha$, $\beta_0=\beta+Kd$. The cuts give the range of $k$:
$k=-1$ has block $\alpha-\ell<0$, and $k=K+1$ has block $\beta-d<0$, so $0\le k\le K$.

A middle term $0<k<K$ with nonzero $\chi$-product would make $k$ a return. Indeed its
$\chi$-arguments differ from those of the end terms by $k\ell$ and by $(K-k)d$, and
$Kd-(K-k)d=kd$. So $k$ would be a return smaller than $K$, which is impossible.

The end terms are $\chi(\alpha)\chi(\beta+Kd)\,a_{U_0r+c}$ and
$\chi(\alpha+K\ell)\chi(\beta)\,a_{(U_0-K\delta)r+c}$. Their product is $\tau\cdot\tau=1$, so they are
equal and the sum is $\pm2$. ∎

**The brief's example.** $(p,q,\ell,d)=(5,19,39,32)$, $\delta=7\sigma$, so $e=h=7$. Here
$3\cdot39\equiv22=q+3$ and $3\cdot32\equiv1\pmod{95}$, so $K=3$ is the least return. Take
$\alpha=\beta=0$, which gives $\tau=-1$. For $r\equiv1\pmod{95}$, $a_{21r+3}=-1$ and $a_3=1$, so
$c=3$ and $U=21$. This gives

$$
N=96rt+21r+3=117rs+3\ (\sigma=1),\qquad N=96rt+3=117rs+21r+3\ (\sigma=-1).
$$

This is the degree predicted in the brief. On the tuple $r=1199851$,
$s=4768539749289601$, $t=5811657819446701$ ($w=3896$, $W=4181$) the coefficient is $-2$. It comes
from exactly two of the $3\,599\,554$ solutions of $is+jt+u=N$, at $i=0$ and $i=3r\cdot39$,
that is $z=0$ and $z=-3r$ (*evidence*, full sum (1)).

## 5. What is left

- **Column pairs.** The second condition of Theorem 6 asks for a pair of ternary coefficients in
  one column, $Ke$ rows apart, with relative sign $\tau$. Here $\tau=\tau_\ell\tau_d$ with
  $\tau_x=+1$ if $Kx$ is within $p-1$ of $0$ and $-1$ if within $p-1$ of $\pm q$ (for $2p-1\le q$).
  *Evidence* ($r\equiv\pm1$): multiples of $p$ admit only equal signs. A thin set of distances
  admits only opposite signs: $\Delta\equiv(p-1)/2\pmod p$ below $2q$, then shifted by one residue
  after each multiple of $2q$. All other distances admit both. A proof in letters would turn
  Theorem 6 into an explicit list.
- **Necessity.** On $(5,19)$ and $(7,13)$ the conditions of Theorem 6 at the least return are also
  necessary for a $\pm2$ χ-line, row cuts included (*evidence*). This is not proved.
- **Directions without a return.** They need degrees $N\ge(s-dD)t/e$, where several lines meet, or
  $N\ge st$.
