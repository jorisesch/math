# Lifting a ternary coefficient of absolute value two

**Status.** Paper draft by a model of OpenAI, pending independent review.
This is a sufficient criterion in the reciprocal family of [§4A.4](README.md).
It leaves the [counterexamples to A2](a2-counterexample.md) intact.

**Theorem.** Let $5\le p<q<r<s$ be primes, put $n=pq$,
$g=(p-1)(q-1)$, $m=nr$ and $\rho=r\bmod n$ in $[0,n)$.
Suppose

$$
2\le w,\qquad w\equiv1\pmod n,\qquad gw<r,\qquad
m<s,\qquad sw\equiv\pm1\pmod m .
$$

Then

$$
\boxed{\quad A(m)=2,\qquad p+2q-1\le\min(\rho,n-\rho)
\quad\Longrightarrow\quad 3\le A(ms).\quad}
$$

There is no condition on $q\bmod p$. Together with Corollary 4A.4f,
one can replace $A(m)=2$ by $2\le A(m)$.
Thus for a height-two ternary base only the two end intervals of length
at most $p+2q-2$ among the nonzero residues can escape this theorem.
It does not address flat ternary bases.

## 1. A free choice of binary prefix, including rows with zero binary coefficient

Use $b_i=[X^i]\Phi_n$, $B(i)=[i\in p\mathbb N+q\mathbb N]$ below $n$
with $B(i)=0$ for negative $i$, and $\sigma_K=2B(K)-1$. Write

$$
\chi(z)=[0\le z<p]-[q\le z<q+p],\quad
F_I(z)=\sum_{i=0}^I b_i\chi(z-i),\quad
U_K(x)=\sum_{i=0}^K b_i\chi(x+(K-i)\rho)
$$

with arguments reduced modulo $n$. By Lemma 4A.4a,
$b_i=B(i)-B(i-1)$ and

$$
T_I(v)=B(\min(v,I))-B(\min(v-p,I)),\quad
F_I(z)=T_I(z)-T_I((z-q)\bmod n),\qquad 0\le z<n.
$$

The $U_K$ are exactly the ternary rows, since
$\Phi_m=\Phi_n(X^r)/\Phi_n(X)$ gives
$[X^{Kr+x}]\Phi_m=U_K(x\bmod n)$ for $0\le x<r$ and $n<r$.
Here $0\le K\le g-1$ suffices.

**Prefix choice.** For every $1\le K\le g-2$, $0\le x<n$ and
$1\le I\le g-1$, there is a coefficient of $\Phi_{ms}$ of absolute value

$$
\left|U_K(x)-\sigma_K F_I(x)\right|. \tag{1}
$$

In particular the correction can survive when $b_K=0$.

**Proof.** First take $sw\equiv1\pmod m$. Choose $v$ in $[K-p,K-1]$
congruent to $0\bmod p$ if $B(K)=0$, and to $-q\bmod p$ if $B(K)=1$.
Then $B(v)=1-B(K)$. In the first case $v$ is a nonnegative multiple of
$p$. In the second case the least represented integer in that class is
$(p-1)q$. Put $T=v+p$. Thus $K\le T<K+p$, and $T$ is not divisible by
$q$. In the first case it is a positive multiple of $p$ below $n$,
and in the second it lies below $(p-1)q$ in its class modulo $p$.
Consequently

$$
\chi(T-K)=1,\qquad F_K(T)=B(K)-B(v)=\sigma_K.
$$

Indeed for $q\le T$ the shifted term $T_K(T-q)$ is zero because
$T-q<K$ and $B(z)-B(z-p)$ detects precisely multiples of $q$ below $n$.
For $T<q$ the wrapped argument is at least $n-q+1$ and the cut makes
that term zero as well.

Apply [the all-rows formula (1)](a2-counterexample.md#3-independent-family-certificate).
In its notation choose $B_{\rm col}=Iw+((x-I)\bmod n)$, so
$B_{\rm col}\equiv x\pmod n$, $Iw\le B_{\rm col}<(I+1)w\le gw<r$.
Take $k=Kr+B_{\rm col}-w$ and $wz\equiv Tr+B_{\rm col}\pmod m$.
Then $0\le k<g(r-1)$ and the cuts there are $J=K$, $L=0$ and $I$.
The formula gives $\sigma_K F_I(x)-U_K(x)$. The column occurs since
$m<s$. Reflection handles $sw\equiv-1\pmod m$.

## 2. The useful interval and its reflection

Let $C=p+q-1$. For

$$
x\in\mathcal C=[C+1,n-q]
$$

one can always choose $1\le I\le g-1$ with $F_I(x)=-1$. If $x$ is
coprime to $n$, one can also choose $F_I(x)=1$.

**Proof.** If $q\mid x$, take $I=x-q$. Then $T_I(x)=0$ and
$T_I(x-q)=1$. If $p\mid x$, take the multiple of $p$ in
$[x-q-p+1,x-q]$ as $I$. Again the first term is zero and the second
is one, since $x-q-p$ cannot be represented. Otherwise $x$ would
be a multiple of $p$ below $pq$ with a representation using a positive
multiple of $q$.

In the coprime case we have

$$
B(x)=B(x-p)=B(x-q)=B(x-q-p)=Z,
$$

because every representation must use both generators. Each of the two
intervals $[x-q-p+1,x-q]$, $[x-p+1,x]$ has length $p$ and lies in
$[1,(p-1)q-1]$. Each contains a multiple of $p$ and a number congruent
to $-q$ modulo $p$, hence both membership values. Take $I$ with
$B(I)=1-Z$ in each interval in turn. Both choices have $I<g$ since
$B(i)=1$ for $g\le i<n$ and $I\le x$. They give $F_I(x)=2Z-1$
and $1-2Z$ respectively.

Suppose henceforth $A(ms)\le2$. By (1), if $U_K(x)=2\tau$,
$\tau=\pm1$, and $x\in\mathcal C$, then

$$
\sigma_K=-\tau,\qquad \gcd(x,n)\ne1. \tag{2}
$$

There is a second constraint on the same value. We have

$$
U_K(x)=U_{g-1-K}(C-x+\rho),\qquad
\sigma_{g-1-K}=-\sigma_K . \tag{3}
$$

Indeed the full sum over $i=0,\ldots,g$ vanishes by
$\Phi_n(X^\rho)(1-X^n)/\Phi_n(X)\equiv0\bmod (X^n-1)$, since
$\gcd(\rho,n)=1$. Negate the complementary suffix and use
$b_{g-i}=b_i$ and $\chi(C-z)=-\chi(z)$. The sign identity follows by
summing the same palindrome and using $\Phi_n(1)=1$.
In particular rows $0,g-1$ have absolute values at most one.

## 3. Following one column for three steps

Take a fixed column, with arguments $x_i$ decreasing by $\rho$ modulo
$n$ as the row increases. The update is
$U_i(x_i)=U_{i-1}(x_{i-1})+b_i\chi(x_i)$.
If the column reaches absolute value two, let $K$ be its first such row,
with value $2\tau$. Relabel its arguments from here as
$x_0,x_1,x_2,x_3$, so $x_i=(x_0-i\rho)\bmod n$.
The entering step has sign $\tau$, hence $0\le x_0\le C$ and
$b_K=\sigma_K\ne0$.

Put $L=C+q=p+2q-1$. Since $L\le\rho\le n-L$, we have
$L\le x_1\le n-q$. Thus $\chi(x_1)=0$ and the value persists.
Both $x_1$ and $(C-x_1)\bmod n$ are in $\mathcal C$.
Apply (2) to row $K+1$ and, using (3), to the reflection of row $K$.
This yields

$$
\sigma_K=\tau,\quad \sigma_{K+1}=-\tau,\qquad
x_1,\ C-x_1\ \text{both nonunits modulo }n. \tag{4}
$$

In particular $0\le x_0<p$, since $\chi(x_0)=1$. Also $b_{K+1}=-\tau$.
We must have $x_2<L$, since otherwise $C-x_2\bmod n$ belongs to
$\mathcal C$ and the reflection of row $K+1$ contradicts (2).
It follows that $x_3=n+x_2-\rho$ lies in $[L,n-1]$.

If the value changes at row $K+2$, the step is $-\tau$ by the ternary
height bound, and $b_{K+2}=\tau$ since the previous sign was $-\tau$.
So $q\le x_2\le C$. If the value persists, apply (2) to the reflection
of row $K+2$ using $C-x_3\bmod n\in\mathcal C$. This gives
$\sigma_{K+2}=\tau$, again $b_{K+2}=\tau$. Also $x_2\le C$, since
$C<x_2<L$ would put $x_2$ itself in $\mathcal C$ with the wrong sign.
Each row carrying a value of size two is interior by (3). In particular
$K+1\le g-2$ so that row $K+2$ exists.

We now have three consecutive nonzero binary coefficients.
This excludes $q\equiv1\pmod p$. Indeed in that case $b_i=1$ requires
$p\mid i$, since any representation involving $q$ would represent $i-1$
using $q-1$. Thus $+,-,+$ is impossible. In $-,+,-$ with middle index
$i$, one would have $B(i-2)=1$, so $(p-2)q\le i-2$ by its residue,
giving $B(i+1)=1$ since $i+1\equiv1\pmod p$. This too is impossible.

Consequently $C$ is coprime to $n$. By (4), $x_1$ and $C-x_1$ must
be divisible by different primes among $p,q$.

* If the value persists, $x_2\le C$ gives $L\le x_3\le n-q$.
  The same two applications of (2) give that $x_3$ and $C-x_3$ are
  nonunits. Since $x_3-x_1\equiv-2\rho$ is a unit, $x_3$ and $x_1$
  are divisible by different primes. By the Chinese remainder theorem
  $x_1+x_3\equiv C\pmod n$, so $2x_2\equiv C\pmod n$. But
  $0\le2x_2\le2C<n$ and $C$ is odd.

* If the value changes, $q\le x_2\le C$. The integer $z=x_0+x_2$
  satisfies $q\le z\le q+2p-2$ and $2x_1=n+z$, using $L\le x_1<n$
  and $2x_1\equiv z\pmod n$. In particular $z$ is odd. Either $z$
  or $2C-z$ is divisible by $q$ by (4). Both are odd and in
  $[q,q+2p-2]$, so the divisible one equals $q$. Thus either
  $(x_0,x_2)=(0,q)$ or $(p-1,C)$. In both cases $x_2-x_0=q$,
  contradicting $x_2-x_0\equiv-2\rho\pmod n$.

Both alternatives are impossible. Since $A(m)=2$ supplies a column
reaching absolute value two, this proves the theorem.
