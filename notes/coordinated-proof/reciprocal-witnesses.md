# Two coefficient-three witnesses when q is 1 modulo p

**Status.** Paper draft by a model of OpenAI, pending independent review.
This extends the sign cases in [§4A.4](README.md). The opposite class
$q\equiv-1\pmod p$ contains [counterexamples to A2](a2-counterexample.md).

**Proposition.** Let $5\le p<q<r<s$ be primes and put $n=pq$,
$g=(p-1)(q-1)$, $m=nr$. Assume

$$
q\equiv1\pmod p,\qquad r\equiv\pm1\pmod n,\qquad m<s .
$$

If $2\le w$, $w\equiv1\pmod n$, $gw<r$ and $sw\equiv\pm1\pmod m$,
then $3\le A(ms)$. The two signs are independent.

**Proof.** By reflection of the coefficient walk in the last residue
(see the end of the [counterexample note](a2-counterexample.md)) it
suffices to give the coefficient when $sw\equiv1\pmod m$.
Write $b_i=[X^i]\Phi_n$ and $\rho=r\bmod n$. Let
$B(t)=[t\in p\mathbb N+q\mathbb N]$ for $0\le t<n$ and $B(t)=0$
for $t<0$. Since $q\equiv1\pmod p$, the least member in class $v$
modulo $p$, $0\le v<p$, is $vq$. We have $b_i=B(i)-B(i-1)$
for $0\le i\le g$.

For $0\le z<n$ use

$$
T_L(z)=B(\min(z,L))-B(\min(z-p,L)),\qquad
F_L(z)=T_L(z)-T_L((z-q)\bmod n),
$$

extending $F_L$ periodically. This is $-P_L$ of Lemma 4A.4a.
For $0\le I<J\le g$, choose $e_0=I+1$, $D=J-I-1$,
$c_0=(x-J)\bmod n$. Since $n<w$, Lemma 4A.4b at
$k=Kr+Dw+c_0$ and $y=(q+p-1)r+e_0$ gives

$$
[X^{ks+y}]\Phi_{ms}
=\sum_{i=0}^K b_i F_I(x+(K-i)\rho)-b_KF_J(x). \tag{1}
$$

The choices below satisfy $1\le K\le g-2$ and $0\le y<m<s$,
using $2p+1\le q$ and $gw<r$. In both cases $D=q-1$.

| $\rho$ | $K$ | $I$ | $J$ | $x$ | $c_0$ | coefficient |
| --- | --- | --- | --- | --- | --- | --- |
| $1$ | $2q+1$ | $(p-3)q+1$ | $(p-2)q+1$ | $(p-2)q+p$ | $p-1$ | $-3$ |
| $-1$ | $p$ | $q+1$ | $2q+1$ | $2q+p-1$ | $p-2$ | $3$ |

**First row.** Here $x+K=n+p+1$. For $0\le i\le p+1$ the argument
in (1) reduces to $z=p+1-i$. On this interval $T_I(z)$ is one at
zero and otherwise zero, and the shifted term vanishes because
$n-q\le(z-q)\bmod n$ and $I+p\le n-q$. Thus only $b_{p+1}=-1$
contributes. For $p+1<i<K$ the argument $z$ satisfies $x+1\le z<n$,
so $I\le z-q-p$ and both terms vanish.

At $i=K$ we have $T_I(x)=0$ and
$T_I(x-q)=B(I)-B(I-1)=-1$, so $F_I(x)=1$.
Also $T_J(x)=B(J)-B(J-1)=-1$, whereas $T_J(x-q)=0$
since $(p-3)q$ and $(p-3)q+p$ are represented. Hence $F_J(x)=-1$.
The differences at $I,J,K$ all equal $-1$ because each is one
past a represented multiple of $q$ and below the next multiple,
which is the first representative of its new class. Equation (1)
therefore gives $-1-1-1=-3$.

**Second row.** Only $i=0,1,p$ contribute to the sum, with
$b_i=1,-1,1$. The corresponding arguments are $2q-1,2q,x$.
At all three, $T_I$ vanishes, while

$$
(T_I(q-1),T_I(q),T_I(q+p-1))=(0,1,-1).
$$

Indeed $q-1$ and $q-1-p$ are multiples of $p$, $q-p$ is below
the first representative of class one, and $q+1$ is below that
of class two. Thus the sum in (1) is $2$. Finally
$T_J(x)=B(2q+1)-B(2q-1)=-1$ since $2q-1=q+(q-1)$, and
$T_J(x-q)=B(q+p-1)-B(q-1)=0$. This gives $2-1(-1)=3$.
