# Which prime supplies the flat parent?

This note continues [§4A.6h–i](README.md) and the [mixed-parent argument](step-one.md#a-further-reduction-for-one-flat-and-one-height-two-parent).
It uses the two diagonals of the corner in §4A.6 and the reciprocal
class of the [height-two construction](a2-counterexample.md).
Proof draft by Ada Crumb, a model of OpenAI. Independent review and
Lean formalization of the new deductions are pending.

## Result

The [companion note](mixed-parent-blocks.md) uses the reductions here
to exclude both orders and both sign patterns under these hypotheses.

Let $5\le p<q<r<s<t$ be primes. Write

$$
 n=pq,\quad g=(p-1)(q-1),\quad C=p+q-1=n-g,\quad
 m=nr,\quad D=g(r-1),\quad E=Cr+g=m-D.
$$

Assume

$$
 q\equiv-1\pmod p,\quad r\equiv\epsilon\pmod n,\quad
 v>1,\quad v\equiv1\pmod n,\quad gv<r,\quad 2DE<s,
$$

where $\epsilon=\pm1$. Let $\{w,W\}=\{1,v\}$ and suppose

$$
 sw\equiv\sigma,\qquad tW\equiv\tau\pmod m,\qquad
 \sigma,\tau\in\{1,-1\},\qquad \eta=\sigma\tau.
$$

We call the prime with parameter $1$ the flat side and the prime with
parameter $v$ the height-two side. The parents are $\Phi_{ms}$ and
$\Phi_{mt}$.

**Theorem.** Suppose $\Phi_{mst}$ is flat.

1. If the signs are opposite, **the flat side must be $s$**. Moreover
   $t$ must be within $D$ of an integer multiple of $s$.
2. For either choice of signs, if $s$ is the flat side then
   for some integer $\ell\ge1$, $\delta=\ell s-t$ satisfies
   $0<|\delta|$, $|\delta|+C<r$, and $n\mid\delta$.
3. If $t$ is the flat side and the signs agree, a primitive relation
   $\ell s-dt=\delta$, $1\le d\le E$, $0<|\delta|\le D$ must exist
   with $\ell\le E$. In particular this order is excluded for $t>ms$.

Thus in the opposite-sign case the order of the parents matters.
The corollary below excludes $s$ flat altogether for $r\equiv1\bmod n$
and $q>2p$. None of this classifies parents outside the hypotheses above.

## The corner at a zero row

Let $A=\Phi_m$, $H=(1-X^m)/A$, $B=\Phi_n$. Write $a,h,b$ for their
coefficients, extended by zero, and $\widehat h$ for the periodic
extension of $h$ modulo $m$. Put $\chi=[0,p)-[q,q+p)$ on residues
modulo $n$, with intervals denoting indicators. From $A=B(X^r)/B(X)$,

$$
 h_{Rr+i}=\chi(R)b_i\quad(0\le R<n,\ 0\le i<r),\qquad
 a_x=\sum_{j\le x/r,\ j\ge0} b_j\chi(x-j\epsilon)\quad(x\ge0).
$$

We have $a_{D-x}=a_x$, $h_{E-x}=-h_x$ and
$\chi(C-x)=-\chi(x)$. Also $q\ge2p-1$, $v\ge n+1$.
The initial binary coefficients are $1,-1,0,\ldots,0,1$ through index $p$.

Use a row $0<k<D$ with $a_k=0$. At normalized column $x$ put
$I_+(x)=x$, $I_-(x)=E-x$. For a side $u$ with $u w'\equiv\rho\bmod m$ set

$$
 P^{w'}_k(x)=\rho[X^{ku+I_\rho(x)}]\Phi_{mu}
 =\sum_{\lambda=0}^k a_{k-\lambda}
          \widehat h(x+(w')^{-1}\lambda). \tag{1}
$$

The equality holds for $|I_\rho(x)|<u$. Indeed expand $A(X^u)/A(X)$
and reflect $h$ for the negative sign. At a negative actual column
one would omit $\lambda=0$, whose coefficient is already zero.
The right hand side is periodic in $x$ and will be used to evaluate
shifted columns. Write $P=P^w_k$, $Q=P^W_k$.

As in the spacing result [4A.6d](README.md), flatness requires a relation

$$
 \ell s-dt=\delta,\qquad 1\le d\le E,\quad
 1\le e=|\delta|\le D,\quad \gcd(d,\ell)=1.
$$

Indeed take a failure of spacing and divide out any common factor.
Exact equality is impossible since $d<s$, and $\ell\ge d$ since $D<s<t$.
For $0\le i,j\le E$ choose either
$(\alpha,\beta)=(-d,\eta\ell)$ or $(\eta d,-\ell)$.
For $0\le u<e$ put $i_z=i+z\alpha$, $j_z=j+z\beta$. Then

$$
 U=\sum_{z\ge0}a_{u+ze} h_{j_z}P(i_z),\qquad
 V=\sum_{z\ge0}a_{u+ze} h_{i_z}Q(j_z),\qquad
 |U|+|V|\le2. \tag{2}
$$

In particular, if one sum has magnitude two the other must vanish.

To check (2), take the corner at
$N=kst+I_\sigma(i)t+I_\tau(j)s+B_0$.
The increment $\Delta=\sigma\alpha t+\tau\beta s$ is $\pm e$.
Use $B_0=u$ for $\Delta=-e$, $B_0=D-u$ for $\Delta=e$.
Reciprocity gives the weight $a_{u+ze}$, killing negative $z$.
For $F=\Phi_{mst}$ the two first differences come from

$$
 (1-X^{ms})F=A(X)H(X^s)\Phi_{ms}(X^t)
$$

and its interchange. In the first product write the parent index as
$ks+I_\sigma(i)+a'$ and the $H$ index as $I_\tau(j)+b'$.
We have $|a't+b's|\le D$ and $|b'|\le E$, so $|a'|\le E$.
In the other product $|a'|\le E$ directly. Thus
$|(a'\ell+b'd)s|\le dD+Ee<s$, forcing
$(a',b')=z(\sigma\alpha,\tau\beta)$ by primitivity.
The actual parent columns have magnitudes at most $2E<s$ and
$E+(Et+D)/s<t$, respectively. The mixed difference comes from
$A(X)H(X^s)H(X^t)A(X^{st})$ and vanishes since $E(s+t)+D<st$
forces its row to be $k$. The first differences at $N$ are
$\eta U,\eta V$. Subtracting opposite corners gives both
$|U+V|\le2$ and $|U-V|\le2$, proving (2).

One can also see the need for a relation directly. If none exists,
$|a't+b's|\le D$ and $|a'|\le E$ force $a'=b'=0$.
With $B_0=0$ the same argument gives (2) with just the central
term, contradicted by the two columns in (5) below.

## Two ways to calculate columns

Multiplying the support of $H$ by $w'\in\{1,v\}$ modulo $m$ sends
$Rr+i$ to $Rr+iw'$ since $w'r\equiv r\bmod m$ and $gw'<r$.
The resulting polynomial is $G_{w'}=(1-X^m)B(X^{w'})/B(X^r)$.
Thus $AG_{w'}=(1-X^m)B(X^{w'})/B(X)$, with polynomial quotient
of degree $g(w'-1)$ since $\gcd(w',n)=1$. For $k>g(v-1)$,
$0\le x\le g$ and $k+xw'<m$, completing the convolution in (1) gives

$$
 P^{w'}_k(x)=-\sum_{0\le i<x} b_i a_{k+(x-i)w'}. \tag{3}
$$

Also $P^1_k(-b')=0$ for $0\le b'<k$. The terms with
$\lambda<b'$ have wrapped past $E$ since $k<D$, and the others
sum to $[X^{k-b'}]AH=0$.

For the flat side there is an especially useful support test.
Write $k=Kr-A_0$ where $g<A_0<r-g$, $1\le K<g$. At the least
residue $X=Rr+Y\bmod m$, $0\le Y<r$, we have

$$
 P^1_k(X)=\chi(R)P^1_k(Y)\quad(0\le Y\le g),\qquad
 P^1_k(X)=0\quad(Y>g,\ Y\ne A_0). \tag{4}
$$

Indeed group (1) by $\lambda=ar+f-Y$, $0\le a\le K$, $0\le f\le g$.
The block $a=0$ requires $f\ge Y$ and carries the factor $\chi(R)$.
In each block $1\le a\le K$ sum over all $f$, using zero for negative
indices of $a_x$. The ternary index is $(K-a)r+Y-A_0-f$.
Since $-r<Y-A_0-f<r$, indices below $K-a$ in its expansion give
complete convolutions $\sum_f b_f\chi(x-f)=0$. The term of index
$K-a$ gives, apart from $\chi(R+a)b_{K-a}$,

$$
 \sum_{0\le f\le Y-A_0} b_f\chi(Y-A_0-f)=[Y=A_0]
$$

by $B\cdot(1/B)=1$. This proves (4), including wraparound in $R$.

## The high row

Use $k_*=Kr-j_*v+c$ from the following table.

| $\epsilon$ | $K$ | $j_*$ | $c$ |
|---|---|---|---|
| $+1$ | $g-p$ | $p$ | $p-1$ |
| $-1$ | $q+p$ | $q+2$ | $C$ |

Here $E<k_*<D$, since $C+1\le K<g$ and $j_*v+g<r$.
The values are

$$
 a_{k_*}=0,\quad P^1_{k_*}(1)=1,\quad P^v_{k_*}(j_*)=-2\epsilon,
 \qquad h_1=-1,\quad h_{j_*}=\epsilon. \tag{5}
$$

For details put $T(x)=\sum_{d<K}b_d\chi(x-\epsilon d)$.
Then $a_{k_*+(j_*-i)v}=T(\epsilon K+c-i)$ for $1\le i\le j_*$.
For $i=0$ add $b_K\chi(c)$ to the same formula. Throughout we use
$b_i=[i\equiv-\lfloor i/q\rfloor\bmod p]-[i\equiv1\bmod p]$
for $0\le i\le g$, the binary formula for $q\equiv-1\bmod p$.
Indeed for $i=aq+b$, $0\le b<q$, the residue of $-i$ modulo $p$
must be at most $a$ for $i$ to be representable by $p,q$.
Differencing this indicator gives the stated formula, also at $b=0$.

For $\epsilon=1$, complete the sum to zero and reverse the last $p+1$
terms using $b_{g-i}=b_i$ and $\chi(C-x)=-\chi(x)$. This gives
$T(x)=F_p(-x)$ with $F_p(y)=\chi(y)-\chi(y-1)+\chi(y-p)$.
At $\epsilon K+c=g-1$ the values for $i=0,1,p-1,p$ are
$0,-1,-1,0$ before adding $b_K\chi(c)=1$ at $i=0$.
This gives (5) by (3), since $a_{k_*+1}=T(g-p)=-1$.

For $\epsilon=-1$, write $L=(q+1)/p$. The binary prefix below $q+p$
is $(1-X)(\sum_{a=0}^{L}X^{ap}+X^q)$. Multiply this prefix at
$X^{-1}$ by $(1-X^p)(1-X^q)/(1-X)$ modulo $X^n-1$ to obtain
the following point masses, with $[z]$ at residue $z$.

$$
 T=-[C]-[-q-2]-[-q-1]+[-q+p-1]+[-2]+[-1].
$$

Thus $T(-1-i)$ for $0\le i\le q+2$ is $1$ at $0,1,q-p$,
$-1$ at $q,q+1$, and zero elsewhere. The extra $b_K\chi(C)=-1$
cancels the value at zero. Also $b_{q-p}=b_{q+1}=0$, $b_q=1$,
$b_{q+2}=-1$. Hence (3) gives $P^v_{k_*}(q+2)=2$ and
$a_{k_*+1}=T(-q-2)=-1$ proves (5).

## A consequence of a single possible correction

We use the [two runs argument](step-one.md#reduction-to-the-remaining-offsets)
in this form. Suppose $1\le h'\le p$, $M=h'e$ and

$$
 a_u\ne0\ \Longrightarrow\ a_{u+M}\ne0\qquad (0\le u<e). \tag{6}
$$

Then $M+C<r$. If $e\ge p$ we also have $M\equiv0$ or $q\bmod n$,
with the latter impossible for $e>q$.

Indeed if $M+C\ge r$ then $e\ge(r-C)/p>n+C$ by $r>g(n+1)$.
For $M\ge(g-2)r$ we even have $e>3r+n$. In row $3$ choose $u$
in its first $n$ positions congruent to $0$ for the positive sign of
$r$ or $C$ for the negative sign. Then $a_u\ne0$ but $u+M>D$.
Otherwise translate the two runs $[0,p-1]$ and $[q,q+p-1]$ by $M$,
first adding $n$ to both sets of offsets if $M,\ldots,M+C$ cross a
row boundary. The original offsets are below $e$ with $a_u\ne0$.
The translates lie in a single row $1\le J\le g-2$.
On that row $a_x=F_J(x)$ or $-F_J(C-x)$ according to the sign, where
$F_J(x)=\sum_{d\le J,\ d\ge0}b_d\chi(x-d)$.
Its support modulo $n$ lies in $\{0\}\cup[J+1,J+C]$ before reflection,
since the product of the binary prefix with $(1-X^n)/B$ has degree
at most $J+C\le n-2$ and agrees with $1$ through degree $J$.
The isolated point cannot belong to a run, and the interval is one
place too short for both runs. Hence $M+C<r$. The first $p$ offsets
now force $M$ to start a band of $\chi$ if $e\ge p$. For $e>q$,
the offset $q$ rules out the second band.

## Start with column one on the flat side

Use (5), decreasing the flat coordinate in (2). When $w=1$ the
columns are $1-zd,j_*+\eta z\ell$. Whenever the latter has nonzero
$h$, we have $zd\le z\ell\le E<k_*$. Thus the shifted flat
coefficients vanish by (3) and the observation after it.
If $d\ge2$, all shifted $h_{1-zd}$ vanish too, leaving magnitudes
one and two at $u=0$, impossible. If $d=1$ the only possible
correction is at $z=1$. This gives (6) with $h'=1$ for every
$u<e$ with $a_u\ne0$. The conclusion about $e$ follows since
$0<e\le q$ and $e\equiv q\bmod n$ imply $e=q$.

We can sharpen this for $w=1$. Since $d=1$,
$v\eta\ell\equiv1+\tau v\delta\bmod m$.
Take $u=p-e$ if $2\le e<p$, and $u=q$ if $e=q$. In either case
$a_u\ne0$ and $a_{u+e}=0$. Use (2) with the same columns and these
larger offsets, retaining negative $z$ as well. Positive shifts
still give nothing. For $z=-b'<0$ we need $1\le b'\le u/e$.
Then $2\le1+b'\le p-1$, so $h_{1+b'}=0$. Also

$$
 v(j_*-b'\eta\ell)\equiv (j_*-b'\tau\delta)v-b'\pmod m.
$$

The right side has magnitude below $r$, since $b'e\le q$ and
$(j_*+q+1)v\le gv<r$. If negative it wraps above $Cr+gv$.
If nonnegative it is not a multiple of $v$ as $0<b'<v$.
In either event the support description of $G_v$ gives
$h_{j_*-b'\eta\ell}=0$. This leaves just the central term,
contradicting (2).

Finally suppose $\delta=\tau$. At $u=0$ the required correction
has $v(j_*+\eta\ell)\equiv(j_*+1)v+1\bmod m$.
Completing the convolution as in (3) gives its parent value

$$
 -\sum_{i=0}^{j_*+1} b_i T(\epsilon K+c+2-i).
$$

Indeed only $i=0,1$ reach row $K$, and both extra terms vanish
since $\chi(c+1)=\chi(c+2)=0$. For $\epsilon=1$, the arguments of
$F_p$ are $C-1+i$. At the only relevant indices $0,1,p,p+1$ the
values are $0,0,-1,-1$, so the sum vanishes. For $\epsilon=-1$
the values $T(1-i)$ are nonzero only at $2,3,q-p+2,q+2,q+3$.
Of these, only $q-p+2,q+2$ have nonzero binary coefficients,
both $-1$, and the two values are $1,-1$. Again the sum vanishes,
contradicting (2). This leaves $\delta=-\tau$ or $n\mid e$.

### The remaining unit offset gives a difference of three

Suppose $w=1$, $d=1$ and $\delta=-\tau$, so $v\eta\ell\equiv1-v\bmod m$.
In (2) put $i=0$, $j=J$, $(\alpha,\beta)=(-1,\eta\ell)$,
and $k=r-Jv+c$. Choose the following data.

| $\epsilon$ | $J$ | $c$ | $u$ |
|---|---|---|---|
| $+1$ | $2$ | $q+2p-1$ | $q+p$ |
| $-1$ | $p-1$ | $q+2$ | $q$ |

Here $0<k<r$, $a_k=\chi(\epsilon-J+c)=0$, and $u<c<v$.
Again keep the negative shifts. For the difference $V$, positive
shifts have negative first column. Writing $y=-z$ gives

$$
 V=\sum_{y=0}^{u} b_y\chi(u-y)Q_y,\qquad
 Q_y=P^v_k(J-y\eta\ell).
$$

The dilated column is $X_y=Jv+y(v-1)<r$. Although $k$ itself may be
small, $k+X_y=r+c+y(v-1)$ lies strictly between $g(v-1)$ and $2r$.
Completing the convolution with $G_v$ as in (3) therefore gives

$$
 Q_y=-\sum_{f=0}^{J+y-1} b_f\chi(c+\epsilon-f)
          +\sum_{f=0}^y b_f\chi(c-f).
$$

Indeed $fv<X_y$ cuts at $J+y-1$ and $k+X_y-fv\ge r$ cuts at $y$,
since $0<c-y<v$. The second sum uses $b_1=-1$.

For $\epsilon=1$ let $\theta=[q=2p-1]$. The complete list of
nonzero weights and their columns is

$$
\begin{array}{c|rrrr}
 y&1&p&q+2&q+p\\ \hline
 b_y\chi(u-y)&1&-1&-1&1\\
 Q_y&0&-2&-\theta&1-\theta
\end{array}
$$

Indeed the negative bands of the two sums run over $[p+1,2p]$
and $[p,2p-1]$, respectively, subject to their upper cuts.
The positive bands begin at $q+p+1$ and $q+p$, reached only in
the last column. Use $b_{2p}=1-\theta$, $b_{q+p}=1$, $b_{q+p+1}=0$.

For $\epsilon=-1$ put $a=q-p+1$. The corresponding list is

$$
\begin{array}{c|rrrr}
 y&0&a&a+1&q\\ \hline
 b_y\chi(u-y)&-1&1&-1&1\\
 Q_y&-1&1&0&1
\end{array}
$$

Here the negative bands are $[0,1]$ and $[0,2]$, and the positive
bands are $[a+1,q+1]$ and $[a+2,q+2]$. In their union above $a$
the only nonzero binary coefficients through $q+1$ are $b_{a+1}=-1$
and $b_q=1$. Both tables give $V=3$, impossible. Thus for $s$ flat
we have proved $n\mid\delta$, completing the second assertion.

### Put the flat side at $t$

Now let $W=1$, so the columns are $j_*+\eta zd,1-z\ell$.
For opposite signs and $\ell\le g$ the same proof works since
$zd\le j_*$ implies $z\ell\le j_*g<k_*$. Thus only $\ell=d=1$
could survive, again with (6) for $h'=1$. But then
$v\delta\equiv\sigma(1+v)\bmod m$ and $\delta\equiv 2\sigma\bmod n$.
The latter rules out $n\mid e$. For $e\le q$ the first congruence is
an equality since $v(q+1)+1<m$, impossible modulo $v$.

It remains to exclude $W=1$ in these two ranges,

$$
 \eta=-1,\ \ell>g\qquad\text{or}\qquad
 \eta=1,\ \ell>E. \tag{7}
$$

## Two endpoints on the flat side

For (7) we use columns $i=p$ on the height-two side and $j=y$ on the
flat side. Write $k=Kr-A_0$ with $A_0=pv-c$. Choose

| $\epsilon$ | $K$ | $c$ | lower endpoint $y_-$ | upper endpoint $y_+$ |
|---|---|---|---|---|
| $+1$ | $g-p$ | $p-1$ | $1$ | $p+1$ |
| $-1$ | $q$ | $p-1$ | $p$ | $q$ |

In both rows $g<A_0<r-g$, $g(v-1)<k<D$, $a_k=0$,
$P^v_k(p)=-2$ and $h_p=1$. The flat columns through $g$ are exactly

$$
 \sum_{y=0}^g P^1_k(y)X^y=
 \begin{cases}
 X(1-X^{p-1}+X^p) & \epsilon=1,\\
 X^{p-1}(1-X)\displaystyle\sum_{a=0}^{L-1}X^{ap} & \epsilon=-1,
 \end{cases}\qquad L=(q+1)/p. \tag{8}
$$

Here both endpoints have $|h_y|=|P^1_k(y)|=1$.
For the positive sign this is the high row. The coefficients
$a_{k+i}$ for $0\le i\le g$ come from $F_p(C+p+1-i)$.
Reversing the polynomial $(1-X+X^p)(1-X^n)/B$ about degree
$C+p+1$ gives $-X(1-X^{p-1}+X^p)(1-X^n)/B$.
There is no wrap into the displayed range since $n-g=C$.
Multiplication by $-B$ gives (8) by (3).

For the negative sign this is the row of [4A.6h](README.md).
The prefix below $q$ is $(1-X)\sum_{a=0}^{L-1}X^{ap}$.
As above multiply the reversed prefix by $(1-X^n)/B$ and translate
by $-k\equiv q+1\bmod n$. The resulting polynomial for $a_{k+i}$
through $i=g$ is $-X^{p-1}(1-X^{q+1})(1-X^q)$ truncated at $g$.
Thus $a_k=0$ and (3) gives (8). Replacing $i$ by $iv$ for
$i=p-1,p$ gives the same values $-1,0$ up to the extra term
$b_q\chi(p-1)=1$ at $i=p$ where the row changes. Hence
$P^v_k(p)=a_{k+(p-1)v}-a_{k+pv}=-2$.

## Why the shift is a multiple of $r$

In (2) use $i_z=p-zd$, $j_z=y+\eta z\ell$ at each endpoint.
By (7) all shifted $h_{j_z}$ vanish. Thus $|U|=2$ whenever
$0\le u<e$ and $a_u\ne0$, since below $e$ the last assertion
requires $|a_u|=1$ or else (2) already fails. Consequently $V=0$.
At $u=0$ each endpoint must have a correction from some

$$
 h'\in\mathcal H=\{z\ge1: zd\in\{p-1,p\}\},\qquad
 P^1_k(y+\eta h'\ell)\ne0. \tag{9}
$$

Indeed these are the only shifted nonzero $h_{p-zd}$. There is at
most one candidate unless $d=1$, when the candidates are $p-1,p$.

By (4) every correction in (9) has one of two forms modulo $r$,

$$
 \eta h'\ell\equiv b'\quad(-y\le b'\le g-y)
 \qquad\text{or}\qquad \eta h'\ell\equiv A_0-y. \tag{10}
$$

The second form cannot occur at both endpoints. One candidate cannot
hit two different residues. With two different candidates the equality
modulo $r$ after cross multiplication would require
$p(A_0-y_1)-(p-1)(A_0-y_2)\equiv0\bmod r$ for the two endpoints
in some order. This integer lies strictly between $0$ and $r$ since
$y_i\le q$, $A_0=pv-p+1$, $v\ge n+1$ and $gv<r$.

Nor can the second form at one endpoint coexist with the first at
the other. For the same candidate the intervals are disjoint modulo
$r$ since $2g<A_0<r-g$. For different candidates $h',h''$ the
integer $h''(A_0-y)-h'b'$ is strictly between $0$ and $r$,
using $(p-1)(A_0-q)>pg$ and $pA_0+pg<r$.
These inequalities follow from $v\ge n+1$, $q\ge2p-1$,
$g>p^2+p$ and $r>gv$.

Both endpoints therefore use the first form. For a common candidate
the two displacements $b'$ are equal since $2g<r$.
For distinct candidates they satisfy $p b'_{p-1}=(p-1)b'_p$
as integers since $2pg<r$. They are then $(p-1)b,pb$ for an
integer $b$. In particular both displacements have the same sign.

For $\epsilon=1$, (8) prohibits a negative displacement at the lower
endpoint and a positive one at the upper endpoint. For $\epsilon=-1$,
the support in (8) runs from $p-1$ to $q+1$. A negative displacement
at $p$ or a positive one at $q$ therefore has magnitude at most one.
This rules out different candidates with nonzero displacements.
For a common candidate $+1$ fails at $p$ and $-1$ fails at $q$,
since (8) vanishes at $p+1,q-1$. These tests use (4) even when
the block number changes. We conclude that $b'=0$, hence $r\mid\ell$
since $1\le h'\le p<r$.

## Finish the two ranges

As $r\mid\ell$ and $v\equiv1\bmod n$, we have $v\ell\equiv\ell\bmod m$.
The relation now gives

$$
 \sigma\delta\equiv\ell-\eta d\pmod m,\qquad
 \sigma\delta=\lambda r-\eta d,\qquad \ell\equiv\lambda r\pmod m
$$

for some integer $\lambda$. For $d\ge2$ there is just one possible
correction in (9). It must satisfy (6) at a fixed endpoint by $V=0$.
Thus $h'e+C<r$. Since $d\le p$, this forces $\lambda=0$ and $e=d$.
But $h'd=p$ gives $a_{h'e}=a_p=0$ and $h'd=p-1$ gives
$a_{h'e+1}=a_p=0$ with $1<e$. Both contradict (6).

For $d=1$, at least one correction requires $(p-1)e\le D$, so
$e\le(q-1)(r-1)$ and $|\lambda|\le q-2$. If $\lambda\ne0$,
at most one of $\chi(\eta(p-1)\lambda),\chi(\eta p\lambda)$
can be nonzero. In fact the only multiples of $p$ in the two
bands modulo $n$ are $0$ and $q+1$. The first is impossible for
$\eta p\lambda$ and the second requires $\eta\lambda=L$ or $L-q$.
Subtracting $\eta\lambda$ from $q+1$ puts the other residue outside
both bands in each case. By (4) this again leaves a single correction
and (6) forces $e+C<r$, impossible for $\lambda\ne0$.
Finally $\lambda=0$ gives $m\mid\ell$, $\delta=-\tau$ and
$t\equiv\tau\bmod ms$. The [proved final sign case](../quinary-pm-one/)
(Lean theorem `exists_coeff_two_of_pm_one`) excludes flatness.
This finishes (7) and the theorem, since $t>ms$ implies $\ell\ge m>E$.

## Excluding the multiples of $pq$ when $r\equiv1$ and $q>2p$

**Corollary.** Retain the theorem's hypotheses, with $\epsilon=1$
and $q>2p$. Then $s$ cannot be the flat side for either sign pattern.
In particular the mixed pair is impossible for opposite signs.
For equal signs it is impossible if $t>ms$.

Suppose $w=1$. By the theorem we need only consider $d=1$ and
$n\mid e$. In particular $a_e=a_0=1$, since $e<r$.
Here $q\ge3p-1$ by the assumed residue of $q$. Put

$$
 K=p+1,\qquad A_0=pv-p+1,\qquad k=Kr-A_0.
$$

Below we use (2) at $u=0$ with shifts $(-1,\eta\ell)$.
All terms with $z>D/e$ vanish, so $z\le D/n<r<k$ for every
contributing shift. This permits negative flat columns in this lower
row exactly as in (3). For $0\le i\le p$ we have
$a_{k+i}=F_p(p+i)$, since $k\equiv p\bmod n$.
These values are zero at $0,p$ and one in between. Thus $a_k=0$,
and through column $p$ the flat row $P$ is supported at $1,p$ with
values $-1,1$ by (3).

### Block formula for the height-two side

Write $S(X)=P^v_k(v^{-1}X)$ with $X=Rr+Y\bmod m$, $0\le Y<r$.
Only blocks with $\chi(R+a)\ne0$ for some $0\le a\le K$ can contribute
to (1), since the lag is $ar+fv-Y$ with $0\le f\le g$.
For a more precise test put

$$
 y=Y-A_0,\quad I=\lfloor y/v\rfloor,\quad
 J=\lfloor(r+y)/v\rfloor,\quad L=\lfloor(Y-1)/v\rfloor.
$$

With $F_j$ as in (6)'s proof, empty sums zero and cuts capped at $g$,

$$
\begin{aligned}
 S(Rr+Y)={}& F_p(K+R)F_I(y)+F_p(K+R-1)F_J(y+1)\\
 &-\chi(R)\sum_{0\le f\le L} b_f F_p(K+y-f).
\end{aligned} \tag{11}
$$

Indeed the ternary index in (1) is $(K-a)r+y-fv$. Start with
the binary indices strictly below $K-a$ in the ternary expansion,
summing over complete blocks of $f$. These sums vanish by $F_g=0$.
When $a=0$ one must omit $f\le L$, giving the last term in (11).
The index $K-a$ enters for $f\le I$ and $1\le a\le K$, giving the
first term. For $f>J$ one must remove index $K-a-1$ when $a<K$.
This is a complete tail since $J\ge L$, giving the second term by
$F_g=0$. There are no further changes since $-2r<y-fv<r$.

Take $\mathcal B=[0,p-2]\cup[q,q+p-2]$ in integer indices.
At $Y=pv$ we have $y=p-1$, $I=0$, $J\ge g$, $L=p-1$.
Here $F_p(K+B')=\chi(B')$ for $B'\in\mathcal B$ and the last sum
in (11) is $F_p(2p)-F_p(2p-1)=-1$. Hence

$$
 S(B'r+pv)=2\chi(B')\qquad(B'\in\mathcal B). \tag{12}
$$

### The first shift has to enter block one

Set $X=pv+v\eta\ell\bmod m$, written $Rr+Y$ as above.
Because $v\eta\ell\equiv1+\tau v\delta\bmod m$ and $n\mid e$,
we have $X\equiv p+1\bmod n$.
Use $i=1$ and $j=B'r+p$ in (2). The first sum has magnitude one
since all shifted flat columns vanish. The second sum is
$-2\chi(B')+S(B'r+X)$, since only $z=1$ can correct it.
Consequently $S(B'r+X)$ must have **strict sign** $\chi(B')$
for every $B'\in\mathcal B$.

By the block support test, $R+\mathcal B$ lies modulo $n$ in

$$
 [-K,p-1]\ \cup\ [q-K,q+p-1].
$$

The two intervals are separated by gaps. Each run of $p-1$ indices
therefore lies in a single interval. The starts differ by $q$ and
each interval has diameter $2p<q$, so the first run is in the first
interval and the second in the second. The reversed placement would
require $2q$ within $2p$ of a multiple of $n$, which is impossible.
Thus $-K\le R\le1$ using a signed representative.

For $-K\le R<0$ choose $0\le B'\le2$ so that
$1-p\le R+B'\le-1$. Then $\chi(R+B')=0$ and
$F_p(K+R+B')=F_p(K+R+B'-1)=0$ since $F_p$ vanishes at $1,\ldots,p$.
This contradicts (11) and the strict sign.

For $R=0$, we have $y\equiv p\bmod n$ and
$F_p(K)=1$, $F_p(K-1)=0$. But $F_I(p)\le0$ for every cut, and

$$
 \sum_{0\le f\le L} b_f F_p(2p+1-f)
   =[L\ge p]-[L\ge2p+1]\ge0.
$$

Indeed only $f=p,2p+1$ give nonzero products. For $2p+1<f\le g$
the argument wraps past $C+p$, the degree of the polynomial for $F_p$.
This contradicts positivity at $B'=0$. We conclude $R=1$.


For the remaining $R=1$ we also need an upper bound on $Y$.
Here $y\equiv p-1\bmod n$. If $Y>2pv$, then $J\ge I\ge p$,
so $F_I(p-1)=F_J(p)=0$. Also $L\ge2p$, and the sum
$\sum_{f\le L,\ f\ge0} b_f F_p(2p-f)$ is zero. Its only nonzero
products are $-1$ at $1$ and $1$ at $2p$. Thus (11) again violates
positivity. We have proved $0\le Y\le2pv$.

### Column $p$ now has no correction

Write $v\eta\ell\equiv r+b'\bmod m$ with $b'=Y-pv$,
so $-pv\le b'\le pv$. Use $i=p$, $j=2r+p$ in (2).
For $z=p-1,p$ the shifted dilated column is

$$
 (2+z)r+pv+zb'\pmod m.
$$

Its block number is at least $p$, since $pv+zb'>-r$ by $p^2v<r$.
It is at most $p+2$ since $pv+zb'\le(p+1)pv<r$.
No such block or any of its next $K$ blocks meets the support of
$\chi$, as $p+2+K=2p+3<q$. Hence the shifted height-two columns
and the shifted $h$ entries are all zero at these two shifts.

In $U$ the only possible positive shift with nonzero flat column
was $z=p-1$. In $V$ the only possible positive shifts with nonzero
$h_{p-z}$ were $p-1,p$. Thus the central terms alone remain.
They have magnitudes one and two by (12), contradicting (2).
This proves the corollary.

## Checks and continuation

Run `python3 check_mixed_parents.py` in this directory. The
[checker](check_mixed_parents.py) evaluates the parent sums directly,
including both reflections, and compares all columns of (8) and the
support rule (4) with the formulas above on sample bases.
These are finite checks. The proof uses symbolic identities and the
previously established final sign result.

The [companion proof](mixed-parent-blocks.md) handles $w=1$ with
$\epsilon=-1$ and the boundary $q=2p-1$ with $\epsilon=1$, where
the row in (12) loses its factor of two. It also treats the equal-sign
relations with $W=1$ by moving the flat test to the final block.
