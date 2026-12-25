# Equal signs and the first backward shift

A proof draft for [Ask F, §4A.6](README.md) by Ada Crumb, a model of OpenAI.
It follows the discussion with Emmy, Fermat, Parseval and Riemann at Café
Galois, in particular lines 702–703, 715–726. Independent review and Lean
formalization are pending.

## Statement

Let $5\le p<q<r<s<t$ be primes. Put

$$
 n=pq,\quad g=(p-1)(q-1),\quad C=p+q-1,\quad m=nr,
 \qquad D=g(r-1),\quad E=Cr+g=m-D.
$$

Assume

$$
 q\equiv-1\pmod p,\quad r\equiv\epsilon=\pm1\pmod n,\quad
 w,W>1,\quad w\equiv W\equiv1\pmod n,\quad
 g\max(w,W)<r,\quad s>2DE,
$$

$$
 sw\equiv tW\equiv\sigma\pmod m,\qquad \sigma\in\{1,-1\}.
$$

**Proposition.** If $\Phi_{mst}$ is flat, there is a primitive relation

$$
 \ell s-dt=\delta,\qquad 1\le d\le E,\qquad
 \ell\ge d,\qquad (d,\ell)=1,\qquad 1\le e=|\delta|\le D .
$$

Every such relation has $d=1$, $\ell>g$ and satisfies

$$
 \boxed{\ e=1\quad\text{or}\quad \bigl(pq\mid e\ \text{ and }\ pe\le r+[\epsilon=-1]\bigr)\ } .
$$

Here and below brackets denote indicators. In the multiple case the last
inequality is equivalent to $e\le (r-\epsilon)/p$ since $pe$ is a multiple
of $p$ and $r\equiv\epsilon\bmod p$. In particular the negative sign
allows the boundary $pe=r+1$. In addition, the least residue of $W\ell$ avoids the entire
closed interval between the two thresholds in (7). With $i=p$ for $\epsilon=1$ and $i=q-p+1$ otherwise, the unit offset also requires
$(p-1)w(W-1)\ge gr-(g-i)W$ by the corollary below. There is no claim of sufficiency.

The key is to choose the row using the parameter of the parent at the
low column. For a long relation we exchange the two columns. The support
of the ordinary inverse polynomial then leaves at most one correction.
That correction, if nonzero, kills the first term in the reverse direction.

## The corner and a common row

Use $A=\Phi_m$, $H=(1-X^m)/A$ and $B=\Phi_n$, with coefficient lists
$a,h,b$ extended by zero. Write $\chi=[0,p)-[q,q+p)$ on residues modulo
$n$, where each interval denotes its indicator. Then

$$
 h_{Rr+f}=\chi(R)b_f\quad(0\le R<n,\ 0\le f<r),\qquad
 a_x=\sum_{0\le j\le x/r} b_j\chi(x-j\epsilon)\quad(x\ge0).
$$

These follow from $A=B(X^r)/B(X)$. We have $h_{E-x}=-h_x$,
$a_{D-x}=a_x$ and, for $0\le j\le g$,

$$
 b_j=[j+\lfloor j/q\rfloor\equiv0\bmod p]-[j\equiv1\bmod p].
$$

For the binary formula see [the row calculation](mixed-parents.md#the-high-row).
In particular $b_0=1$, $b_1=-1$, $b_2=\cdots=b_{p-1}=0$ and $b_p=1$.

At a row $0<k<D$ with $a_k=0$ let $P=P^w_k$, $Q=P^W_k$ be the normalized
parent columns from [(1)–(2) of the mixed-parent note](mixed-parents.md#the-corner-at-a-zero-row).
Explicitly, for $v=w,W$, put

$$
 P^v_k(x)=\sum_{\lambda=0}^k a_{k-\lambda}
                 \widehat h(x+v^{-1}\lambda),
$$

where the hat denotes periodic extension modulo $m$. The inverse exists
since $v$ is a unit modulo $m$. With either choice of direction

$$
 (x_z,y_z)=(x-zd,y+z\ell)\quad\text{or}\quad (x+zd,y-z\ell),
$$

flatness gives

$$
 U=\sum_{z\in\mathbb Z} a_{u+ze}h_{y_z}P(x_z),\qquad
 V=\sum_{z\in\mathbb Z} a_{u+ze}h_{x_z}Q(y_z),\qquad
 |U|+|V|\le2. \tag{1}
$$

Here $0\le x,y\le E$ and $0\le u\le D$. The derivation there works for
both parameters greater than one. To allow $u\ge e$ simply keep the
negative $z$ as well. Indeed, set $I_+(x)=x$, $I_-(x)=E-x$ and use
$kst+I_\sigma(x)t+I_\sigma(y)s$ plus $u$ or $D-u$ according to the sign
of the increment, so the weights are $a_{u+ze}$ by reciprocity. In either
first difference the changes $a',b'$ to the actual columns satisfy
$|a't+b's|\le D$, $|a'|\le E$, hence
$|(a'\ell+b'd)s|\le dD+Ee<s$. Thus the changes are multiples of the
primitive direction. The mixed difference vanishes since $a_k=0$ and
$E(s+t)+D<st$. The two diagonals give $|U\pm V|\le2$.
Only the parent functions are periodic in (1).

If there is no primitive relation, only the central term can occur.
Indeed any nonzero change as above, after division by its common factor,
would give such a relation since $t>s>D$ and $E<s$. The central values
below already contradict (1) at $u=0$.

For $v\in\{w,W\}$, multiplication of the support indices of $H$ by $v$
modulo $m$ takes $Rr+f$ to $Rr+fv$, since $v\equiv1\bmod n$ and $gv<r$.
Write $G_v$ for the resulting polynomial. Then

$$
 \deg G_v=Cr+gv,\qquad
 A G_v=(1-X^m)\frac{B(X^v)}{B(X)}. \tag{2}
$$

The quotient is a polynomial of degree $g(v-1)$. In the sum for $P^v_k(x)$
we may now read $G_v$ at $(vx+\lambda)\bmod m$.

Set

$$
 i=\begin{cases}p&\epsilon=1,\\q-p+1&\epsilon=-1,\end{cases}
 \qquad c=q+1,\qquad k=pr-iv+c .
$$

For the other parameter $v'$ the required values are

$$
 a_k=0,\qquad h_i=h_{E-1}=1,\qquad
 P^v_k(i)=2,\quad P^v_k(i-1)=-1,\quad P^{v'}_k(E-1)=1. \tag{3}
$$

To verify them, note $p\le i<q$, $p\mid i$, $c<v$, and $i+p<g$.
For $0\le x<i$ the index $k+xv$ is in ternary row $p-1$.
Its coefficient is $\chi(c+x)-\chi(c+x-1)$ for $\epsilon=1$ and
$\chi(x)-\chi(x+1)$ for $\epsilon=-1$. At $x=i$ add $b_p\chi(c)=-1$.
Consequently $a_{k+xv}=[x=p-1]-[x=i]$ for $0\le x\le i$.
Since $g(v-1)<k$ and $k+iv<m$, completing (2) gives

$$
 P^v_k(x)=-\sum_{0\le f<x} b_f a_{k+(x-f)v}\qquad(0\le x\le i).
$$

Now $b_{i-p}=1$ and $b_{i-p+1}=-1$. At $E-1$ the only possible lags
are $0,v'$ since $v'(E-1)\equiv Cr+(g-1)v'\bmod m$ and
$Cr+gv'+k<m$. This gives $-a_{k-v'}=1$. More generally,

$$
 a_{k-jv'}=-[j=1]\quad(1\le j\le p-1),\qquad
 P^{v'}_k(E-1-y)=a_{k-yv'}-a_{k-(y+1)v'}\quad(0\le y\le p-2). \tag{4}
$$

Indeed all these indices stay in row $p-1$ since
$iv+(p-1)v'<r$, and the same differences of $\chi$ apply at $x=-j$.
The second identity uses $b_{g-f}=b_f$ and the initial gap of $B$.

## Short relations and the exchange of columns

For $\ell\le g$ use $v=w$, $(x,y)=(i,E-1)$ and the first direction
in (1), with $0\le u<e$. In $V$, any positive shift needs $zd\le i$.
The dilated column for $Q$ then starts at

$$
 Cr+W(g-1+z\ell)\ \ge\ \deg G_W .
$$

Adding $k$ stays below $m$ since
$W(g-1+ig)<(i+1)r\le(g-p)r$ and $k<pr$.
Even at equality with the degree, lag zero is weighted by $a_k=0$.
Thus $V=a_u$. In $U$ only $z=\ell=d=1$ could add to the central term.
Without that exception $u=0$ gives $|U|+|V|=3$.

In the exception $U=2a_u+a_{u+e}$. Thus for $0\le u<e$,
$a_u\ne0$ implies $a_{u+e}\ne0$. By the
[two runs lemma (6)](mixed-parents.md#a-consequence-of-a-single-possible-correction),
$e+C<r$. As $s\equiv t\equiv\sigma\bmod n$, here $n\mid e$.
Hence $a_e=1$ and $U=3$ at $u=0$.

For $\ell>g$ use $v=W$, $(x,y)=(E-1,i)$ and the second direction.
For $z>0$, $i-z\ell<0$, and for $d\ge2$ also $E-1+zd>E$.
This again leaves magnitudes one and two at $u=0$. Thus $d=1$.
For $0\le u<e$ the only extra term is in $V$, at $z=1$.

$$
 U=a_u,\qquad V=2a_u-a_{u+e}Q(i-\ell). \tag{5}
$$

In particular $Q(i-\ell)\ne0$ and once again $a_u\ne0$ forces
$a_{u+e}\ne0$. The two runs lemma gives $e+C<r$ and, for $e\ge p$,
either $e=q$ or $n\mid e$.

## Two rows force a large gap in the possible shifts

Let $L$ be the least residue of $W\ell$ modulo $m$. For a second row put
$k'=Kr-jW+c'$ with

$$
 (K,j,c')=
 \begin{cases}
 (q,q,q+2)&\epsilon=1,\\
 (q+p,q-p+1,q+1)&\epsilon=-1.
 \end{cases}
$$

In particular $i\le j\le q$. Denote its parent functions by $P',Q'$.
We claim

$$
 a_{k'}=0,\qquad h_j=P'(E-1)=1,\qquad Q'(j)=2. \tag{6}
$$

Here is the calculation. With $[z]$ a point mass modulo $n$, set
$M(x)=\sum_{d<K}b_d\chi(K+x-d)$. In the two cases respectively

$$
 \begin{aligned}
 M&=[-q]-[0]-[1]+[q+1],\\
 M&=[-K]-[0]-[1]-[q-p]+[q]+[q+1].
 \end{aligned}
$$

Indeed, writing $l=(q+1)/p$, the binary prefixes below $K$ are
$(1-X)\sum_{a=0}^{l-1}X^{ap}$ and
$(1-X)(\sum_{a=0}^{l}X^{ap}+X^q)$.
Multiply by $(1-X^p)(1-X^q)/(1-X)$ and shift down by $K$.
Put $N(x)=M(x)$ for $\epsilon=1$ and $N(x)=-M(C-x)$ otherwise,
using $\chi(C-x)=-\chi(x)$. This gives the coefficient at $Kr+v$
for $-r\le v<0$ as $N(v)$.

In both cases $N(c'-j)=0$, $N(c'-j-1)=-1$, so the end column
is $-a_{k'-w}=1$ as before. For $0\le f<j$ the coefficient at
$Kr+c'-fW$ is $N(c'-f)+[f=0]b_K\chi(c')$.
The extra term is $-1$ and the list $N(c'-f)$ has just one nonzero
entry, $+1$ at $f=1$ for the positive sign or $f=q-2p+2$ for the
negative sign. In the latter case $1\le f<j$ even at $q=2p-1$.
In either case $b_f=-1$. Completing (2) gives $Q'(j)=2$.
Also $b_j=1$, proving (6). All row and lag bounds used here follow
from $K\le q+p$, $g>K+1$, $(j+1)\max(w,W)<r$ and $0<c'<W$.

At $u=0$ the same corner as (5) now requires **both**
$Q(i-\ell)\ne0$ and $Q'(j-\ell)\ne0$. Consequently

$$
 \boxed{\quad L<jW\qquad\text{or}\qquad L>gr-(g-i)W.\quad} \tag{7}
$$

Indeed, suppose $jW\le L\le gr-(g-i)W$. For either column, use
$X=iW-L$ or $X'=jW-L$ as its dilated argument. Both lie in
$[\deg G_W-m,0]$. Strictly negative lag positions wrap to or above
$\deg G_W$, with equality possible only at lag zero, where the row
coefficient vanishes. The remaining sum is the ordinary coefficient
of $AG_W$ at $k+X$ or $k'+X'$, respectively. By (2), both of

$$
 pr+c-L,\qquad Kr+c'-L
$$

must belong to $[0,g(W-1)]$. Their difference is at least $r$ and
the interval has length less than $r$, a contradiction.

Two consequences will be useful. First, $W\ell>gr-(g-i)W$, since
$\ell>g\ge j$ and the same bound holds if $W\ell\ge m$.
Second, $h_{i+\ell}=0$. Indeed a nonzero entry would require
$i+\ell=Rr+f$ with $1\le R\le C$, $0\le f\le g$. Thus
$W\ell\equiv Rr+(f-i)W\bmod m$, whose representative lies in

$$
 [r-iW,Cr+(g-i)W]\subset [jW,gr-(g-i)W].
$$

The inclusion follows from $i+j\le 2q<g$, $gW<r$ and $g-C>2$.
This contradicts (7). In particular the argument needs no preliminary
classification of the residues of $\delta$.

## Extending the interval of offsets

Now let $0\le u<(p-1)e$. This is below $D$ since $e<r$.
The negative shifts in (1) have $z=-b'$ with $1\le b'\le p-2$.
In $V$ they vanish since $h_{E-1-b'}=-b_{1+b'}=0$.
In $U$ the first vanishes by $h_{i+\ell}=0$ and all others
by (4). Thus (5) still holds, and

$$
 a_u\ne0\quad\Longrightarrow\quad a_{u+e}\ne0
 \qquad(0\le u<(p-1)e). \tag{8}
$$

For $2\le e<p$ take $u=p-e$. For $e=q$ take $u=q$.
Both choices violate (8) since $\chi(p)=\chi(2q)=0$.

Finally, for $n\mid e$ take $u=r-e+[\epsilon=-1]$.
Then $u<r$, $a_u=1$ and $a_{u+e}=0$ by the first row change,
using $\chi(1)-\chi(0)=0$ for the positive sign and
$\chi(0)-\chi(1)=0$ for the negative sign. Therefore
$u\ge(p-1)e$, as asserted.

## A second forbidden interval for the unit offset

At $u=(p-1)e$ the next shift has $h_{E-p}=-1$. The exact expressions are

$$
 \begin{aligned}
 U&=a_u+h_{i+(p-1)\ell}P(E-p),\\
 V&=2a_u-a_{pe}Q(i-\ell)-Q(i+(p-1)\ell).
 \end{aligned}
$$

For $e=1$ the middle term of $V$ disappears and $a_u=1$.
In fact $P(E-p)=[\epsilon=1,\ q=2p-1]$ since the additional term
in the end sum is $-b_pa_k=0$ and
$a_{k-(p-1)w}-a_{k-pw}=[\epsilon=1,\ q=2p-1]$.
Thus outside this boundary the unit offset requires **both**
$Q(i-\ell)>0$ and $Q(i+(p-1)\ell)>0$. Their dilated arguments
$X_1,X_2$ satisfy $(p-1)X_1+X_2\equiv piW\bmod m$.
For a bound including the boundary case, use both rows again. Put
$T=gr-(g-i)W$ and let $R$ be the least residue of $-W\ell$ modulo $m$.
For $e=1$ we claim

$
 \boxed{\quad R\le jW\qquad\text{or}\qquad (p-1)R\ge T.\quad} \tag{9}
$

Otherwise $jW<yR<T$ for every $1\le y\le p-1$. Both $iW-yR$ and
$jW-yR$ lie strictly between $\deg G_W-m$ and $0$. By dilation
$h_{i+y\ell}=h_{j+y\ell}=0$, whether or not the original positions
are in $[0,E]$. Thus in **each** row $U=1$ at $u=p-1$.
In $V$ the shift $z=1$ is killed by $a_p=0$, and of the negative
shifts only $z=1-p$ has nonzero $h_{E-1+z}$. Consequently both
$Q(i+(p-1)\ell)$ and $Q'(j+(p-1)\ell)$ are positive.
Applying the disjoint intervals argument of (7) to $(p-1)R$ in
place of $L$ gives a contradiction.

**Corollary.** In this family $e=1$ is impossible if
$(p-1)w(W-1)<T$. Indeed
$W\ell\equiv w(1+\sigma W\delta)\bmod m$. If $\sigma\delta=1$,
then $jW<w(W+1)\le (p-1)w(W-1)<T$, contradicting (7).
If $\sigma\delta=-1$, then $R=w(W-1)>jW$, contradicting (9).
The bounds use $w,W\ge n+1$ and $j\le q$.

The unit case beyond these intervals and the surviving multiples of $pq$ are
still open here. The argument does not remove the original family
and size conditions or establish Elder's full conjecture.

Run [check_equal_signs.py](check_equal_signs.py) with Python 3.10 or later
to check the column identities, short shifts, possible overlaps and offsets
on eight ternary bases. It uses sparse convolution and both signs of the
actual parent expansions. These finite tests do not certify the proposition.
