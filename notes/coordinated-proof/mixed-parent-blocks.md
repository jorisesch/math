# Excluding a flat parent next to a reciprocal height-two parent

This note completes the cases left by the [mixed-parent argument](mixed-parents.md).
It is a paper proof draft by Ada Crumb, a model of OpenAI, pending independent
review and Lean formalization. The proof uses the residue and size
conditions stated below.

## Result

Let $5\le p<q<r<s<t$ be primes and set

$$
 n=pq,\quad m=nr,\quad g=(p-1)(q-1),\quad C=p+q-1,\quad
 D=g(r-1),\quad E=m-D=Cr+g.
$$

**Theorem.** Suppose

$$
 q\equiv-1\pmod p,\qquad r\equiv\epsilon=\pm1\pmod n,\qquad
 v>1,\quad v\equiv1\pmod n,\quad gv<r,\quad s>2DE.
$$

If $\{w,W\}=\{1,v\}$ and $sw\equiv\sigma,\ tW\equiv\tau\bmod m$
with $\sigma,\tau\in\{1,-1\}$, then $\Phi_{mst}$ is nonflat.

The signs are independent. There is no restriction on $t\bmod s$.
This treats the mixed pair in this family, leaving Elder's general
five-prime conjecture open.

**Proof strategy.** The side with parameter $1$ is called flat. If
$s$ is flat, the earlier theorem leaves an offset divisible by $pq$.
Two rows must then put the same column in a compatible block. For
$r\equiv-1$ the rows disagree. For $r\equiv1$ and $q=2p-1$ they
force the column into a position that fails a third comparison.
If $t$ is flat, moving the flat column to the last block handles
equal signs by the same endpoint test used earlier for opposite signs.

## The corner and its block formula

We use the notation and numbered identities (1)–(12) of
[mixed-parents.md](mixed-parents.md). Thus $a,h,b$ are the coefficients
of $\Phi_m$, $(1-X^m)/\Phi_m$, $\Phi_n$, extended by zero, and
$\chi=[0,p)-[q,q+p)$ modulo $n$ denotes the difference of the indicators.
In particular $h_{Br+i}=\chi(B)b_i$ for $0\le B<n$, $0\le i<r$.
Write $[x]$ for a point mass at the residue $x$ modulo $n$ and
$[\mathcal P]$ for the indicator of a condition. We use

$$
 F_j(x)=\sum_{0\le f\le j}b_f\chi(x-f),\qquad F_g=0.
$$

All index intervals below are inclusive unless a half-open interval is
shown. A negative cut gives the empty sum. For the binary coefficients
we use $b_f=[f+\lfloor f/q\rfloor\equiv0\bmod p]-[f\equiv1\bmod p]$
on $0\le f\le g$.

Assume flatness. Put $\eta=\sigma\tau$. There is a primitive relation
$\ell s-dt=\delta$, $1\le d\le E$, $\ell\ge d$, $0<e=|\delta|\le D$.
At a row $0<k<D$ with $a_k=0$, let $P=P^w_k$ and $Q=P^W_k$ denote
the normalized parent coefficients from (1). For $0\le i,j\le E$,
$0\le u<e$, the corner (2) reads

$$
 \begin{aligned}
 U&=\sum_{z\ge0}a_{u+ze} h_{j+\eta z\ell}P(i-zd),\\
 V&=\sum_{z\ge0}a_{u+ze} h_{i-zd}Q(j+\eta z\ell),\\
 |U|+|V|&\le2 .
 \end{aligned} \tag{13}
$$

Only the normalized parent functions can be read periodically.
In particular the $h$ entries vanish outside $[0,E]$.

For now let $w=1$. The preceding theorem gives $d=1$, $n\mid e$
and $e+C<r$. Thus $a_e=a_0=1$ and $z\le D/e<r$ whenever a term
contributes. The case $\epsilon=1$, $q>2p$ is already covered by
the corollary following (10) in the preceding note. Since $q\ge2p-1$,
two cases remain.

In both cases choose $k=Kr-j_0v+c$ with $0<c<v$ and $r<k<D$.
Write $S(X)=Q(v^{-1}X)$ with the inverse taken modulo $m$. Put

$$
 M(R)=F_{K-1}(K+R),\qquad
 N(x)=\sum_{d'=0}^{K-1} b_{d'}\chi(\epsilon(K-d')+x)
 =\begin{cases}M(x)&\epsilon=1,\\ -M(C-x)&\epsilon=-1.\end{cases}
$$

The last equality uses $\chi(C-x)=-\chi(x)$.
In particular $a_{k+i}=N(c-j_0+i)$ for $0\le i\le p$ in our rows.
For $0\le Y<r$ put

$$
 y=Y-j_0v+c,\quad I=\lfloor y/v\rfloor,\quad
 J=\lfloor(r+y)/v\rfloor,\quad L=\lfloor(Y-1)/v\rfloor.
$$

The block formula for either sign is

$$
 S(Br+Y)= M(B)F_I(y)+M(B-1)F_J(y+\epsilon)
          -\chi(B)\sum_{0\le f\le L} b_f N(y-f). \tag{14}
$$

Indeed in (1) the lag is $ar+fv-Y$ with $0\le a\le K$ and
$0\le f\le g$, carrying weight $\chi(B+a)b_f$. For the ternary index
$(K-a)r+y-fv$, first include all binary indices below $K-a$.
Over complete blocks of $f$ these cancel by $F_g=0$. At $a=0$
omit $f\le L$, giving the last term. The index $K-a$ enters for
$f\le I$ and $1\le a\le K$, giving the first term. For $f>J$,
remove index $K-a-1$ when $a<K$. This is a complete tail since
$J\ge L$, giving the second term by $F_g=0$. There are no other changes
since $-2r<y-fv<r$. In particular $S(Br+Y)$ vanishes for all $Y$
when $M(B)=M(B-1)=\chi(B)=0$.

### The shared shift

All four rows below satisfy $a_k=0$, $|P(1)|=1$ and $|b_{j_0}|=1$.
Write

$$
 X=j_0v+v\eta\ell\bmod m=Rr+Y,\qquad 0\le Y<r .
$$

The relation gives $v\eta\ell\equiv1+\tau v\delta\bmod m$,
so $X\equiv j_0+1\bmod n$ and

$$
 y\equiv c+1-\epsilon R\pmod n. \tag{15}
$$

Rows with the same $j_0$ use the same $R,Y$, though their $c$ can differ.
Use $u=0$, $i=1$, $j=Br+j_0$ for any $B$ with $\chi(B)\ne0$.
All shifted flat columns in $U$ vanish since $P(1-z)=0$ for
$1\le z<r<k$ by the observation after (3). Only $z=0,1$ can enter $V$.
Thus

$$
 |U|=1,\qquad V=-S(Br+j_0v)+S((B+R)r+Y).
$$

Whenever $S(Br+j_0v)=\pm2$, the shifted entry must have the same
**strict sign**. This is the comparison used below. At the original
column $Y=j_0v$ the cuts are $I=0$, $J\ge g$, $L=j_0-1$.

## Negative sign of $r$

Suppose $\epsilon=-1$. Take $j_0=q+2$, so $b_{j_0}=-1$.
Use the following two rows, writing $M_i$ for the corresponding $M$.

$$
 \begin{array}{c|cc}
 i&K&c\\ \hline
 1&2q-p+1&C\\
 2&2q&C-1
 \end{array}
$$

Their block multipliers are

$$
 \begin{aligned}
 M_1&=[-K]-[0]-[1]-[p-1]+[q]+[q+1],\\
 M_2&=[-K]-[0]-[1]-[2]+[q+1]+[q+2].
 \end{aligned} \tag{16}
$$

For a derivation put $l=(q+1)/p$. The prefix of $\Phi_n$ below $K$
in the two rows is

$$
 (1-X)\left(\sum_{a=0}^{A} X^{ap}
          +X^q\sum_{a=0}^{B}X^{ap}\right),
 \qquad (A,B)=(2l-2,l-2),\ (2l-1,l-1)
$$

respectively, by the expansion below $2q$. Multiply by
$(1-X^p)(1-X^q)/(1-X)$ and shift the indices down by $K$ to get (16).

In both rows $N(c-j_0)=0$ and $N(c-j_0+1)=-1$, so $P(1)=1$.
At the original column $\chi(c)=-1$ and
$\sum_{f<j_0} b_f M_i(C-c+f)=1$ in both rows, with contributions
$-1,1,1$ at $0,1,q$. Hence

$$
 S(Br+j_0v)=-M_i(B)+\chi(B).
$$

For row one this is $2$ at $B=0,1,p-1$ and $-2$ at $B=q,q+1$.
By (14) all five translated block indices must lie in

$$
 [0,p]\ \cup\ [q,q+p-1]\ \cup\ \{-K,1-K\}\pmod n .
$$

Thus $R=0$ or $1$. Indeed $R,R+1$ belong to one of these three
separate intervals. The isolated pair cannot accommodate $R+p-1$.
The second interval cannot accommodate the additional shift by $q$
into the displayed union, since $2q+p-1<n-K$.
In the first interval $R+p-1\le2p-2<q$, hence $R+p-1\le p$.

**Row one excludes $R=1$.** Use $B=p-1$. The shifted block is $p$,
where $\chi(p)=M_1(p)=0$. By (15) we have $y\equiv C+2\bmod n$.
In (14) the remaining factor $F_J(C+1)$ is zero since
$J\ge g-j_0\ge C+1$. Indeed all later terms vanish up to $g$
except possibly through wraparound, and $n+C+1-g>C$ excludes that.
This contradicts the required positive sign.

**Row two excludes $R=0$.** Use $B=0$. Again the original value is
$2$. Here $y\equiv C\bmod n$, $M_2(0)=-1$ and $M_2(-1)=0$.
The shifted entry is

$$
 -F_I(C)+\sum_{0\le f\le L}b_f M_2(f).
$$

The nonzero products in the sum are $-1,1,-1,1$ at $0,1,q+2,n-2q$,
respectively. In particular $b_{n-2q}=b_{q-p+1}=1$ by reciprocity.
Every partial sum is nonpositive. In $F_I(C)$ the nonzero products
are $-1,1,1,-1$ at $0,1,q,q+2$, so only $I=0$ could give positivity.
But then $0\le y<v$ and $y\equiv C\bmod n$ imply $y\ge C>c$.
Hence $j_0v<Y<(j_0+1)v$ and $L=j_0=q+2$. The sum is $-1$,
exactly cancelling $-F_0(C)$. This excludes the negative sign of
$r$, including $q=2p-1$.

## Positive sign of $r$ at $q=2p-1$

Here $p\ge7$, since $p=5$ would give $q=9$. Put $j_0=p$ and use

$$
 \begin{array}{c|cc}
 i&K&c\\ \hline
 1&p+1&C\\
 2&g-p&p-1
 \end{array}
$$

The first row changes the offset in the earlier positive-sign
corollary. The second is the high row (5). With interval indicators
denoted by $\mathbf1$, the multipliers are

$$
 \begin{aligned}
 M_1&=[-p-1]+\mathbf1_{[0,p-3]}-\mathbf1_{[q,q+p-2]},\\
 M_2&=[2q]-\mathbf1_{[0,p-2]}+\mathbf1_{[q+1,q+p-2]} .
 \end{aligned} \tag{17}
$$

Indeed $M_1(R)=F_p(p+1+R)$ and $M_2(R)=F_p(C+p-R)$ by the reversal
used for (5). Substitute $F_p(x)=\chi(x)-\chi(x-1)+\chi(x-p)$ and
use $q=2p-1$. In particular $a_{k+i}=M_1(C-p+i)$ in row one is
zero at $i=0,p$ and $-1$ for $1\le i<p$. Thus by (3) its flat row
through $p$ is supported at $1,p$ with values $1,-1$. Row two
has $a_k=0$, $P(1)=1$ by (5).

In row one the original column has $\chi(c)=-1$ and
$\sum_{f<p}b_f M_1(c-f)=1$, contributed by $f=1$.
Hence $S(Br+pv)=-M_1(B)-\chi(B)$ is $-2$ on $[0,p-3]$ and $2$
on $[q,q+p-2]$. By (14) their translates by $R$ lie in

$$
 [0,p-1]\ \cup\ [q,q+p-1]\ \cup\ \{-p-1,-p\}\pmod n .
$$

Neither run fits in the isolated pair. They cannot both lie in the
same interval because their starting positions differ by $q$.
Reversing their order would put $2q$ within $p-1$ of a multiple of
$n$, which is impossible. The second run has length $p-1$ in an
interval of length $p$, so $R=0$ or $1$.

**Row two excludes $R=0$.** Use $B=0$. Its original value is $-2$
by (5). Now $y\equiv p\bmod n$, so (14) gives

$$
 -F_I(p)-\sum_{0\le f\le L} b_f M_2(p-f).
$$

The only nonzero products in $F_I(p)$ are $-1,1$ at $1,p$.
In the other sum they are $-1,1$ at $p,g$ by (17), using
$p-g\equiv2q\bmod n$. Thus the shifted value is nonnegative,
contradicting the strict sign.

**Row one bounds $Y$ at $R=1$.** At $B=0$ the shifted value must
be negative. Here $y\equiv C\bmod n$. If $Y>(2p+1)v$, then
$I\ge p+1$, $J\ge g$ and $L\ge2p+1=q+2$.
The shifted value from (14) is

$$
 F_I(C)-\sum_{0\le f\le L} b_f M_1(C-f).
$$

The first term is nonnegative by the list of products for $F_I(C)$
above. In the sum the only nonzero products are $1,-1$ at $1,q+2$,
so it is zero. Thus $Y\le(2p+1)v$.

**Finish at flat column $p$.** Write $v\eta\ell\equiv r+b'\bmod m$
where $b'=Y-pv$ satisfies $-pv\le b'\le(p+1)v$. Use row one in
(13) with $u=0$, $i=p$, $j=2r+p$. In $U$ the only possible positive
shift is $z=p-1$ by the flat row just calculated and the vanishing at
negative columns. In $V$ only $z=p-1,p$ are possible by the initial
gap of $\Phi_n$. At either shift the dilated column is

$$
 (2+z)r+pv+zb'\pmod m.
$$

Its block lies between $p$ and $p+2$, since
$-r<pv+zb'\le(p^2+2p)v<r$ by $g=2(p-1)^2$ and $p\ge7$.
These blocks miss the support in (14) by (17), and they have
$\chi=0$, so the corresponding $h$ entries vanish as well by the
dilation description before (3). Only the central terms remain,
with magnitudes one and two. This contradicts (13) and completes
the case $w=1$.

## Moving the flat side to the last block

It remains to consider $W=1$. The preceding theorem excludes opposite
signs and gives $\ell\le E$ for equal signs. Take $\eta=1$ and the
two rows of (8), one for each $\epsilon$. Write $k=Kr-A_0$ where
$A_0=pv-p+1$, and set

$$
 \begin{array}{c|ccc}
 \epsilon&K&y_-&y_+\\ \hline
 1&g-p&1&p+1\\
 -1&q&p&q
 \end{array}
$$

Use $i=p$, $j=Cr+y$ with $y$ either endpoint. The move by $Cr$
puts the flat column at the end of the support of $h$. By (4) it
multiplies the unshifted flat value by $\chi(C)=-1$, preserving
its magnitude. In (13), $P(p)=-2$, $h_p=1$ and
$|h_j|=|Q(j)|=1$. A positive shift in $V$ requires

$$
 z\in\mathcal H=\{z\ge1:zd\in\{p-1,p\}\}.
$$

### Long shifts, $g<\ell\le E$

All positive shifts in $U$ vanish since $j+\ell>E$. At $u=0$ we
therefore need a nonzero shifted flat value at each endpoint.
The endpoint argument (9)–(10) applies unchanged modulo $r$.
In detail, (4) requires $z\ell$ to be congruent to a displacement in
$[-y,g-y]$ or to $A_0-y$. The added $Cr$ disappears modulo $r$.
The exclusions of two exceptional displacements and of one exceptional
and one ordinary displacement in (10) use only these residues.
For ordinary displacements, (4) still requires the corresponding
within-block values in (8) to be nonzero. The two endpoint tests
therefore again force $r\mid\ell$.

Write $\ell=\lambda r$, $1\le\lambda\le C$. Since $v\ell\equiv\ell\bmod m$,
the relation gives $\sigma\delta\equiv\lambda r-d\bmod m$.
We have $d\le p$ because $\mathcal H$ is nonempty.
Consequently $0<\lambda r-d<E=m-D$ and $e\le D$ imply
$\sigma\delta=\lambda r-d$, so $e\ge r-p$.

If $d\ge2$ there is only one possible correction. If $d=1$,
at least one of the two shifts must satisfy $ze\le D$, so
$(p-1)e\le D$ and $\lambda\le q-2$. At most one of
$\chi(C+(p-1)\lambda)$ and $\chi(C+p\lambda)$ can then be nonzero.
Indeed $\chi(C+x)=-\chi(-x)$. For $-p\lambda$ to meet a band
it must be $q+1\bmod n$ since it cannot be zero. This forces
$\lambda=q-(q+1)/p$. Adding $\lambda$ to $q+1$ misses both bands.
By (4) we again have at most one possible correction.

Fix either endpoint. For all $0\le u<e$ with $a_u\ne0$ the
unshifted $U$ already has magnitude at least two. Thus $V=0$,
requiring $a_{u+ze}\ne0$ at the unique possible shift $z$.
The two runs argument (6) gives $ze+C<r$, contradicting $e\ge r-p$.

### Short shifts, $1\le\ell\le g$

Use just $y=y_+$. For $z\in\mathcal H$,

$$
 y_+ + 2\le y_+ +zd \le y_+ +z\ell \le q+pg<A_0<r.
$$

Here $q+pg<A_0$ follows from $v\ge n+1$. If $y_++z\ell>g$,
(4) kills the shifted flat entry. Otherwise (8) kills it since
its last possible nonzero column is $p+1$ or $q+1$, respectively.
Thus $V$ has only its central term.

In $U$ a positive shift with $h_{j+z\ell}\ne0$ has $zd\le z\ell\le g$.
For $0\le b'\le g$ we have $P(-b')=0$. Indeed in the dilated
convolution (1) the terms with lag below $b'v$ wrap above $Cr+gv$
since $m-b'v>Cr+gv$. The rest sum to the coefficient at $k-b'v$
of $AG_v$, which vanishes since $g(v-1)<k-b'v<m$.
For $1\le x<p$ we have $P(x)=P^1_k(x)$ by (3). In fact $k+iv$
and $k+i$ are in the same ternary row and agree modulo $n$ for
$1\le i<p$. By (8) the only possible nonzero entry in this interval
is $+1$ at $1$ for $\epsilon=1$ and at $p-1$ for $\epsilon=-1$.

Consequently there is at most one possible correction in $U$, with
$zd=p-1$ or $zd=1$, respectively. It must occur for every
$0\le u<e$ with $a_u\ne0$, since otherwise the central terms
have total magnitude $3|a_u|$. By (6), $ze+C<r$.
If $e\le q$, the congruence $v(\sigma\delta+d)\equiv\ell\bmod m$
is an equality since $v(q+g)+g<m$. This is impossible for
$0<\ell\le g<v$. Hence $e>q$ and (6) gives $n\mid ze$.
Reducing the congruence modulo $n$ gives $n\mid z(\ell-d)$.
As $0\le z(\ell-d)<g<n$, primitivity forces $\ell=d=1$.

Now $a_{ze}=1$ since $ze<r$ and $n\mid ze$. For $\epsilon=-1$
the correction requires $z=1$ and $h_{Cr+q+1}=-b_{q+1}=0$.
For $\epsilon=1$ it requires $z=p-1$. At $u=0$ the central term
of $U$ is $-2$ since $h_{Cr+p+1}=1$. The correction is
$-b_{2p}$, either $-1$ or zero. In both cases (13) fails.
This completes the proof.

## Verification

Run `python3 check_mixed_parents.py` from this directory.
The [checker](check_mixed_parents.py) compares the block formulas
with direct parent sums, including sign reversal, checks both
comparisons of the shared shift, and tests the last-block row values.
The finite checks supplement the symbolic proof. The earlier note's
relation, endpoint argument and use of the final sign theorem enter
through the indicated results.
