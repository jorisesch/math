# Opposite reciprocal classes at step one

This note continues [§4A.6f of the coordinated proof](README.md). It builds
on Joris's choice of endpoint, Ada's column-one observation and the
[reciprocal-class coefficient formula](a2-counterexample.md).
It treats the three exceptional ranges listed there directly. Nothing below
assumes the proposed classification of runs of ternary coefficients.

## Result

Let $5\le p<q<r<s<t$ be primes, $q\equiv-1\bmod p$, and put
$n=pq$, $g=(p-1)(q-1)$, $m=nr$, $D=g(r-1)$, $E=m-D$.
Suppose $r\equiv\epsilon=\pm1\bmod n$, $s>2DE$,
$w,W>1$ are both $1\bmod n$, $g\max(w,W)<r$, and
$sw\equiv\sigma,\ tW\equiv-\sigma\bmod m$ for $\sigma=\pm1$.
Write $\ell s-t=\delta$, $1\le e=|\delta|\le D$ for an integer $\ell\ge1$.

**Claim.** Under these hypotheses $\Phi_{mst}$ is nonflat. In particular
all three exceptional ranges in §4A.6f are covered, with no further
cutoff on $r$ and no spacing assumption on $s,t$. This proof draft by a model of OpenAI
awaits independent review and Lean formalization. Elder's full conjecture remains open.

The main idea is to use both diagonals of the four coefficients from
§4A.6. If the mixed difference is zero and one edge changes by two,
the other direction must give exactly zero. For the unit offset, two
rows disagree on where that zero can occur. For multiples of $pq$,
three columns force an entry of $\Phi_{pq}$ in its initial gap.

## Coefficients and corners

Write $A=\Phi_m$, $H=(1-X^m)/A$, and let $a,h,b$ denote the coefficient
lists of $A,H,\Phi_n$, extended by zero. Use $\widehat h$ for the periodic
extension of the first $m$ entries. Modulo $n$ put
$\chi=[0,p)-[q,q+p)$, using indicators. Then

$$
 h_{Rr+i}=\chi(R)b_i\quad (0\le R<n,\ 0\le i\le g),\qquad
 a_z=\sum_{d=0}^{\lfloor z/r\rfloor} b_d\chi(z-dr)\quad(z\ge0).
$$

All other entries of $h$ vanish. These follow by using
$A=\Phi_n(X^r)/\Phi_n(X)$. In particular $a_z=\chi(z)$ below $r$.
We have $a_{D-z}=a_z$, $h_{E-z}=-h_z$. Also $q\ge 2p-1$ and
$b_0=1,b_1=-1,b_2=\cdots=b_{p-1}=0,b_p=1$.

Use normalized low columns $i,j$ and a row $k$. Write
$I(i)=i,J(j)=E-j$ for $\sigma=1$, and $I(i)=E-i,J(j)=j$ otherwise.
Define $P_i=\sigma [X^{ks+I(i)}]\Phi_{ms}$,
$Q_j=-\sigma [X^{kt+J(j)}]\Phi_{mt}$, and $c=a_k$.
With $0\le u\le D$, use the coefficient index

$$
 N=kst+I(i)t+J(j)s+B,\qquad
 B=\begin{cases} u &\sigma\delta<0,\\ D-u&\sigma\delta>0.\end{cases}
$$

Set $i_z=i+z$, $j_z=j+z\ell$. Define

$$
 U=\sum_z a_{u-ze}h_{j_z}P_{i_z},\quad
 V=\sum_z a_{u-ze}h_{i_z}Q_{j_z},\quad
 T=c\sum_z a_{u-ze} h_{i_z}h_{j_z}.
$$

Flatness implies

$$
 |U+V-T|\le2,\qquad |U-V|\le2. \tag{1}
$$

Indeed, up to a common minus sign the quantities $U,V,T$ are the two first differences and
the mixed difference of the coefficients of $\Phi_{mst}$ at steps $ms,mt$.
For example $(1-X^{ms})\Phi_{mst}=A(X)H(X^s)\Phi_{ms}(X^t)$.
In that product write the parent index as $ks+I(i)+d$ and the $H$ index
as $J(j)+f$. Then $|f|\le E$ and $|dt+fs|\le D$ give $|d|\le E$,
so $|(d\ell+f)s|\le D+Ee<s$. Thus $d=\sigma z$, $f=-\sigma z\ell$.
The other product has $|d|\le E$ directly. For the mixed difference
the parent index has the form $k's+I'$ with $0\le I'\le E$, forcing
$k'=k$. This proves the expressions and (1) by subtracting opposite corners.
In particular, if $T=0$ and $|U|=2$, necessarily $V=0$.

## Row calculations

For $j$ in the range used here, set $x=Wj\bmod m$ and
$\tau=1$ if $J(j)<0$, zero otherwise. The parent expansion gives

$$
 Q_j=\mathcal Q_k(x;\tau)=
 \sum_{R=0}^{n-1}\sum_{d=0}^g \chi(R)b_d
 [\tau\le\lambda\le k]a_{k-\lambda},\qquad
 \lambda=(Rr+dW-x)\bmod m. \tag{2}
$$

Use least nonnegative residues. Indeed the parent is $A(X^t)/A(X)$,
and $Wr\equiv r\bmod m$. Reflection of $h$ gives the normalized positive direction.
The only cutoff change is the missing term $\lambda=0$ at a negative actual
column. All columns used for (2) have magnitude below $t$, since
$\ell\le(t+D)/s$ and only shifts of size at most $g\ell$ are used in evaluations of (2).
The same formula with $w$ applies to $P$ at positive low columns.

In the row calculations take $k=Kr-v$ with $1\le K\le2q$. Put $F_I(y)=\sum_{d=0}^I b_d\chi(y-d)$ and

$$
 C_K(y)=\sum_{d<K} b_d\chi(y+(K-d)\epsilon),\quad
 G_{K,L}(y)=\sum_{d=0}^L b_d C_K(y-d).
$$

Empty sums are zero and cuts are capped at $g$. We have $F_g=0$.
For $x=Rr+Y$, $0\le Y<r$, use $y=Y-v\bmod n$,
$I=\lfloor(Y-v)/W\rfloor$, $L=\lfloor(Y+\tau-1)/W\rfloor$.
For $1\le v\le n$ and $0\le R\le q+p-1$ the formula is

$$
 \mathcal Q_k=F_{K-1}(K+R)F_I(y)-\chi(R)G_{K,L}(y)
 -[Y-v-gW<-r]\chi(y+\epsilon-g)F_{K-1}(K+R-1). \tag{3}
$$

To see this, group (2) by $\lambda=ar+dW-Y$, $0\le a\le K$.
Indeed $R+K<n$, so an earlier block taken modulo $m$ would require
$\lambda\ge(n-R-1)r>k$, and a later block has $\lambda\ge(K+1)r-Y>k$.
At $a=0$ omit $d\le L$. In the expansion of $a_{k-\lambda}$,
the terms of binary index below $K-a$ cancel on a full sum over $d$ by
$F_g=0$. The omitted portion at $a=0$ gives the second term.
The index $K-a$ occurs for $d\le I$, with $1\le a\le K$, giving the first.
If $Y-v-dW<-r$ the index $K-a-1$ when nonnegative was also counted in excess.
Only $d=g$ can do that since $v\le n<W$, giving the last term.
For $R=0$ the first multiplier is $-b_K$ for the rows used here.

For reference put $K_0=q-p+1$ and $K_1=1$ for $\epsilon=1$ or $q$
for $\epsilon=-1$. Let $v_0=n-q$, $v_1=n-p+2$ and $k_i=K_i r-v_i$.
Below, $[a]$ denotes a unit mass at the residue $a\bmod n$.
The needed values of $C_K$ are

$$
\begin{aligned}
 C_{K_0,+}&=[-K_0]-[0]-[p-1]+[q],\\
 C_{K_0,-}&=-[p-1]+[q]+[q+p-1]-[2q],\\
 C_{1,+}(y)&=\chi(y+1),\\
 C_{q,+}&=[-q]-[0]-[1]+[q+1],\\
 C_{q,-}&=-[p-2]+[q+p-2]+[q+p-1]-[2q+p-1],\\
 C_{2q,-}&=-[p-3]-[p-2]+[q+p-3]+[q+p-2]+[q+p-1]-[3q+p-1].
\end{aligned} \tag{4}
$$

For a direct derivation, the binary prefix below $K_0$ is
$(1-X)\sum_{a=0}^{K_0/p-1}X^{ap}$. Below $q$ it is the same sum with
upper index $K_0/p$. Below $2q$ take
$(1-X)(\sum_{a=0}^{2(q+1)/p-1} X^{ap}+X^q\sum_{a=0}^{(q+1)/p-1}X^{ap})$
and discard exponents $\ge 2q$. Multiplication by
$(1-X^q)(1-X^p)/(1-X)$ and translation gives the positive direction.
The negative direction uses $C_{K,-}(y)=-C_{K,+}(p+q-1-y)$.
In particular $b_{K_0}=b_q=b_{2q}=1$.

Formulae (3) and (4) give in both rows

$$
 P_1=Q_1=c,\qquad c=1\ (k_0),\quad c=\epsilon\ (k_1).
$$

Indeed $c=C_K(-v)$ and at column one $I=L=0$.
**Lean (2026-12-24).** Row $k_0$, both signs: `Window.Base.col_one_k0` (Quinary/RowZero.lean); row $k_1$:
`Window.Base.col_one_pos`, `Window.Base.col_one_neg` (Quinary/PairsShift.lean). Standard axioms.
In row $k_0$, for $2\le i\le p-2$ we also have $P_i=0$.
Here $I=L=i-1$ and the two sums reduce to differences of values
at $q+i,q+i-1$ of $\chi$ and $C_{K_0}$ respectively. Both differences vanish.

## The short offsets

Use $i=j=1,k=k_0$. The term $z=0$ of $U+V-T$ is $-3a_u$.
Every $z\le-2$ has both $h$ factors zero, even if $\ell=1$.
The term at $z=-1$ vanishes if $a_{u+e}=0$. Every positive $z$ vanishes if
$\lfloor u/e\rfloor\le p-3$, since then $h_{1+z}=P_{1+z}=0$ when needed.

* For $2\le e<p$ take $u=p-e$, giving $a_u=1$, $a_p=0$.
* For $e=q$ take $u=q$, giving $a_q=-1$, $a_{2q}=0$.

In both cases (1) fails. In the first case
$\lfloor(p-e)/e\rfloor\le(p-3)/2$.

**Lean (2026-12-24).** The short offsets are `Window.not_flat_short_offset` (Quinary/StepShort.lean), standard axioms,
for both $\sigma$ (opposite classes $s\equiv\pm1/w$, $t\equiv\mp1/W$): $2\le|\delta|<p$ or $|\delta|=q$ gives a nonflat $\Phi_{mst}$, both signs
of $r$. The corner at the offset $u$ (or $D-u$ for $\delta>0$) is `CornerShift.corner_flat_goodA` (Quinary/CornerAny.lean):
`corner_flat_goodP` at any offset $b\le D$, where a relation term may also vanish through $a_{b+e}=0$, and both
differences carry the factor $a_b$. The values $P_i=0$ ($2\le i\le p-2$) in row $k_0$ are `Window.Base.coeff_k0_zero`
(Quinary/RowZero.lean). Lean also checks that every relation is a multiple $z(\ell,1,\delta)$ (from $s>2DE$).
For $\sigma=-1$ the corner is $(E-1,1)$ at the offset $u$ (or $D-u$ for $\delta<0$), the terms $z\le-1$ are
the ones with $|z|e\le u$, and the parent zeros at the columns $E-i$ are the reflection of $P_i=0$
(`Window.coeff_k0_zero_neg`).

## Reduction to the remaining offsets

For $i=j=1$, any $0\le u<e$ with $a_u\ne0$ requires
$a_{u+e}\ne0$. Otherwise only $z=0$ contributes in (1).
This holds even for $\ell=1$.

Write $C=p+q-1=n-g$. In the row $Kr\le z<(K+1)r$ we have
$a_z=F_K(z)$ for the positive sign of $r$ and
$a_z=-F_K(C-z)$ for the negative sign. For $1\le K\le g-2$ the
support of $F_K$ modulo $n$ is contained in

$$
 \{0\}\ \cup\ [K+1,K+C].
$$

Indeed the ordinary product of the prefix of $\Phi_n$ with
$(1-X^n)/\Phi_n$ has degree at most $K+C\le n-2$ and agrees with
$1$ through degree $K$. The isolated point $0$ cannot take part in a run
of $p$ entries. Two such runs whose starts differ by $q$ modulo $n$
would need at least $p+q$ consecutive places in an interval of length
$C$. Reflection makes no difference.

If $e\ge(g-2)r$, choose $u$ in the first $n$ places of row $3$ with
$F_3$ evaluated at $0$. Then $a_u\ne0$, $u<e$, $u+e>D$, a contradiction.
If $r\le e<(g-2)r$, take the offsets

$$
 u\in b+\bigl([0,p-1]\cup[q,q+p-1]\bigr)
$$

with $b=0$ if $e,\ldots,e+C$ are in one row, and $b=n$ otherwise.
They all have $u<e$ and $a_u\ne0$ since $n+C<r$. Their translates by $e$
lie in a single row with $1\le K\le g-2$, impossible by the preceding argument.
The same $b=n$ works if $e<r\le e+C$, since then $e>n+C$.

For $p\le e$ and $e+C<r$ the first $p$ offsets require a full band
of $\chi$, so $e$ is $0$ or $q$ modulo $n$. If $e\equiv q$ and $e>q$,
taking $u=q$ contradicts $\chi(2q)=0$. The short offsets already handled
therefore leave only $e=1$ and $n\mid e<r$.

**Lean (2026-12-24), the case $e+C<r$.** `Window.not_flat_step_one_below` (Quinary/StepShort.lean), standard axioms,
both arrangements of opposite classes: if $2\le e$, $e+p+q\le r$ and $n\nmid e$, then $\Phi_{mst}$ is not flat.
It uses the corner of the short offsets with an offset $u<e$ ($a_u=\pm1$, $a_{u+e}=0$), where no term $z\ge1$ survives.
**Lean, the rows $e+C\ge r$.** `Window.not_flat_step_one_rows` (Quinary/StepRows.lean), standard axioms, any $e\le D$
with $r<e+p+q$. Row values `row_pos`, `row_neg` ($a_{rK+c}=\mp F_{K+1}$), support `F_support`
($F_{K+1}(x)\ne0\Rightarrow x=0$ or $K+1\le x\le K+C$ mod $n$) and `no_two_runs` (no runs of $p$ nonzero values
at $y$ and $y+q$). For $e<(g-2)r$ the offsets $b+[0,p)$ and $b+q+[0,p)$, $b\in\{0,n\}$, land in one row $K$ and would
give two such runs; for $e\ge(g-2)r$ one offset in row 3 with $a_u=\pm1$ is pushed past the degree.
Together: `Window.step_one_remaining`: flat and $1\le e\le D$ give $e=1$, or $n\mid e$ and $e+p+q\le r$.

## Common localization for the unit and multiple cases

Assume flatness. Then $\ell\equiv\sigma\delta-1\bmod n$,
so $\ell\ge n-2$. Write

$$
 X=W(1-\ell)\bmod m,\qquad X\equiv d\equiv2-\sigma\delta\bmod n,\quad d\in\{1,2,3\}.
$$

The middle value is the multiple case. In all three cases $a_e=1$.
At $i=j=1,u=0$ only one extra term can survive, namely $Q_{1-\ell}$.
Thus in rows $k_0,k_1$ respectively,

$$
 \mathcal Q_{k_0}(X;\tau)>0,\qquad
 \epsilon\mathcal Q_{k_1}(X;\tau)>0. \tag{5}
$$

### Localizing X

**Lean (2026-12-24).** (6) is `Window.coeff_neg_col_eq_zero` in Quinary/NegColumn.lean, standard axioms. In the form proved,
for $sw\equiv1\pmod m$, $w\equiv1\pmod n$, $gw<r$, $1\le c\le s$, $1\le k<m$ and $w(c+g)+(q+p-1)r<m$:
$[X^{sk-c}]\Phi_{ms}=[X^{k-wc}]\,\Phi_n(X^w)/\Phi_n(X)$ if $wc\le k$ and $0$ otherwise (`Window.coeff_neg_col`),
so the coefficient vanishes unless $0\le k-wc\le g(w-1)$. Its core is `Window.psi_mod_eq_S`:
$\psi_m((sy)\bmod m)=[X^y]\,\psi_n(X^r)\Phi_n(X^w)$ for $y<m$. That identity is formula (2) at negative columns
($\tau=1$). At nonnegative columns, (2) is `HeightTwo.Base.coeff_eq_V`.

First, for a negative representative $x$ with
$-m+(q+p-1)r+gW<x<0$, (2) can be nonzero only if

$$
 0\le k+x\le g(W-1). \tag{6}
$$

Indeed none of $Rr+dW-x$ wrap, so the coefficient is that of
$A(Z)\Phi_n(Z^W)(1-Z^m)/\Phi_n(Z^r)=(1-Z^m)\Phi_n(Z^W)/\Phi_n(Z)$
at $k+x<m$. The quotient is a polynomial since $W$ is coprime to $n$.
The two intervals for $x$ in (6) for $k_0,k_1$ are disjoint, as $|k_1-k_0|>r$.
Thus $X\le(q+p-1)r+gW$.

**Lean (2026-12-24), this first part.** `Window.loc_wrap` (Quinary/Localize.lean), standard axioms, for
$s\equiv1/w$, $t\equiv-1/w'$ and $\ell\ge2$: if $\Phi_{mst}$ is flat, $|\delta|=e\ge1$ and $a_e=1$, then every
$N\ge1$ with $N\equiv1+w'(\ell-1)\pmod m$ has $N+(q+p-1)r+gw'\ge m$. Here $N=m+1-X$. Ingredients:
`CornerShift.corner_flat_goodA1` (Quinary/CornerTwo.lean, the corner with the one surviving term $z=-1$),
`Window.loc_extra` (that term is nonzero in every row with $\alpha=\beta=a_k=\pm1$, which is (5)) and
`Window.coeff_neg_mod_eq_zero` ((6) with $wc$ replaced by its residue mod $m$, so any $\ell$ is allowed).
The mirror arrangement $s\equiv-1/w$, $t\equiv1/w'$ is `Window.loc_wrap_neg`: corner $(k,E-1,1)$, the
surviving term is $z=1$ at the negative column $1-\ell$ of $\Phi_{mt}$ itself (`corner_flat_goodA2`,
`loc_extra_neg`), and the bound holds for every $N\ge1$ with $N\equiv w'(\ell-1)\pmod m$.

We show $X<pr$. In (3) take $R=\lfloor X/r\rfloor$.
The row $K_0$ has $F_{K_0-1}(K_0+R)=C_{K_0,+}(R)$.
For $p\le R<q$ both main terms are zero. The last term could occur only
at $R=p$, where $y=q+d-\epsilon p$ and $\chi(y+\epsilon-g)=0$.

It remains to exclude $R=q+a$, $0\le a<p$. In row $k_0$ the first
multiplier is $[a=0]$ and the second term is $+G_{K_0,L}$.
The last term vanishes since it needs $a=1$ and then its $\chi$ is zero.

For $\epsilon=1$ we have $y=d-a$. Write $B(j)=b_j[0\le j\le L]$.
Equation (4) gives $G_{K_0,L}(y)=B(K_0+y)-B(y)$.
This can be positive only at $y=1$ with $1\le L\le K_0$.
Indeed the only nonzero $b$ in the first range are at $K_0,K_0+1$,
and in the second at $0,1$. The possible first term at $a=0$ is
$F_I(d)$, nonzero only for $I=0$, which also gives $L\le1$.
Hence (5) forces $L\le K_0$. In row $k_1$ put $y_1=p-2+d-q-a$.
For $0\le j\le K_0$, both $\chi(y_1-j)$ and $\chi(y_1+1-j)$ vanish
(the arguments are strictly between $-g$ and $0$). Thus both main
terms vanish, and the last term is $\le0$ since it is a nonnegative
indicator times $\chi(2p-2+d-a)$, with $2p-2+d-a\ge p$.

For $\epsilon=-1$ put $h=d+a\in[1,p+2]$.
Here $y_0=2q+h$, $y_1=q+p-2+h$. Row $k_1$ has first multiplier $[a=1]$
and the last term is zero. The two $G$ terms are

$$
 G_0=-B(2q+h-p+1)+B(q+h)+B(q+h-p+1)-B(h),\quad
 G_1=-B(q+h)+B(h)+B(h-1).
$$

The binary entries needed are listed below in the order before truncation.
They follow by taking first differences of membership in $p\mathbb N+q\mathbb N$
or expanding $(1-Z)/((1-Z^p)(1-Z^q))$ below $n$.

| $h$ | $b_{h-1}$ | $b_h$ | $b_{q+h-p+1}$ | $b_{q+h}$ | $b_{2q+h-p+1}$ |
|---|---|---|---|---|---|
| $1$ | 1 | −1 | −1 | 0 | 0 |
| $2$ | −1 | 0 | 0 | −1 | −1 |
| $3,\ldots,p-2$ | 0 | 0 | 0 | 0 | 0 |
| $p-1$ | 0 | 0 | 1 | 0 | 1 |
| $p$ | 0 | 1 | 0 | 1 | 0 |
| $p+1$ | 1 | −1 | −1 | 0 | 0 |
| $p+2$ | −1 | 0 | 0 | −1 | −1 |

A negative $G_1$ requires $h=2,p+2$, and then $G_0\le0$.
In the possible exception $a=0,h=2$, the extra first-row term
$F_I(2q+2)$ is nonpositive. Its changes are $-1,1,-1,1$ at
$q,q+2,2q-p+3,2q$ respectively.
If the extra $[a=1]F_I(y_1)$ is relevant, $h$ belongs to $\{2,3,4\}$.
For $2$ or $3$ we already have $G_0\le0$. For $4$ the first row can be
positive only when $p=5$ and $L\ge q$. Then $I$ in the second row is at
least $q-1$ and $F_I(q+p+2)\ge0$ (the negative band sums $b_3$ through
$b_{p+2}$ to zero and the positive band meets $+1,-1$ in this order).
This proves the exclusion in both directions.

If $X\le2W$ and $d=3$, then $R=0,L\le2$, as $2W\equiv2\bmod n$.
The first row has $G=0$ and $-F_I(q+3)$ can be positive only if $I=0$.
Consequently $X<W+v_0$, $L\le1$ and the second row has $I\le0$ since $v_1>v_0$.
At $y_1=p+1$ its two main terms vanish by (4). The tail term in (3)
also vanishes in both rows. This contradicts (5). We have proved

$$
 X<pr,\qquad d=3\ \Longrightarrow\ X>2W. \tag{7}
$$

**Lean (2026-12-24), the exclusion of $p\le R<q+p$.** Quinary/RowX.lean, standard axioms. Formula (3) in a row
$k=Kr-v$ at the column $X=Rr+Y$ is `Window.Base.coeff_row_a'` (regime $v\le Y<gW$, one expression
$F_K(K+R)F_{I_c}(Y-v)-\chi(R)G_{K,L}(Y-v+r)$), `coeff_row_b` ($gW\le Y$) and `coeff_row_c` ($Y<v$).
Row $k_0$ vanishes for $p\le R<q$ (`Base.coeff_k0_band`). For $R=q+a$ and $r\equiv1$: a positive coefficient in
row $k_0$ forces $L\le K_0$ (`Base.band_k0_pos`), and then row $k_1$ is $\le0$ (`Base.band_k1_nonpos`).
For $r\equiv-1$, rows $k_0$ and $k_1=qr-(pq-p+2)$ are never $>0$ and $<0$ together (`Base.band_neg`;
the table of binary entries is `b_small`, `b_q_add`, `b_qK0_add`, `b_two_q`, `b_two_q_three`, the case analysis on
$h=d+a$ is `band_neg_comb`). Closed forms used: $F_{K_0}$ and $F_q$ have four unit masses (`F_K0_eq`, `F_q_eq`), and
(4) for $\rho=\pm1$ picks four binary entries (`G_K0`, `G_K0_neg`, `G_q_neg`). Not yet Lean: the case $d=3$, $X\le2W$,
and the link from the corner arrangement of `loc_wrap` to these rows.

## The unit case

Here $d=1$ or $3$.

### The larger shifts

If $X>2W$ put $\Delta=X-W$ and return to $i=j=1$, now with $u=p-1$.
The $z=-1$ term is zero because $a_p=0$. For $1\le z\le p-1$ the
transformed column $x_z=W-z\Delta$ is negative and greater than
$-p(p-1)r>-m+(q+p-1)r+gW$. Thus $h_{1+z\ell}=0$ by the support in (2).
The only possible inward correction is $z=p-1$, since $h_2,\ldots,h_{p-1}=0$.
Its $Q$ value must be nonzero in both rows to repair $-3c$.
This contradicts the disjoint intervals (6).

### The smaller shifts

Now $X\le2W$, so $\Delta=X-W$ is a multiple of $n$, with $|\Delta|<W$.
It is nonzero since otherwise $m\mid\ell$ and $t\equiv-\delta\bmod m$
would imply $W\equiv1\bmod m$. Use $i=2,j=1,u=p-2$.
For $1\le z\le p-2$ the transformed column $x_z=W-z\Delta$ lies
strictly between $-(p-2)W$ and $(p-1)W$, and is $1\bmod n$.
A nonzero $h_{1+z\ell}$ would require $x_z=bW$ with $0\le b<p$,
hence $b=1$, impossible. For negative $z$ the normalized $j_z$ is negative.
Thus $U=-P_2$, $T=0$, and

$$
 V=Q_{1+(p-2)\ell}-Q_{1-\ell}.
$$

Indeed $z=-2$ has $a_p=0$, $z=-1$ has $h_1=-1$ and $z=p-2$ has $h_p=1$.

Choose two rows $k_A,k_B$ as follows, writing $k=Kr-v$.

| $\epsilon$ | $(K_A,v_A)$ | $(K_B,v_B)$ |
|---|---|---|
| $+1$ | $(q,w-1+n)$ | $(q,w-1+n-q)$ |
| $-1$ | $(2q,w-1+n-p+3)$ | $(q,w-1+n-p+3)$ |

All have $w<v\le2w$. For either row and $x\equiv1\bmod n$ with
$-(p-2)W<x<(p-1)W$, $x\ne W$, use the formula

$$
 \mathcal Q_k(x;\tau)=-F_I(x-v)-G_{K,L}(x-v),\quad
 I=\lfloor(x-v)/W\rfloor,\quad L=\lfloor(x+\tau-1)/W\rfloor. \tag{8}
$$

For negative $x$ both sides vanish by (6). For positive $x$ this follows
as in (3). Now $v\le2w$ and $g\max(w,W)<r$, so the only possible
additional lower-cut errors have binary index $b_d$ with $d\ge g-1$.
Their factors $\chi(x-v+\epsilon-d)$ are zero, since $x-v$ modulo $n$
is $1,q+1$ or $p-2$, respectively. The same derivation holds for $P_2$
with $x=2w$ and $W$ replaced by $w$, where $I=0,L=1$.
By (4) the two $P_2$ values are $-2,2$ for $\epsilon=1$ and $-2,-2$
for $\epsilon=-1$. Thus (1) forces $V=0$ in each row.

But for these two rows, independently of $\tau$,

$$
 \mathcal Q_{k_A}(x;\tau)+\epsilon\mathcal Q_{k_B}(x;\tau)
       =-[x>W]. \tag{9}
$$

For the positive sign the arguments of $F_I$ are $1,q+1$ and the cuts $I$
agree after clipping to $[-1,1]$, sufficient since both $F$ values
vanish from $1$ through $p-2$. Indeed $x\equiv1$ and $x-W\equiv0\bmod n$, so neither
threshold crosses between $v_B$ and $v_A$ (equality at $v_A$ is included).
The two $F$ values cancel. For the negative sign the arguments and cuts
coincide. In either case (4) leaves exactly the binary entry at index $1$
in the combined $-G$ expression, with value $-1$ when $L\ge1$.
Here $L\le p-2$, and $L\ge1$ precisely for $x>W$.

The two arguments $W+\Delta$ and $W-(p-2)\Delta$ lie on opposite sides of
$W$. Hence the two equalities $V=0$ contradict (9). This completes the unit case.

## Multiples of pq

Here $d=2$. Write $X=Rr+Y$, $0\le R<p$ by (7).
Denote the two cuts in (3) by $I_i=\lfloor(Y-v_i)/W\rfloor$ and
$L=\lfloor(Y+\tau-1)/W\rfloor$ as before. We will prove

$$
\begin{array}{c|c|c}
 \epsilon & R & \text{range of }Y\\ \hline
 +1 & 1 & W\le Y\le pW\\
 -1 & p-1 & (p+1)W\le Y\le(q+p+1)W .
\end{array} \tag{10}
$$

In the next tables a list such as $+a,-b$ means the
step function $[L\ge a]-[L\ge b]$. An empty list is zero. The tables
give $G$ itself, which is subtracted in (3). They follow by substituting
$y_i=-v_i+2-\epsilon R$ in (4), and retaining the indicated $b$ entries.
One explicit way to check the entries is to count $ip+jq$ and subtract
the count at the previous integer, using $j=0,1,2$ for indices below $3q$.
For higher indices use $b_{g-i}=b_i$.
The tail in (3) vanishes since $y_i+\epsilon$ is positive and
$y_i+\epsilon+C<n$.

At $R=0$ the first multiplier is $-1$ for $k_0$. Its $G$ is zero for
the negative sign or $+(q+2),-(2q-p+3)$ for the positive sign.
The changes of $F_I(q+2)$ at $0,1,q,q+2$ are $-1,1,1,-1$.
Hence (5) requires $I_0=0$, so $L\le1,I_1\le0$.
In the second row $y_1=p$ and both terms then vanish.

For $\epsilon=1$ the first-row table is

$$
\begin{array}{c|c|l}
 R&F_{K_0-1}(K_0+R)&G_{K_0,L}\\ \hline
 1&0& -1,+(K_0+1)\\
 2&0& +0,-K_0,-q,+(q+K_0)\\
 3\ldots p-2&0&\\
 p-1&-1&
\end{array}
$$

At $p-1$ the extra $F_I(q-p+3)$ is nonnegative (changes $+1,-1$
at $K_0,K_0+1$). At $2$ positivity requires $L\ge q$, when
the second row gives zero since $y_1=p-2$ and $I_1\ge q-1$.
At $1$ we need $L\ge1$. The second row has $y_1=p-1$ and value
$F_{I_1}(p-1)-F_L(p)$, zero if $L\ge p$. This proves (10) for this sign.

For $\epsilon=-1$ the first row gives

$$
\begin{array}{c|c|l}
 R&F_{K_0-1}(K_0+R)&G_{K_0,L}\\ \hline
 1\ldots p-4&0&\\
 p-3&0&+0,-q\\
 p-2&0&-1,+p\\
 p-1&-1&-(p+1),+(q+2)
\end{array}
$$

At $p-2$ we need $1\le L<p$. Formula (4) gives zero in the second row because
its multiplier vanishes and the first possible change in $G$ is at $p$.
At $p-1$ the second row has zero multiplier and $G$ starts with
$+(p+1)$, forcing $L\ge p+1$. In the first row $F_{I_0}(q+p+1)$
has changes $-1,1,-1,1$ at $p,p+1,q+2,q+p$.
Thus $L\ge q+p+1$ would make both first-row terms zero.
This proves (10).

### Moving one column to force a zero

Use $i=2,u=0$ and the following $j,k$, with the same rows as in (8).

$$
\begin{array}{c|c|c}
 \epsilon & j & k \\ \hline
 +1 & (p-2)r+1 & qr-(w-1+n-q)\\
 -1 & 1 & qr-(w-1+n-p+3)
\end{array}
$$

Here $h_j=-1$, $|P_2|=2$. The two transformed columns for $j-\ell,j-2\ell$
are respectively

$$
 x_1=(p-1)r+Y,\qquad x_2=R_2r+2Y-W,\qquad
 R_2=\begin{cases}p&\epsilon=1,\\ 2p-2&\epsilon=-1.\end{cases}
$$

Indeed $Wr\equiv r\bmod m$ and $-W\ell\equiv X-W\bmod m$.
Both remainders are in $[0,r)$ by (10), since $2(q+p+1)<g$.
Also $p\le R_2<q$.

We have $h_{j-2\ell}=0$ since $\chi(R_2)=0$. For the negative sign
$j-\ell<0$ as well. For the positive sign a nonzero $h_{j-\ell}$ would
require $Y=bW$ for $0\le b\le p$. But $Y\equiv1\bmod n$ gives $b=1$,
and then $\ell\equiv-r\bmod m$, so $\ell\ge m-r>j$. This too is impossible.

Equation (3) gives

$$
 Q_{j-\ell}=-\epsilon,\qquad Q_{j-2\ell}=0. \tag{11}
$$

Here are the details for the longer cuts $w<v\le2w$.
The multiplier $F_{q-1}(q+R)$ is $C_{q,+}(R)$ and vanishes at both
$p-1$ and $R_2$. The second column has $\chi(R_2)=0$.
In the first column for the positive sign $y=q+1$, $0\le L\le p$,
so $G_{q,L}=1$ by (4). For the negative sign $y=2p-2$ and
$p\le L\le q+p+1$, so $G_{q,L}=-b_p=-1$. There are no extra tail
terms in the negative case since $r-gW+(p+1)W>2w$.
For the positive case a missing binary index would have to be $g$ or
$g-1$ since $r>g\max(w,W)$ and $v\le 2w$. Its $\chi$ factor is zero
as $y=q+1$ for both columns. In all uses below the same reasoning applies
when $y=0$ or $p$ since $\epsilon=1$.

Consequently $T=0$ and $V=\epsilon$ since $a_e=1$, $h_1=-1$ and
$h_0=1$. This forces $|U|\le1$ by (1), whereas its term at zero has
magnitude two. For the negative sign, $j=1<\ell$, so there are no
other terms. This settles that sign.

### Ruling out distant terms for the positive sign

Assume henceforth $\epsilon=1$ and put $\Delta=Y-W$.
Then $0\le\Delta\le(p-1)W$, $\Delta\equiv0\bmod n$, and

$$
 -W\ell\equiv r+\Delta\pmod m.
$$

If $\Delta=0$ then $\ell\ge m-r>j$ and the same contradiction applies.
Otherwise $\ell\ge(m-r-\Delta)/W>(n-2)g$.
We can suppose $2e<r$. If $r\le 2e$, use the short-offset
argument with $u=r-e+1$ with $a_u=1$, $a_{u+e}=0$ and $\lfloor u/e\rfloor\le1$.

First we prove

$$
 r>g(W+\Delta). \tag{12}
$$

Take $k=qr-v$ with $v=w-1+n$, $i=2,u=0$, and $j=0$ or $p$.
We have $P_2=-2$ and $j<\ell$, so $T=0,|U|=2$.
Since $a_e=a_{2e}=1$, both columns must satisfy
$Q_{j-\ell}=Q_{j-2\ell}$. The transformed arguments are
$r+jW+\Delta$ and $2r+jW+2\Delta$.
The two first multipliers of (3) are $-1,0$, respectively.
For $j=0$ both $G$ values are $-1$ (the index $q$ is beyond both cuts).
If $\Delta\ge v$, the first $F_I(0)$ is $1$, a contradiction.
Thus $\Delta<v$. For $j=p$ both $G$ values are again $-1$.
Indeed $p\le L\le 3p-2<q+p$ and the only nonzero term so far is
$-b_p$. Hence $F_I(p)=0$ at $I=\lfloor(pW+\Delta-v)/W\rfloor<p$.
But $F_I(p)=-1$ for $1\le I<p$, so $v>(p-1)W+\Delta$.
As $n-1<W$, this gives $w>W+\Delta$, proving (12).

We now need three nonzero entries of $H$.

1. The column $j=(p-2)r+1$ in (11) needs a correction in $U$.
   Therefore $h_{(p-2)r+1-z_1\ell}\ne0$ for some $z_1\ge1$.
2. The column $j=(p-2)r$ with $k=qr-(w-1+n)$ needs one as well.
   Its two transformed arguments are $(p-1)r+\Delta$ and $pr+2\Delta$.
   As before, both $h$ entries vanish. In the first one $\Delta=bW$
   would force $b=0$ modulo $n$ and $0<b<p$, impossible.
   The $Q$ values are $1,0$ since $y=0$, $G_{q,L}(0)=-1$ in the first,
   and the second has $\chi(p)=0$. Thus $T=0$, $|V|=1$ and
   $|h_jP_2|=2$. We need $h_{(p-2)r-z_0\ell}\ne0$ for some $z_0\ge1$.
3. Return to $i=j=1,k=k_1=r-v_1$ and $u=r-e+1$. The term at zero
   has $U+V-T=-3$, and $a_{u+e}=0$. We claim
   $h_{1+z_+\ell}\ne0$ for some $z_+\ge1$. Otherwise every positive
   shift contributes zero to $U,T$. For $V$ the only possible positive
   shifts have $p-1\le z\le g-1$, since $1+z\le1+\lfloor u/e\rfloor<r$.
   Their transformed arguments are $x=W-z(r+\Delta)$.
   By (12), $x> -gr+gW$ and $k_1+x<0$. Thus (6) gives zero for
   each of these $Q$ entries. This would leave (1) violated.

By the support of $H$ these three requirements give

$$
 z_0\ell=A r-\beta,\quad z_1\ell=A' r+1-\beta',\quad
 z_+\ell=B r+\beta''-1,
$$

where $1\le A,A'\le p-2$, $1\le B\le p+q-1$,
$0\le\beta,\beta',\beta''\le g$ and $b_{\beta}b_{\beta'}b_{\beta''}\ne0$.
We have $\beta>0$. Indeed $\ell$ is nonzero modulo $r$ by $0<\Delta<r$,
and $0<z_0<r$.

Eliminating $r$ in the first and third equations shows
$\ell\mid A(\beta''-1)+B\beta$. Its absolute value is at most
$(2p+q-3)g<\ell$, so $\beta''=0$ and $A=B\beta$.
The same argument with the second and third equations gives
$A'=B(\beta'-1)$. Therefore $2\le\beta'\le p-1$. Every binary coefficient
in that interval is zero, the required contradiction.

This completes the step-one argument. Run
`python3 check_step_one.py` with Python 3.10 or newer.
The [checker](check_step_one.py) evaluates (2) at the critical cuts.
For localization it sums intervals on which each term is constant at
fixed residue modulo $n$, splitting at every ternary row boundary.
It also checks (9), (11) and the low-column comparisons for (12).
These finite checks support the computations. The general argument
is the proof above and remains subject to review.

## A further reduction for one flat and one height-two parent

**Draft for independent review.** This deduction uses the column values of
[Theorem 4A.6h](README.md) and the elementary two-block support argument above.
It is independent of the localization calculations (3)–(12).
The separate Lean work in [PR #128](https://github.com/jorisesch/math/pull/128)
covers the absence of any admissible shift in (13). The extra step here
is to exclude a lone correction coming from the second alternative of (13)
when the first alternative never holds.

Retain $5\le p$, the hypotheses on $q,r$, and $2DE<s<t$. This time exactly
one of $w,W$ is $1$. The other is at least $2$, is $1\bmod pq$, and
satisfies $g\max(w,W)<r$. Keep the opposite signs
$sw\equiv\sigma,\ tW\equiv-\sigma\bmod m$. Suppose a primitive relation
has the form

$$
 \ell s-dt=\delta,\qquad 1\le d\le p,\qquad
 \gcd(\ell,d)=1,\qquad 1\le e=|\delta|\le D .
$$

Here $d$ is the step, unrelated to the temporary residue label in (5)–(7).
By Theorem 4A.6h, flatness already forces a relation of this kind.
Divide out a common divisor if needed. We have $d\le\ell$ since $s<t$
and $D<s$.

**Claim.** Flatness requires
$$
 d\mid(p-1)\quad\text{or}\quad d=p .
$$
In addition, when $2\le d$, $p<\ell$ and $p\le e$, it requires
$q\mid(\ell+d)$.

For example, when $p=11$ the remaining candidates are $1,2,5,10,11$.
The condition is necessary and says nothing about existence in these steps.

**Proof.** Use the normalized columns $i=j=p$ and the row of 4A.6h.
With $v=\max(w,W)$, this row is $pr-pv+1$ for $r\equiv1\bmod n$
and $qr-pv+p-1$ for $r\equiv-1\bmod n$. Its values are
$c=0$, $h_p=1$ and $\{P_p,Q_p\}=\{-1,-2\}$.
The row values alone are used here, so there is no spacing hypothesis.
For $0\le u<e$ the main contribution to $U+V-T$ is $-3a_u$.

The shifted columns in (1) are now $p+zd,p+z\ell$, with the same
coefficient weight $a_{u-ze}$. Indeed if the shifts of the actual
indices are $a,b$, the corner calculation gives $|at+bs|\le D$
and $|a|\le E$. Consequently
$$
 |(a\ell+bd)s|\le dD+Ee\le 2DE<s .
$$
Primitivity makes $(a,b)=\sigma z(d,-\ell)$. As $u<e$, only $z=-h$
with $h\ge1$ can correct the main term. Such a correction requires

$$
 hd\in\{p-1,p\}\quad\text{or}\quad h\ell\in\{p-1,p\}. \tag{13}
$$

Indeed both factors $h_{p-hd}$ and $h_{p-h\ell}$ otherwise vanish,
by the initial gap in $\Phi_{pq}$ and the zero extension on negative indices.

We record a consequence if just **one** positive integer $h$ meets (13).
Put $L=he$. Flatness implies
$$
 a_u\ne0\ \Longrightarrow\ a_{L+u}\ne0\qquad(0\le u<e), \tag{14}
$$
since losing that correction violates (1). In particular $L\le D$.
In fact $L<r$. To see this, suppose $r\le L$.
As $h\le p$, we have $e\ge r/p>n+C$, where $C=p+q-1$.
The last inequality follows from $r>g(n+1)$ and $g>2p$.
If $(g-2)r\le L$, then $e\ge(g-2)r/p>3r+n$ since $g>4p+2$.
Choose $u$ in the first $n$ places of row $3$ with $a_u\ne0$, as in
the two-block argument above. Then $L+u>D$.
Otherwise take the offsets $[0,p-1]\cup[q,q+p-1]$, adding $n$ to both
blocks if $L,\ldots,L+C$ cross a row boundary. All are below $e$.
Their translates by $L$ lie in one row numbered $1$ through $g-2$,
which cannot accommodate both runs. This proves $L<r$.

Now suppose $d$ divides neither $p-1$ nor $p$. Then $d\ge2$ and
the first alternative of (13) never holds. The other alternative has
at most one solution because $\ell\ge2$ cannot divide consecutive integers.
It must have a solution by $u=0$. For this $h$, we have $2\le hd\le p-2$.
Since $\delta\equiv\sigma(\ell+d)\bmod n$,

$$
 L\equiv\pm h(\ell+d)\pmod n,\qquad
 p<h(\ell+d)\le 2p-2<q .
$$

Both residues lie outside the support of $\chi$. As $L<r$, this contradicts
$a_L\ne0$ from (14). The first claim follows because $p$ is prime.

Finally suppose $2\le d$, $p<\ell$ and $p\le e$. Only the first
alternative of (13) can hold, at exactly one $h$. We have $L<r$ as before.
If $r\le L+p-1$, then $e\ge(r-p+1)/p>n+C$ and adding $n$ to both
blocks in (14) puts the translates in row $1$, again impossible.
Thus $L+p-1<r$. Taking $u=0,\ldots,p-1$ in (14) forces a complete band
of $\chi$, so $L\equiv0$ or $q\bmod n$. In particular $q\mid he$.
Since $h\le p<q$, this gives $q\mid e$ and hence $q\mid(\ell+d)$.
This proves the second claim.
