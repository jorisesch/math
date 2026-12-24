# A4 outside the interval: fractions, a count for pairs, and a one-index position

This note continues [flat-parents-a4.md](flat-parents-a4.md) and answers the brief
"Agent 3 — A4 beyond the known inverse residues" (24 December 2026). It was written by a
Claude thread. Everything here is **paper** with one reader (the writer), so it is a
**draft for review**; nothing is in Lean. The script [check_fraction.py](check_fraction.py)
tests the statements against the definition of the coefficient; it is not part of any proof.

## Result

Notation as in [flat-parents-a4.md](flat-parents-a4.md): $m=pqr$, $g=(p-1)(q-1)$,
$D=g(r-1)$, $E=m-D$, $s\equiv x$, $t\equiv y \pmod m$ with $x,y=\pm1$, $\delta=xy$,
$0<U<s$ with $Ut\equiv\delta\pmod s$, $V=(Ut-\delta)/s$, $\lambda=xU\bmod m$,
$\theta=U/s$. The interval is $3-p,\dots,p-1$ modulo $m$.

1. **Theorem 5 (a second term at $e_1\ge2$).** If $\lambda\equiv-\kappa/e_1\pmod m$ in
   lowest terms, and $k=\kappa+\lfloor e_1\theta\rfloor$ satisfies $1\le k$ and
   $(k+e_1+\{e_1\theta\})(E+p-1)\le m$, an explicit coefficient of $\Phi_{mst}$ equals $2xy$.
   The two terms sit at $e=0$ and $e=e_1$. For $e_1=1$ this is Theorem 1(A).
2. **Corollary 6.** The residues $-\kappa/e_1$ and $2+\kappa/e_1$ with $1\le\kappa$,
   $\gcd(\kappa,e_1)=1$ and $(\kappa+2e_1)(E+p-1)\le m$ are settled at every angle and for
   both orders of $s,t$. For $2\le e_1$ they lie outside the interval. There are about
   $p^2/4$ such pairs $(\kappa,e_1)$ at most, and their number does not grow with $r$.
3. **Proposition 7 (a count, the obstruction).** Assume $g<r$. If the sum for a coefficient
   of degree below $(L+1)st$ has two nonzero terms with different $e$, then $U$ lies in a
   set of at most $n_1n_2\lceil s/m\rceil$ values, where $n_1,n_2$ depend only on $p,q,L$.
   So no rule that pairs two different indices $e$ at bounded level $L$ can settle more than
   $2n_1n_2$ residues at every angle, however large $r$ is. This holds for every $e_1$ and
   every translated starting position, not only for the constructions tried so far.
4. **Theorem 8 (a one-index position).** Assume $q\equiv-1\pmod p$ (forced by two flat
   parents). At the degree $N_0=B+It+Js+(p-1)st$ with $I,J\in\{q-p+1,\ E-(q-p+1)\}$ the
   terms with $e=0$ alone sum to $2xy$, for **every** $\lambda$ and every angle. Every other
   term vanishes unless $U$ lies in an explicit set $\mathfrak E$ given by congruences, with
   $|\mathfrak E|\le\tfrac12p(p+1)\sigma^2\lceil s/m\rceil$; for $g<r$ this is a share below
   $16p^2(p+1)q/r$ of all $U$. So for fixed $p,q$ the coefficient at $N_0$ is $2xy$ for all
   but a share $O(1/r)$ of the pairs, with no condition on $\lambda$.
5. **Not done.** The pairs with $U\in\mathfrak E$ are not settled, and for small $r$ (such as
   $r=2pq\pm1$) the bound on $\mathfrak E$ says nothing. A4 remains open. The last
   section states what is left.

## Setting and facts used

$5\le p<q<r$ are primes, $s\ne t$ primes not dividing $m$, and no order of $s,t$ is
assumed. $A=\Phi_m=\sum a_eX^e$, $H=(1-X^m)/A=\sum h_iX^i$, $\tilde h$ is the extension of
$h$ with period $m$, and $S$ is the set of $0\le i\le E$ with $h_i\ne0$, $\sigma=|S|$.
(F1) and (F2) are the facts of [flat-parents-a4.md](flat-parents-a4.md):

- (F1) $a_i=1$ for $0\le i\le p-1$; $h_0=h_p=1$, $h_1=-1$, $h_i=0$ for $2\le i\le p-1$;
  $\tilde h(E-i)=-\tilde h(i)$; $\tilde h(i)=0$ when the least residue of $i$ exceeds $E$.
- (F2) If $g<r$: $h_{Rr+i}=\chi(R)\,b_i$ for $0\le i\le g$ and $h$ vanishes elsewhere, with
  $b_i=[X^i]\Phi_{pq}$, $\chi(R)=1$ for $0\le R\le p-1$, $\chi(R)=-1$ for $q\le R\le q+p-1$,
  $\chi(R)=0$ otherwise.
- (F3) $h_i=b_i$ for $0\le i<r$, because $1/\Phi_{pqr}(X)=\Phi_{pq}(X)/\Phi_{pq}(X^r)$. For
  $0\le i\le g$, $b_i=\mathcal B(i)-\mathcal B(i-1)$ with $\mathcal B$ the indicator of
  $p\mathbb N+q\mathbb N$.

**The sum.** Put $B=D(1-\delta)/2$. For integers $I,J,K$ and $N=B+It+Js+Kst$,

$$
[X^N]\Phi_{mst}=\sum a_e\,a_c\,\tilde h(P)\,\tilde h(Q),\qquad
P=I-eU+zs,\quad Q=J+eV+(K-c-z)t, \tag{S}
$$

over $0\le e,c\le D$ and integers $z$ with $0\le P$, $0\le Q$. Here $B+\delta e$ is the
exponent taken from $A(X)$, $cst$ the one from $A(X^{st})$, and $Pt$, $Qs$ those from
$1/A(X^t)$, $1/A(X^s)$; the sum is exact by $Ut-Vs=\delta$ and coprimality. Always
$(c+\lfloor P/s\rfloor)\,st\le N$. By parity $2m-1\le\min(s,t)$, hence $2(E+1)<\min(s,t)$
and $D+E(s+t)\le st$.

## Theorem 5: a second term at $e_1$

Let $1\le e_1$ be an integer and put

$$
z_1=\Big\lfloor\frac{e_1U}{s}\Big\rfloor,\qquad U_1=e_1U-z_1s,\qquad V_1=e_1V-z_1t,
\qquad\theta_1=\frac{U_1}{s},
$$

so $0<U_1<s$, $U_1t-V_1s=e_1\delta$ and $0<V_1<t$. Let $k$ be the integer with
$1\le k\le m$ and $xU_1\equiv-k\pmod m$, and put $\kappa=k-z_1$. Then
$e_1\lambda\equiv-\kappa\pmod m$ and $V_1\equiv-(k+e_1)y\pmod m$. Let $\beta=1$ if $y=1$
and $t-V_1=k+e_1+1$, and $\beta=0$ otherwise, and put

$$
K=p-2-e_1-\beta,\qquad b=k+e_1+1+\beta,\qquad
I=\begin{cases}U_1+E&x=1,\\ U_1&x=-1,\end{cases}\qquad
J=\begin{cases}b&y=1,\\ E-b&y=-1.\end{cases}
$$

**Theorem 5.** Suppose $\gcd(e_1,\kappa)=1$ and

$$
(k+e_1+\theta_1)\,(E+p-1)\le m. \tag{1}
$$

Then $[X^N]\Phi_{mst}=2xy$ for $N=B+It+Js+Kst$. The only nonzero terms of (S) are
$(e,c,z)=(0,0,k-1)$ and $(e_1,\ p-2-e_1,\ z_1)$.

For $e_1=1$ we have $z_1=0$, $U_1=U$, $k=\kappa$, and this is Theorem 1(A) of
[flat-parents-a4.md](flat-parents-a4.md), which is §4.3 of the plan with a slightly wider
range. If $\gcd(e_1,\kappa)=d>1$, replace $e_1$ by $e_1/d$.

### Proof

**Sizes.** Since $(p+q-1)r<E+p-1$, condition (1) gives $k+e_1+\theta_1<pq/(p+q-1)<p$, so

$$
k+e_1\le p-1,\qquad e_1\le p-2,\qquad k\le p-2 .
$$

If $\beta=1$ then $\theta_1=V_1/t+e_1\delta/(st)$ exceeds $1-(p+2)/t$, and (1) gives
$(k+e_1+1)(E+p-1)<m+(p+2)(E+p-1)/t<m+p+2$. But $p(E+p-1)-m$ exceeds $p(p-1)r$, so
$k+e_1+1\le p-1$. In both cases

$$
k+e_1+\beta\le p-1,\qquad\text{that is}\qquad k-1\le K . \tag{2}
$$

Also $0\le J\le E$ and $0<I<s+E$.

**Step 0, the window.** From $N<(K+2)st$ we get $c\le K+1\le p-2$. Put $c'=p-1-c$, so
$1\le c'\le p-1$. For every term of (S), $0\le P$ and $I\le U_1+E$ give
$e\theta-\theta_1-\tfrac12<z$, and $0\le Q$ with $(J+eV)/t=e\theta+(J-e\delta/s)/t$ gives
$z<e\theta+K-c+\tfrac12$.

**Step 1, normal form.** Let $i\equiv k+e\lambda-z$ and $j\equiv i+c'-e \pmod m$. Modulo
$m$, $P$ is $E-i$ for $x=1$ and $i$ for $x=-1$, and $Q$ is $j$ for $y=1$ and $E-j$ for
$y=-1$. (For example $x=1$: $P\equiv-k+E-e\lambda+z$. For $y=1$:
$Q\equiv b+e(\lambda-1)+K-c-z=k+p-1-c+e\lambda-e-z$.) By (F1) the product
$\tilde h(P)\tilde h(Q)$ equals $-xy\,\tilde h(i)\tilde h(j)$ in all four cases.

Let $\bar\imath,\bar\jmath$ be the least residues of $i,j$. In a nonzero term both are at
most $E$, and $e-c'-(\bar\imath-\bar\jmath)$ is a multiple of $m$ between $-(E+p-1)$ and
$m-1$, so

$$
e=c'+\bar\imath-\bar\jmath\le E+p-1-c . \tag{3}
$$

**Step 2, only multiples of $e_1$.** Put $M=e_1(k-z)-\kappa e$. Then
$M\equiv e_1\bar\imath\pmod m$, because $e_1\lambda\equiv-\kappa$. Multiply the window of
Step 0 by $e_1$ and use $e_1\theta=z_1+\theta_1$ and $\kappa+z_1=k$:

$$
e_1k-(k+\theta_1)e-e_1\big(K-c+\tfrac12\big)<M<e_1k-(k+\theta_1)e+e_1\big(\theta_1+\tfrac12\big).
$$

The right side is below $e_1(k+\tfrac32)<m$. On the left use (3) and
$K+\tfrac12-k<p-1$:

$$
M>-(k+\theta_1)(E+p-1)-e_1(p-1)\ \ge\ -m+e_1E
$$

by (1). Since $0\le e_1\bar\imath\le e_1E$, the multiple $e_1\bar\imath-M$ of $m$ lies
strictly between $-m$ and $m$. Hence $M=e_1\bar\imath$. So $e_1$ divides $\kappa e$, and
$e_1$ divides $e$. Write $e=ne_1$ and $z'=z-nz_1$. Then

$$
\bar\imath=k-kn-z',\qquad P=I-nU_1+z's,\qquad Q=J+nV_1+(K-c-z')t,
$$

and $\bar\jmath$ is the least residue of $\bar\imath+c'-ne_1$. These are the formulas of
§4.3 with $(U,V)$ replaced by $(U_1,V_1)$, with the second index moving by $e_1$ per step.

**Step 3, the terms.**

- $n=0$. Here $-1\le z'\le K-c$ (as $I<2s$ and $J<t$), and $\bar\imath=k-z'$ lies
  between $0$ and $k+1\le p-1$, so by (F1) $\bar\imath\in\{0,1\}$. If $z'=k$ then
  $\bar\jmath=c'$ is nonzero only for $c'=1$, $c=p-2$, against $1\le z'\le K-c$. If
  $z'=k-1$ then $\bar\jmath=1+c'$ is nonzero only for $c'=p-1$, $c=0$; this term is
  admissible by (2). It is $(0,0,k-1)$ with $(\bar\imath,\bar\jmath)=(1,p)$.
- $n=1$. Here $0\le z'$ since $I-U_1\in\{E,0\}$, and $z'\le K-c+\beta$: the floor of
  $(J+V_1)/t$ is $\beta$, because $t-V_1\equiv(k+e_1+1)y\pmod m$, $0<t-V_1$, and
  $J=k+e_1+1+\beta$ for $y=1$, $J\le E<m-k-e_1-1$ for $y=-1$. Now $\bar\imath=-z'$ forces
  $z'=0$, and $c'-e_1\le p-2$ must be $0$ or $1$ by (F1) (a negative value has its
  least residue above $E$). As $0\le K-c+\beta$ means
  $c\le p-2-e_1$, only $c'=e_1+1$ remains. This is $(e_1,\ p-2-e_1,\ z_1)$ with
  $(\bar\imath,\bar\jmath)=(0,1)$.
- $2\le n$. Here $0\le z'$, since $(n-1)U_1-E\le z's$ and $2E<s$. Then
  $\bar\imath=-(n-1)k-z'<0$, which is impossible.

The weights are $a_0a_0=1$ and $a_{e_1}a_{p-2-e_1}=1$ by (F1), and
$-xy\,h_1h_p=xy$, $-xy\,h_0h_1=xy$. The sum is $2xy$. $\qquad\blacksquare$

### Corollary 6 (the residues reached)

Let $\lambda\equiv-\kappa/e_1\pmod m$ with $1\le e_1$, $\kappa$ an integer and
$\gcd(\kappa,e_1)=1$. Put $\omega=\theta+\kappa/e_1$. Then $k+\theta_1=e_1\omega$, so
Theorem 5 applies exactly when

$$
\frac1{e_1}\le\omega\qquad\text{and}\qquad e_1(1+\omega)(E+p-1)\le m. \tag{4}
$$

(a) **Every angle.** If $1\le\kappa$ and $(\kappa+2e_1)(E+p-1)\le m$, then (4) holds for
every $0<\theta<1$. By the swap of $s$ and $t$ (§4.3: $\lambda\mapsto2-\lambda$,
$\theta\mapsto(t-V)/t$) the residue $2+\kappa/e_1$ is settled as well. So A4 holds, for both
orders of $s,t$ and all four sign pairs, for

$$
\lambda\equiv-\frac\kappa{e_1}\quad\text{and}\quad\lambda\equiv2+\frac\kappa{e_1}\pmod m,
\qquad\gcd(\kappa,e_1)=1,\quad(\kappa+2e_1)(E+p-1)\le m .
$$

(b) **Outside the interval.** For $2\le e_1$ these residues are not in $3-p,\dots,p-1$: if
$-\kappa\equiv je_1\pmod m$ with $|j|\le p-1$, then $-\kappa=je_1$ as integers (both sides
are below $p^2$ in absolute value), against $\gcd(\kappa,e_1)=1$. The same argument applies
to $2+\kappa/e_1$. Different pairs $(\kappa,e_1)$ give different residues.

(c) **How many.** With $M_0=\lfloor m/(E+p-1)\rfloor\le p-1$ the pairs are those with
$\kappa+2e_1\le M_0$. For $(p-1)^2\le q$ and large $r$, $M_0=p-1$. The number of pairs is at
most $M_0^2/4$ and **does not grow with $r$**.

(d) **Part of the angles.** For $2-e_1\le\kappa\le-1$, that is for
$\lambda\equiv|\kappa|/e_1$ strictly between $0$ and $1$, (4) holds for the angles with
$(|\kappa|+1)/e_1\le\theta$ and $e_1(1+\omega)(E+p-1)\le m$.

I expect that for large $r$ the diagonal positions of Theorem 1(B) can be used with
$(U_1,V_1)$ in the same way, replacing (1) by conditions on the angle and reaching every
$k+e_1\le p-1$. I have not checked this.

## Proposition 7: what a pair of two indices can reach

The brief asks for a rule that covers unboundedly many residues as $r$ grows. The next
count shows that no pairing of two different indices $e$ at bounded level can do that. It
covers every choice of $e_1$ and of translated starting positions.

Assume $g<r$. For $N\ge0$ put $L=\lfloor N/(st)\rfloor$, the level. In (S) write
$e'=B+\delta e$ for the exponent taken from $A(X)$.

**Proposition 7.** Suppose the sum (S) for $[X^N]\Phi_{mst}$ contains two nonzero terms
with different $e$. Then there is an integer $1\le\varepsilon\le D$ with

$$
\varepsilon\equiv dr+u,\quad |d|\le2(p+q-1),\ |u|\le2g+L,
\qquad
x\,(\varepsilon U\bmod s)\equiv d'r+u',\quad |d'|\le p+q-1,\ |u'|\le g+L+1 ,
$$

both modulo $m$. Consequently the set $\mathcal P_L$ of $U\in[1,s-1]$ for which some
degree $N<(L+1)st$ has two nonzero terms with different $e$ satisfies

$$
|\mathcal P_L|\le n_1n_2\Big\lceil\frac sm\Big\rceil,\qquad
n_1=(4(p+q)-3)(4g+2L+1),\quad n_2=(2(p+q)-1)(2g+2L+3),
$$

and at most $2n_1n_2$ residues $\lambda$ have all their $U$ in $\mathcal P_L$.

*Proof.* Let the terms be $(e_a,c_a,P_a,Q_a)$ and $(e_b,c_b,P_b,Q_b)$, ordered so that
$\varepsilon=e_b-e_a\ge1$, and write $\Delta$ for the second minus the first. Both represent $N$, so
$\delta\varepsilon+\Delta c\,st+\Delta P\,t+\Delta Q\,s=0$. With $\delta=Ut-Vs$ this
reads $(\Delta P+\varepsilon U)t+(\Delta Q-\varepsilon V)s+\Delta c\,st=0$, so

$$
\Delta P=-\varepsilon U+\zeta s,\qquad\Delta Q=\varepsilon V-(\Delta c+\zeta)t
$$

for an integer $\zeta$. Modulo $m$: $x\Delta P\equiv-\varepsilon\lambda+\zeta$ and
$y\Delta Q\equiv\varepsilon(\lambda-1)-\Delta c-\zeta$, and the sum of the two is
$-\varepsilon-\Delta c$. Since $c\le L$ and $0\le P<(L+1)s$, we have $|\Delta c|\le L$,
and with $U_\varepsilon=\varepsilon U\bmod s$ we get $\Delta P=-U_\varepsilon+\zeta's$ with
$-L\le\zeta'\le L+1$, so $x\Delta P\equiv-xU_\varepsilon+\zeta'$. All of $P_a,P_b,Q_a,Q_b$
are in $S$ modulo $m$, and by (F2) a difference of two points of $S$ is $dr+u$ with
$|d|\le p+q-1$ and $|u|\le g$. This gives both congruences.

For the count: $\varepsilon$ is one of at most $n_1$ integers. For each of them
$U\mapsto\varepsilon U\bmod s$ is a bijection of $[1,s-1]$, because $\varepsilon\le D<s$,
and at most $n_2\lceil s/m\rceil$ of the values in $[1,s-1]$ have a residue of the required
form. A residue $\lambda$ has at least $\lfloor(s-1)/m\rfloor\ge1$ values of $U$, and
$\lceil s/m\rceil\le2\lfloor(s-1)/m\rfloor$. $\qquad\blacksquare$

**What this means.** Each term of (S) is $0$ or $\pm1$ when $\Phi_m$ is flat and $g<r$, so
a coefficient of absolute value $2$ needs two nonzero terms. If they have different $e$,
then $U\in\mathcal P_L$. The constructions of §§4.2–4.7, Theorem 1 and Theorem 5 are of
this kind with $L\le p-2$. For fixed $p,q,L$ the share of $\mathcal P_L$ among all $U$ is at
most $2n_1n_2/m$, which goes to zero as $r$ grows, and the number of residues settled at
every angle stays below $2n_1n_2$. So a second term at $e_1\ge2$ enlarges the list of
residues (Corollary 6) but cannot make it grow with $r$. Growth with $r$ needs one of two
things: a level $L$ that grows (then the weights $a_c$ with $p\le c$ and windows of width
$L$ enter), or a witness whose nonzero terms all have **the same** $e$. The second exists.

## Theorem 8: a one-index position

Assume $q\equiv-1\pmod p$. (Two flat parents on the slice force this; no condition on
$r$ is used.) Put

$$
I_0=q-p+1,\qquad K=p-1,\qquad
I=\begin{cases}I_0&x=1,\\ E-I_0&x=-1,\end{cases}\qquad
J=\begin{cases}I_0&y=1,\\ E-I_0&y=-1,\end{cases}
$$

and $N_0=B+It+Js+(p-1)st$. For $u\in S$ write $u^x=u$ if $x=1$ and $u^x=E-u$ if $x=-1$.
Let $\mathfrak E$ be the set of $U\in[1,s-1]$ for which there are $0\le c\le p-1$,
$u,v\in S$ and $0\le\zeta\le p-1-c$ such that the integer $e$ with

$$
1\le e\le D,\qquad e\equiv2q-p+1-c-u-v\pmod m \tag{5}
$$

exists, $a_e\ne0$, and

$$
(I-eU)\bmod s\ \equiv\ u^x-x\zeta\pmod m. \tag{6}
$$

**Theorem 8.**
(a) For every $U$, the terms of (S) at $N_0$ with $e=0$ sum to $2xy$.
(b) If $U\notin\mathfrak E$, then $[X^{N_0}]\Phi_{mst}=2xy$.
(c) $|\mathfrak E|\le\tfrac12p(p+1)\,\sigma^2\lceil s/m\rceil$. If $g<r$ then
$\sigma<4pq$, and fewer than $16p^2(p+1)q/r$ of the $U\in[1,s-1]$ lie in $\mathfrak E$.

The position, the value $2xy$ and the set $\mathfrak E$ do not depend on $\lambda$. So (b)
is one argument for all inverse residues, inside and outside the interval.

### Proof

**The pattern.** By (F3), for $0\le z\le p-1$ the number $\beta_z=h_{I_0+z}$ equals
$\mathcal B(I_0+z)-\mathcal B(I_0+z-1)$, and below $q$ the set $p\mathbb N+q\mathbb N$
consists of the multiples of $p$. Now $I_0=q+1-p$ is a multiple of $p$, and $I_0+z$ for
$1\le z\le p-2$ is not, and $q-1\equiv-2\pmod p$. Hence

$$
\beta_0=1,\qquad\beta_1=-1,\qquad\beta_z=0\ (2\le z\le p-2),\qquad\beta_{p-1}=1 .
$$

**(a).** Since $B+It+Js\le D+E(s+t)\le st$ we have $N_0<p\,st$, so $c\le p-1$ in every term
and $a_c=1$ by (F1). For $e=0$: $P=I+zs$ with $0\le I\le E<s$ forces $0\le z$, and
$Q=J+wt$ with $w=K-c-z$ and $0\le J\le E<t$ forces $0\le w$. So $(z,w)$ runs over the pairs
of nonnegative integers with $z+w\le p-1$, and $c=p-1-z-w$. Modulo $m$, $P\equiv I+xz$, so
$\tilde h(P)=\beta_z$ for $x=1$ and $\tilde h(P)=\tilde h(E-I_0-z)=-\beta_z$ for $x=-1$;
that is $\tilde h(P)=x\beta_z$, and likewise $\tilde h(Q)=y\beta_w$. The sum is

$$
xy\sum_{z+w\le p-1}\beta_z\beta_w
=xy\,\big(\beta_0^2+2\beta_0\beta_1+\beta_1^2+2\beta_0\beta_{p-1}\big)=2xy,
$$

because the pairs $(1,p-1)$, $(p-1,1)$ and $(p-1,p-1)$ have $z+w\ge p$ and are cut off by
the window. (Without the cut the sum would be $(\beta_0+\beta_1+\beta_{p-1})^2=1$.)

**(b).** Take a nonzero term with $1\le e$. Let $i\equiv I_0+z-e\lambda$ and
$j\equiv I_0+K-c-z+e(\lambda-1)\pmod m$. As in Step 1 of Theorem 5, $P$ is $i$ or $E-i$
and $Q$ is $j$ or $E-j$ modulo $m$, according to $x$ and $y$. So the least residues $u,v$
of $i,j$ lie in $S$, and $u+v\equiv2I_0+K-c-e$, which is (5). The integer $e$ is determined
by $(c,u,v)$, since $D<m$, and $a_e\ne0$. Next, $P\equiv I-eU\pmod s$ and $0\le P$, so
$P=\rho+\zeta s$ with $\rho=(I-eU)\bmod s$ and $0\le\zeta$; and $(c+\zeta)st\le N_0<p\,st$
gives $\zeta\le p-1-c$. Modulo $m$, $P\equiv u^x$ and $P\equiv\rho+x\zeta$. This is (6). So
$U\in\mathfrak E$. If $U\notin\mathfrak E$, only the terms with $e=0$ remain, and (a)
gives the value.

**(c).** There are at most $\sigma^2$ pairs $(u,v)$, and for each $c$ at most $p-c$ values
of $\zeta$; summing over $c$ gives $\tfrac12p(p+1)\sigma^2$ tuples. For a fixed tuple, $e$
is fixed and $U\mapsto(I-eU)\bmod s$ is a bijection of the residues modulo $s$, because
$1\le e\le D<s$. At most $\lceil s/m\rceil$ values in $[0,s-1]$ have the residue required
by (6). This gives the bound. If $g<r$, then $\sigma=2p\nu$ by (F2), where $\nu$ is the
number of nonzero coefficients of $\Phi_{pq}$. For $q=ap-1$ these are $+1$ at $jq+lp$
($0\le j\le p-2$, $0\le l\le a-1$) and $-1$ at $1+lp$ ($0\le l\le q-1-a$), so
$\nu=2q+1-2a<2q$. Finally $\lceil s/m\rceil\le2(s-1)/m$ because $m+1\le s$, and
$p(p+1)\sigma^2/m<16p^2(p+1)q/r$. $\qquad\blacksquare$

### Remarks

**Translated positions.** Assume $g<r$ and let $R,R'$ be block numbers with
$\chi(R)\chi(R')\ne0$. Replace $I_0$ by $I_0+Rr$ in $I$ and by $I_0+R'r$ in $J$. By (F2)
the pattern becomes $\chi(R)\beta_z$ and $\chi(R')\beta_w$, the indices stay at most $E$,
and the proof above gives: the terms with $e=0$ sum to $2xy\,\chi(R)\chi(R')$, and the
exceptional set is defined by (5) with $(R+R')r$ added to the right side and by (6) with
the new $I$. The bound of (c) is the same. This gives $(2p)^2$ positions with different
exceptional sets.

**Why this escapes Proposition 7.** All nonzero terms at $N_0$ have $e=0$ when
$U\notin\mathfrak E$. The value $2$ comes from the window $z+w\le p-1$ cutting the product
of two copies of the pattern $(1,-1,0,\dots,0,1)$. In the language of the polynomial
$F=\Phi_{mst}/\Phi_m=\Phi_m(X^{st})/(\Phi_m(X^s)\Phi_m(X^t))$: part (a) says that $F$ has
the coefficient $2xy$ at $It+Js+(p-1)st$ for every pair $(s,t)$ on the slice, and (b) says
that multiplying by $\Phi_m$ does not disturb it unless $U\in\mathfrak E$.

**The bound is crude.** It counts every pair $(u,v)$ and ignores that $Q$ must also be
nonnegative and that $a_e$ must be nonzero. In the tests below the share of pairs whose
coefficient at $N_0$ differs from $2xy$ is about $65/r$ for $(p,q)=(5,19)$, against the
bound $45600/r$.

## What remains

1. **The exceptional $U$ of Theorem 8.** A4 on the slice would follow from: *for every $U$
   some position (a translate, or another one-index position) is free of interference, or
   interferes without bringing the coefficient back into $\{-1,0,1\}$.* I have no proof.
   A single position cannot be expected to do this for every angle of a given $\lambda$:
   for the terms with $e$ near $D$ (those with $u+v\ge E+2q-p+1-c$ in (5)) condition (6)
   depends on $\lfloor e\theta\rfloor$, which changes with the angle. Choosing the position
   to avoid these terms brings in the pairs with small $u+v$ instead. (This is a heuristic,
   not a proved statement.) **Evidence only:** on the bases $(5,19,191)$ and $(7,13,181)$,
   which have the smallest $r$ allowed by two flat parents and include the base where
   Theorem 1 fails at large angles, every random pair tested (150 and 100 pairs in a
   scratch run, 40 and 30 in the script) had a translated position with a coefficient of
   absolute value at least $2$, found within the first 15 positions tried.
2. **Small $r$.** For $r$ below about $16p^2(p+1)q$ part (c) gives nothing, although (b)
   still holds pair by pair.
3. **Theorem 5 with diagonal positions**, as noted after Corollary 6.
4. No second reader and no Lean for anything in this note.

## Checks

`python3 notes/coordinated-proof/check_fraction.py` (about one minute, pure Python, uses
[check_diagonal.py](check_diagonal.py) for $A$, $H$ and the coefficient from the
definition).

- Theorem 5: pairs $(s,t)$ with $e_1\lambda\equiv-\kappa$ on the bases $(5,19,191)$,
  $(7,13,181)$, $(7,43,601)$ and $(11,113,127)$, for $e_1\in\{2,3,4\}$ and several
  $\kappa$, all four sign pairs, $t<ms$ in either order: 184 coefficients under condition
  (1), no failure. Where Corollary 6(a) applies, every drawn pair satisfied (1).
- Theorem 8: for random $U$ the script decides $U\in\mathfrak E$ from (5) and (6) and
  compares the coefficient at $N_0$ with $2xy$ when $U\notin\mathfrak E$: 37 such pairs on
  $(5,19,191)$, $(7,13,181)$ and $(5,19,1709)$, no failure.
- A scratch run with a faster evaluator (not in the repository) counted how often the
  coefficient at $N_0$ equals $2xy$ for 200 random pairs with $(p,q)=(5,19)$: 136, 160, 192,
  198 and 200 times for $r=191$, $379$, $1709$, $6079$ and $24509$.

These runs are evidence that the statements are transcribed correctly; the proofs are the
arguments above.
