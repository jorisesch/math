# Diagonal positions on the sign slice (A4, two flat parents)

This note continues [§§4.2–4.7 of the coordinated proof](README.md) and answers the
brief "Agent 5" in [agent-briefs](agent-briefs/README.md). Sections 4.3–4.7 are drafts by a
model of OpenAI; this note was written by a Claude thread. Everything here is **paper**
with one reader (the writer), so it is a **draft for review**. The script
[check_diagonal.py](check_diagonal.py) tests the statements against the definition of the
coefficient; it is not part of any proof.

## Result

Notation as in the plan: $m=pqr$, $g=(p-1)(q-1)$, $D=g(r-1)$, $E=m-D=(p+q-1)r+g$, and
$G=(p-1)q=g+p-1$. On the slice $s\equiv x$, $t\equiv y \pmod m$ with $x,y=\pm1$ put
$\delta=xy$, let $0<U<s$ with $Ut\equiv\delta \pmod s$, $V=(Ut-\delta)/s$,
$\lambda=xU \bmod m$ and $\theta=U/s$ (the angle). Section 4.3 gives the coefficient $2xy$
for $\lambda\equiv-k$ when $(k+2)(E+p-2)<m$; §4.7 reaches every $1\le k\le p-3$ when
$2(k+2)(p-1)q<r$.

1. **Theorem 1** below moves the index of §4.3 by $a$ blocks in both reciprocal
   directions (a diagonal position) and gives the coefficient $2xy$ under explicit
   conditions on $a$, $k$ and $\theta$. With $a=0$ it needs no lower bound on $r$.
   With $1\le a$ it needs $(k+2)(p-1)q\le r$, half of the bound of §4.7.
2. **Corollary 2.** If $(p-1)^2q\le r\,(q-(p-1)^2)$, every residue $\lambda$ from $3-p$
   through $p-1$ gives a coefficient $\pm2$, for every $r$ allowed by that inequality, every
   angle and both orders of $s,t$. This holds for $2(p-1)^2\le q$ with any $r$. With two flat
   parents it holds for $p^2-p-1\le q$, in particular always for $p=5$.
3. **Corollary 3.** For $3\le k\le p-3$, $(k+2)(p-1)q\le r$ and
   $(k+2)(p+q-1)\le pq+k^2-3$, the residues $-k$ and $2+k$ give $2xy$ at every angle.
4. **Corollary 4.** For $7\le p$, $4p-5\le q$ and $(p-1)^2q\le r$ the whole interval
   $3-p,\dots,p-1$ is done. With two flat parents this is every $q$ except $2p-1$ and $3p-1$.
5. **Not done.** The restriction is not removed in general: for $r<(k+2)(p-1)q$ and
   angles above the bound of Theorem 1(A), and for all $\lambda$ outside the interval,
   nothing new is proved. The last two sections state the gap exactly.

## Setting

Let $5\le p<q<r$ be primes and $s\ne t$ primes not dividing $m$ with $s\equiv x$,
$t\equiv y\pmod m$. No order of $s,t$ is assumed, so $s<t<ms$ is included. By parity
$2m-1\le\min(s,t)$. Write $A=\Phi_m=\sum a_eX^e$ and $H=(1-X^m)/A=\sum h_iX^i$, with
$\tilde h$ the extension of $h$ with period $m$. We use:

- (F1) $a_i=1$ for $0\le i\le p-1$; $h_0=h_p=1$, $h_1=-1$, $h_i=0$ for $2\le i\le p-1$;
  $h_{E-i}=-h_i$, hence $\tilde h(E-i)=-\tilde h(i)$ for every integer $i$; $\tilde h(i)=0$
  when the least residue of $i$ exceeds $E$.
- (F2) If $g<r$: $H=\Phi_{pq}(X)\,(1-X^{qr})\sum_{i<p}X^{ir}$, so
  $h_{Rr+i}=\chi(R)\,b_i$ for $0\le i\le g$, and $h$ vanishes at every other index. Here
  $b_i=[X^i]\Phi_{pq}$, $\chi(R)=1$ for $0\le R\le p-1$, $\chi(R)=-1$ for $q\le R\le q+p-1$
  and $\chi(R)=0$ otherwise. Also $b_0=b_p=1$, $b_1=-1$, $b_i=0$ for $2\le i\le p-1$.
  (This is the closed form of [step-one.md](step-one.md).)

Fix $1\le k\le p-3$ and suppose $\lambda\equiv-k$, that is $U\equiv-kx$ and
$V\equiv-(k+1)y \pmod m$. As in §4.3 let $\beta=1$ if $y=1$ and $t-V=k+2$, and $\beta=0$
otherwise, and put

$$
K=p-3-\beta,\qquad b=k+2+\beta,\qquad B=D\,\frac{1-\delta}{2}.
$$

For an integer $0\le a\le p-1$ the **diagonal position** $a$ is the degree
$N=B+It+Js+Kst$ with

$$
I=\begin{cases}U+E-ar&x=1,\\ U+ar&x=-1,\end{cases}\qquad
J=\begin{cases}ar+b&y=1,\\ E-ar-b&y=-1.\end{cases}
$$

Position $a=0$ is the index of §4.3. Since $a\le p-1$ we have $ar+b\le E$ and $0\le J\le E$.

## Theorem 1

Put $X=(k+1+\theta)(p+q-1)-pq-a$ and

$$
\eta_1=\frac{(k+1)g+\tfrac12}{r},\qquad \eta_2=\frac{(k+2)G-k-\tfrac32}{r}.
$$

**Theorem 1.** In the setting above, $[X^N]\Phi_{mst}=2xy$ at the diagonal position $a$ if
one of the following holds.

- **(A)** $a=0$ and $(k+1+\theta)(E+p-1)\le m$.
- **(B)** $(k+2)G\le r$, and $ar+p-1\le(k+1+\theta)(r-g)$, and for all integers
  $0\le j,\rho\le p-1$ the number $X-(k+1+\theta)j-(k+\theta)\rho$ is not in the open
  interval $(-\eta_2,\eta_1)$.

Under $(k+2)G\le r$ both $\eta_1<1$ and $\eta_2<1$, so in (B) it suffices that
$1\le|X-(k+1+\theta)j-(k+\theta)\rho|$ for all $j,\rho$. The second condition of (B) holds
for every $a\le k$.

By the swap of $s$ and $t$ (§4.3), the same holds for $\lambda\equiv2+k$ with $\theta$
replaced by $(t-V)/t$.

### Proof

**Step 0, the sum.** As in §4.3, take $B+\delta e$ from $A(X)$ and $cst$ from
$A(X^{st})$. The coefficient is

$$
\sum a_e\,a_c\,\tilde h(I-eU+zs)\,\tilde h\big(J+eV+(K-c-z)t\big)
$$

over $0\le e,c\le D$ and integers $z$ making both indices nonnegative. This is exact by
$Ut-Vs=\delta$ and coprimality. We need the following bounds.

- $c\le K+1$, as $N<(K+2)st$. Indeed $I<s+E$, $J\le E$, $B\le D$ and
  $D+E(s+t)\le st$.
- If $e=0$ then $-1\le z\le K-c$. If $e=1$ then $0\le z\le K-c+\beta$: the floor of
  $(J+V)/t$ is $\beta$ because $t-V\equiv(k+2)y \pmod m$, $0<t-V$ and $J<m+k+2$ for $y=1$,
  $J\le E<m-k-2$ for $y=-1$.
- If $1\le e$ then $0\le z$ and $(e-1)\theta-\tfrac12<z$, because
  $(e-1)U-E\le zs$ and $2E<s$.
- Always $z<e\theta+K-c+\tfrac12$, because $(J+eV)/t=e\theta+(J-e\delta/s)/t$ and
  $2(E+1)<t$. In particular $z\le e+K-c$.

**Step 1, normal form.** Put $c'=p-1-c$, so $1\le c'\le p-1$, and

$$
i=ar+k-ke-z,\qquad j=ar+k+c'-(k+1)e-z=i+c'-e .
$$

Modulo $m$ the first index is $E-i$ for $x=1$ and $i$ for $x=-1$; the second is $j$ for
$y=1$ and $E-j$ for $y=-1$. By (F1) the product of the two reciprocal coefficients is
$-xy\,\tilde h(i)\,\tilde h(j)$ in all four cases.

**Step 2, one wrap count.** Let $\bar\imath,\bar\jmath$ be the least residues of $i,j$. A
nonzero term has $\bar\imath,\bar\jmath\le E$. Then $e-c'-(\bar\imath-\bar\jmath)$ is a
multiple of $m$ between $-(E+p-1)$ and $D-1+E=m-1$, so it is zero:

$$
e=c'+\bar\imath-\bar\jmath\le E+c',\qquad i-\bar\imath=j-\bar\jmath=-wm,\quad 0\le w .
$$

Here $0\le w$ because $i\le ar+k+1\le E$. From Step 0 and $e\le E+p-1-c$,

$$
ar+k-(k+\theta)(E+p-1)-p+\tfrac52<i. \tag{1}
$$

Under (A) the right side of (1) exceeds $-D$, so $w=0$. Under (B) we have
$(p-1)(E+p-1)<2m$ (from $(p-1)(p+q-1)<2pq-3p$ and $(p-1)G<pr$), so (1) gives $E-2m<i$
and $w\le1$. For $e\le1$ always $w=0$.

**Step 3, the terms with $e\le1$.** Here $w=0$, so $i$ and $j$ are the indices
themselves. Under (A) use (F1); under (B) use (F2) with $\chi(a)=1$, and note that
$h_{ar-u}=0$ for $1\le u\le p-1$ (the index is negative for $a=0$, and for $1\le a$ its offset
$r-u$ in block $a-1$ exceeds $g$).

- $e=0$: $i=ar+k-z$ with $-1\le z\le K-c$. For $z=-1$ the offset is $k+1\in[2,p-2]$,
  which gives zero. For $k<z$ the index is $ar-(z-k)$, zero. So $z=k$ or $z=k-1$. For
  $z=k$, $j=ar+c'$ is nonzero only if $c'=1$, that is $c=p-2$, which contradicts
  $z\le K-c$. For $z=k-1$, $j=ar+c'+1$ is nonzero only if $c'=p-1$, that is $c=0$. This is
  the triple $(e,c,z)=(0,0,k-1)$ with $(i,j)=(ar+1,ar+p)$; it is admissible since
  $k-1\le K$.
- $e=1$: $i=ar-z$ with $0\le z$, so $z=0$ and $j=ar+c'-1$, nonzero only for $c'\in\{1,2\}$.
  As $z\le K-c+\beta$ forces $c\le p-3$, only $c'=2$ remains: the triple $(1,p-3,0)$ with
  $(i,j)=(ar,ar+1)$.

Their weights are $a_0a_0=1$ and $a_1a_{p-3}=1$, and
$-xy\,h_{ar+1}h_{ar+p}=xy$, $-xy\,h_{ar}h_{ar+1}=xy$. So these two terms give $2xy$.

**Step 4, no term with $2\le e$ and $w=0$.** Now $i=ar-(ke+z-k)$ with $k\le ke+z-k$, so
$i<ar$. For $a=0$ this contradicts $0\le i$; this finishes case (A). Let $1\le a$, under (B).
Write $i=Rr+i_0$ and $j=R'r+j_0$ with $0\le i_0,j_0\le g$ as in (F2). From $i<ar$ we get
$R\le a-1$ and $i\le(a-1)r+g$, so with $z\le e+K-c$

$$
r-g+k-p+3\le(k+1)e. \tag{2}
$$

From $0\le j$ and $(e-1)\theta-\tfrac12<z$,

$$
(k+1+\theta)\,e<ar+k+p-\tfrac12+\theta. \tag{3}
$$

Now $e=i-j+c'=(R-R')r+i_0-j_0+c'$.

- If $R'<R$ then $r-g+1\le e$, and (3) gives $(k+1+\theta)(r-g)<ar+p-\tfrac32$, against
  the second condition of (B).
- If $R<R'$ then $e\le-r+g+p-1<0$.
- If $R=R'$ then $e\le g+p-1=G$, and (2) gives $r\le(k+2)G-k-2$, against $(k+2)G\le r$.

**Step 5, no term with $w=1$ (case (B)).** Now $\bar\imath=i+m$ and $\bar\jmath=j+m$ lie
in the support of $h$. Write $\bar\imath=Rr+i_0$, $\bar\jmath=R'r+j_0$,
$d=R-R'$ and $u=i_0-j_0+c'$, so $e=dr+u$ and

$$
z=(pq+a-kd-R)\,r+k-ku-i_0 .
$$

Insert this in $(e-1)\theta-\tfrac12<z<e\theta+K-c+\tfrac12$. With
$\Lambda=pq+a-(k+\theta)d-R$ this reads

$$
(k+\theta)u+i_0-k-\theta-\tfrac12<\Lambda r<(k+\theta)u+i_0-k+K-c+\tfrac12 .
$$

The left side is smallest at $i_0=0$, $j_0=g$, $c'=1$ and the right side largest at
$i_0=g$, $j_0=0$, $c=0$. This gives $-\eta_1<\Lambda<\eta_2$, so $|\Lambda|<1$.

Which blocks can occur? $d<0$ is impossible, as then $e<0$. If $R\le p-1$, then $d\le R$
and $(k+\theta)d+R<(p-1)^2\le pq-1$, so $1<\Lambda$. If $q\le R'$, then $d\le p-1$ and
$(k+\theta)d+R\le(p-1)^2+q$, so again $1\le\Lambda$. Hence $R=q+p-1-j$ and $R'=\rho$
with $0\le j,\rho\le p-1$, and then

$$
\Lambda=-X+(k+1+\theta)\,j+(k+\theta)\,\rho .
$$

So a wrapped term needs $-\eta_2<X-(k+1+\theta)j-(k+\theta)\rho<\eta_1$ for some
$0\le j,\rho\le p-1$, which the third condition of (B) excludes. $\qquad\blacksquare$

**The side remarks.** $\eta_2<1$ is immediate from $(k+2)G\le r$, and
$(k+1)g+\tfrac12<(k+2)G$ gives $\eta_1<1$. For $a\le k$ the second condition of (B) follows
from $kr+p-1\le(k+1)(r-g)$, that is $(k+1)g+p-1\le r$.

## Corollaries

**Corollary 2 (no lower bound on $r$).**
(a) For $1\le k\le p-3$ and $(k+1+\theta)(E+p-1)\le m$, the residue $\lambda\equiv-k$
gives $2xy$ at the index of §4.3. For $\lambda\equiv2+k$ replace $\theta$ by $(t-V)/t$.
(b) If

$$
(p-1)^2q\le r\,\big(q-(p-1)^2\big),
$$

then every residue from $3-p$ through $p-1$ modulo $m$ gives a coefficient $\pm2$ of
$\Phi_{mst}$, for every angle and both orders of $s,t$.

*Proof.* (a) is Theorem 1(A). For (b), the inequality is $(p-1)(E+p-1)\le m$, so (a)
applies to every $k\le p-3$ and every $\theta<1$; the residues $0,1,2$ are §4.2 and
[wraps.tex](../quinary-not-flat/wraps.tex). $\qquad\blacksquare$

Part (b) is already a consequence of §4.3, whose hypothesis has no lower bound on $r$;
the plan had recorded only $3(k+2)\le p$. Two cases of (b):

- $2(p-1)^2\le q$: then $q\le2(q-(p-1)^2)$ and $2(p-1)^2\le q<r$, so (b) holds for every $r$.
- Two flat parents. With $s,t\equiv\pm1$ and $A(ms)=A(mt)=1$, the **Lean** theorems
  `ElderSix.r_of_flat` and `FortySeven.of_flat` force $r\equiv\pm1\pmod{pq}$ and
  $q\equiv-1 \pmod p$.
  By parity $2pq-1\le r$. If $p^2-p-1\le q$ then $p-2\le q-(p-1)^2$ and
  $(p-1)^2q\le(2pq-1)(p-2)$, so (b) holds. As $q=cp-1$, this is $p-1\le c$. For $p=5$ it is
  every $q$.

**Corollary 3 (every angle with half the bound).** Let $1\le k\le p-3$, $(k+2)G\le r$ and

$$
(k+2)(p+q-1)\le pq+c_k,\qquad c_k=\begin{cases}k-1&k\le2,\\ k^2-3&3\le k.\end{cases}
$$

Then for every pair $s,t$ on the slice with $\lambda\equiv-k$ some diagonal position
$0\le a\le k$ has the coefficient $2xy$. The same holds for $\lambda\equiv2+k$.

*Proof.* Put $X_0=(k+1+\theta)(p+q-1)-pq$, so $X=X_0-a$. By the remark after Theorem 1 the
excluded values of $X$ lie in the union over $n\ge0$ of the open intervals
$(n(k+\theta)-1,\;n(k+1+\theta)+1)$: the numbers $(k+1+\theta)j+(k+\theta)\rho$ with
$j+\rho=n$ are $n(k+\theta)+j$. So $X$ is allowed if $X\le-1$, or if
$n(k+1+\theta)+1\le X\le(n+1)(k+\theta)-1$ for some $n\ge0$. Every $a\le k$ satisfies the
second condition of (B).

If $X_0\le k-1$, take $a=\max(0,\lceil X_0+1\rceil)$; then $a\le k$ and $X\le-1$. For
$k\le2$ the hypothesis gives $X_0<k-1$ for every $\theta<1$, and we are done.

Let $3\le k$. The hypothesis gives $X_0\le k-1+(k-2)(k+\theta)$, because
$(k-2)(1-\theta)\le(1-\theta)(p+q-1)$. For $0\le n\le k-3$ let $\mathcal R_n$ be the
interval from $n(k+1+\theta)+1$ to $(n+1)(k+\theta)-1+k$. If $X_0\in\mathcal R_n$, take
$a=\min\big(k,\lfloor X_0-n(k+1+\theta)-1\rfloor\big)$. Then $0\le a\le k$ and
$n(k+1+\theta)+1\le X$. If $a$ is the floor, $X<n(k+1+\theta)+2\le(n+1)(k+\theta)-1$ by
$n+3\le k$. If $a=k$, $X\le(n+1)(k+\theta)-1$ by the definition of $\mathcal R_n$. The
intervals $(-\infty,k-1]$, $\mathcal R_0,\dots,\mathcal R_{k-3}$ overlap in turn (the lower
end of $\mathcal R_{n+1}$ is at most the upper end of $\mathcal R_n$ exactly when
$n+3\le k$, and $1\le k-1$), and $\mathcal R_{k-3}$ ends at $k-1+(k-2)(k+\theta)$.
$\qquad\blacksquare$

**Corollary 4 (the whole interval).** Let $7\le p$, $4p-5\le q$ and $(p-1)^2q\le r$. Then
every residue from $3-p$ through $p-1$ modulo $m$ gives a coefficient $\pm2$ of
$\Phi_{mst}$, at every angle and for both orders of $s,t$.

*Proof.* For $k\le p-3$ we have $(k+2)G\le(p-1)G\le r$. The function
$f(k)=pq+k^2-3-(k+2)(p+q-1)$ decreases on $3\le k\le p-3$, and $0\le f(p-3)$ is
$4p-5\le q$. For $k=1,2$ the conditions are $6\le(p-3)(q-3)$ and $11\le(p-4)(q-4)$.
Apply Corollary 3; the residues $0,1,2$ are as before. $\qquad\blacksquare$

The earlier bound for the whole interval was $2(p-1)^2q<r$ (§4.7, all $q$).

## Two flat parents: what remains of the interval

Assume $A(ms)=A(mt)=1$, so $q=cp-1$ and $r\equiv\pm1\pmod{pq}$, $2pq-1\le r$, and in
particular $g<r$: the blocks of $H$ never overlap. For $\lambda\equiv-k$ or $2+k$,
$1\le k\le p-3$:

| $q=cp-1$ | closed | open |
|---|---|---|
| $p-1\le c$ (all of $p=5$) | every $r$, every angle (Cor. 2b) | nothing |
| $4\le c\le p-2$ | $(k+2)(p-1)q\le r$ (Cor. 3), so all $k$ once $(p-1)^2q\le r$ (Cor. 4); every $r$ for the $k$ with $(k+2)(E+p-2)<m$ (§4.3); the angles of Thm 1(A) | $r<(k+2)(p-1)q$ with $m<(k+1+\theta)(E+p-1)$ |
| $c=2,3$ | $2(k+2)(p-1)q<r$ (§4.7); $(k+2)(p-1)q\le r$ for the $k$ of Cor. 3; the positions of Thm 1 | the above, and for $(k+2)(p-1)q\le r\le2(k+2)(p-1)q$ the angles with no admissible $a$ |

So for each $p$ only finitely many pairs $(q,r)$ remain, each with a range of $k$ near
$p-3$ and a range of angles near $1$ (near $0$ for the residues $2+k$). For $p=7$ these
are $q=13$ with $r\in\{181,547,727,911\}$.

**Why Theorem 1 stops at $r<(k+2)(p-1)q$.** In Step 4 the case $R=R'$ no longer leads to
a contradiction: terms with $e\le G$ inside one block survive, namely those with
$r-g\le ke+z-k$. Their number does not go to zero and their presence depends on $\theta$
through $z$. **Evidence** (not a proof): on $(7,13,181)$ with $k=4$ every diagonal
position has such terms for some angles, and the coefficient there takes values between
$-2$ and $6$. A proof for these bases needs positions chosen by the angle, as in §§4.5–4.7, but
without the separation $2\varepsilon<1$ between blocks and offsets that those sections use.

## Other inverse residues: the exact gap

Nothing in this note or in §§4.2–4.7 reaches a residue $\lambda$ outside $3-p,\dots,p-1$.
The reason is structural. Every witness so far pairs one term with $e=0$ and one with
$e=1$. Between these two terms the first reciprocal index moves by $-\lambda x$ plus a
change of $z$, and the second by $(\lambda-1)y$ minus the same change, and the change of
$z$ is at most the window width $K+1\le p-2$. Both moves must be differences of two
points of the support of $H$. By (F2) that support is $2p$ blocks of length $g+1$, so its
differences fill at most $(2p)^2(2g+1)$ residues, and with the window at most
$(2p)^2(2g+2p)$ of the $m=pqr$ values of $\lambda$. For fixed $p,q$ this share goes to
zero as $r$ grows. Shifting the pair of terms by blocks (the positions $(a,d)$ of §4.5 with
$\lambda$ replaced by $\lambda+dr$) would reach those residues, but the extra terms have
not been examined.

Every other $\lambda$ needs a witness whose second term sits at some $e_1\ge2$. Its
indices move by $e_1\lambda$ and $e_1(\lambda-1)$, and all $e<e_1$ contribute about
$e\theta$ admissible $z$ each. I found no cancellation argument there, and no single
argument for all $\lambda$. **This is the open part of A4**, with or without flat parents.

**Continued** in [a4-outside-interval.md](a4-outside-interval.md): a second term at
$e_1\ge2$ settles the residues $-\kappa/e_1$ and $2+\kappa/e_1$ with
$(\kappa+2e_1)(E+p-1)\le m$; a count shows that no pairing of two indices at bounded level
reaches a number of residues that grows with $r$; and a position where the index $e=0$
alone gives $2xy$ works for every $\lambda$ outside an explicit exceptional set of $U$
whose share is $O(1/r)$.

## Checks

`python3 notes/coordinated-proof/check_diagonal.py` (about half a minute) builds $A$ and
$H$ from the product formula, draws prime pairs $(s,t)$ on the slice with all four sign
pairs and $t<ms$ in either order, and for every $a\le p-1$ that satisfies (A) or (B)
evaluates the coefficient at the diagonal position from the definition. On the bases
$(5,19,191)$, $(7,13,181)$, $(7,13,547)$, $(7,13,911)$ and $(7,23,829)$ it tested about
900 coefficients with no failure, and on every pair covered by Corollaries 2–4 some
admissible $a$ was found. On $(7,13,181)$ with $k=4$ and on $(7,13,547)$ with $k=4$ and
large angles no $a$ is admissible, in line with the table. These runs are evidence that the
statements are transcribed correctly; the proof is the argument above.
