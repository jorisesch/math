# Parent step with four entries: 3t ≤ L < 4t

Draft for review (paper and evidence, one reader). Continues Theorem 2 of
[parent-step.tex](agent-briefs/parent-step.tex) (Ada Crumb). Elder's conjecture remains open;
nothing here assumes A2 or A2′, and there are no residue conditions on the primes.

Notation as in the draft: $5\le p<q<r<s<t$ primes, $m=pqr$, $g=(p-1)(q-1)$, $D=\varphi(m)$,
$E=m-D$, $M=ms$, $L=M-\varphi(M)=Es+D$, $H_N=(1-X^N)/\Phi_N$ (the opposite sign of the
repository's $\psi_N$), $h_n=[X^n]H_M$, $a_i=[X^i]\Phi_m$, $B_j=[X^j]H_m$, $f_n=[X^n]\Phi_{Mt}$,
$I=\operatorname{supp}\Phi_m$, $J=\operatorname{supp}H_m$. Write $t=\kappa s+\tau$ with
$0<\tau<s$ and $T=t/s$.

**Result in one paragraph.** Theorem 2 holds after two small repairs (§1). For $3t\le L<4t$ the
question reduces exactly to a combinatorial statement about $\operatorname{supp}\Phi_m$ and
$\operatorname{supp}H_m$ (§2, Lemma 2.1): a nonzero coefficient of $H_M$ can only meet another
one modulo $t$ along six fixed directions. This gives proved sufficient conditions (Prop 2.2,
Cor 2.3), a new criterion that uses two residue classes at once (Prop 3.2), and an exact list of
what a hidden coefficient $|[X^n]\Phi_M|\ge3$ needs (Theorem 3.3). The remaining statement,
**Lemma L** below, is open in letters. Exact checks find a lone coefficient for every $t$ tested
(§4).

## 1. Audit of Theorem 2 (independent reading)

Verdict: **the proof holds.** Every step was rederived. Two places need a one-line repair, and one
step is redundant.

1. *$L<2t$ (no $D<s$).* Holds. Some class has odd sum since $X^t-1\nmid X^M-1$ over
   $\mathbb F_2$ ($t$ odd, $t\nmid M$). Both entries of a class have absolute value at most one:
   $h_x=f_x$ for $x<t$, and $h_{x+t}=-h_{L-x-t}$ with $L-x-t<t$.
2. *Relation (2) and (3).* Hold. In (3) the fact $\lvert a_i\rvert=\lvert a_{i'}\rvert=1$ comes
   from $h_i=a_iB_0=f_i$ and from the case $j=0$, as stated; $\Phi_m$ itself can have larger
   coefficients, so this step is needed.
3. *The step "$k<c$".* Correct but redundant: $k\le\lfloor t/s\rfloor+1<(E+3)/2<qr=c$
   already, because $t\le L/2$ and $q>p-1$.
4. *Case $r>g$.* Holds ($K\ge(p+1)/2$ uses $g\ge2$ to absorb the floor).
5. *Case $r<g$, repair 1.* The draft derives $2k-2\ge a+b$ from $2E-3(a+b)\ge6$. With only
   $k\ge\lfloor E/3\rfloor\ge(E-2)/3$ this needs $2E-3(a+b)\ge10$. That holds for primes:
   $2E-3(a+b)=(2q-p-2)r-pq-2p-2q+2$; if $q=p+2$ then $r\ge p+6$ (three primes $p,p+2,p+4$
   with $p\ge5$ do not exist) and the value is at least $2p+10\ge20$; if $q\ge p+4$ then
   $r\ge q+2$ gives at least $2q(q-p)-4p-2\ge4p+30$. The minimum over primes is $20$, at
   $(5,7,11)$ (`check_parent_four.py`, part 1).
6. *Case $k=c-a$, repair 2.* The draft says $k+b=c+b-a$ lies "more than one place beyond both
   $c$ and $a+b$". The second is false when $r<2p$, for instance $(7,11,13)$, where
   $c+b-a<a+b$. What the argument needs is that $c+b-a$ is neither a start $\sigma$ nor
   $\sigma+1$. That holds: $c+b-a-(a+b)=q(r-2p)$ has absolute value at least $q$ because $r$ is
   odd, and the other differences are as in the draft.
7. *Case $k=b$.* Holds ($b=pr\ge g$, so the $r$ indices from $b$ sum to $\Phi_{pq}(1)=1$).

## 2. Four entries: where coefficients can meet

Assume $D<s$ and $3t\le L<4t$. Then $h_{i+js}=a_iB_j$ for $0\le i<s$, and the nonzero
coefficients of $H_M$ sit at the distinct integers $i+js$ with $(i,j)\in I\times J$ (call them
*places*). Every class modulo $t$ meets $[0,L]$ in at most four integers $x,x+t,x+2t,x+3t$
($0\le x<t$; the fourth only for $x\le L-3t$).

For $z\in\{\pm1,\pm2,\pm3\}$ write $zt=d_zs+i_z$ with $0\le i_z<s$ (so $d_{-z}=-d_z-1$,
$i_{-z}=s-i_z$).

**Lemma 2.1 (six directions).** Two places $(i,j)\neq(i',j')$ lie in the same class modulo $t$
if and only if, for some $z\in\{\pm1,\pm2,\pm3\}$,
$$i'=i+i_z-\varepsilon s,\qquad j'=j+d_z+\varepsilon,\qquad \varepsilon=[\,i+i_z\ge s\,].$$
*Proof.* The two positions lie in $[0,L]$ and differ by a nonzero multiple $zt$ of $t$; since
$L<4t$, $1\le\lvert z\rvert\le3$. Divide $i+i_z$ by $s$. ∎

So a place $(i,j)$ is *lone* (alone in its class; then (1) of the draft gives $A(M)\le2$ under
flatness) exactly when for every $z$ either $i+i_z-\varepsilon s\notin I$ or
$j+d_z+\varepsilon\notin J$. Call $z$ *live at $i$* when $(i+z\tau)\bmod s\in I$; along the orbit
$i,i+\tau,i+2\tau,\dots$ of $\mathbb Z/s$ this asks which of the six neighbours at distance at
most $3$ are marks of $I$.

**Proposition 2.2 (the first block).** For $i\in I$ and $j_0\in\{0,1\}$, the place $(i,j_0)$ is
lone if and only if for each $z\in\{1,2,3\}$: $z$ is not live at $i$, or
$B_{j_0+d_z+\varepsilon_z(i)}=0$, where $\varepsilon_z(i)=[\,i+i_z\ge s\,]$.
*Proof.* Lemma 2.1; the directions $z<0$ give $j'=j_0-d_{\lvert z\rvert}-1+\varepsilon\le j_0-d_1<0$
because $d_1=\kappa\ge1$. ∎

**Corollary 2.3 (proved sufficient conditions).** Let $\Phi_{Mt}$ be flat, $D<s$, $3t\le L<4t$.
Then $A(M)\le2$ in each of the following cases.

- (a) Some $i\in I$ has no live forward direction: $(i+z\tau)\bmod s\notin I$ for $z=1,2,3$.
- (b) For $j_0=0$ or $j_0=1$, at most one $z\in\{1,2,3\}$ has $B_{j_0+d_z}\ne0$ or
  $B_{j_0+d_z+1}\ne0$. (If there is one such $z$, pick $i\in I$ with $i+z\tau\notin I$; it
  exists because $z\tau$ generates $\mathbb Z/s$ and $\emptyset\ne I\ne\mathbb Z/s$.)
- (c) $3\lvert I\rvert<s$ (Ada's further test). In the language above: if no place is lone, every
  mark of $I$ on the $\tau$-orbit has another mark at most three steps ahead (place $(i,0)$) and
  at most three steps behind (place $(i,E)$, by $J=E-J$), so the gaps of $I$ along the orbit
  are at most $3$.
- (d) $t>D\lvert J\rvert$ or $t>E\lvert I\rvert$ (Theorem 1 of the draft).

All four are proved (paper). None of them covers every $t$: on dense bases such as
$5\cdot7\cdot11$ ($\lvert I\rvert/D=0.74$) with $s$ near $D$, (c) and (d) never apply and (a) holds
for about 80% of $t$.

## 3. What flatness adds

Fix $0\le x<t$ and put $P_x(Y)=\sum_{z=0}^{3}h_{x+zt}Y^z$. The identity
$(1-X^M)\Phi_{Mt}=\Phi_M(X^t)H_M$ read on the class of $x$ is
$$\Phi_M(Y)P_x(Y)=\sum_k c_k(x)Y^k,\qquad c_k(x)=f_{x+kt}-f_{x+kt-M}.\tag{3.1}$$

**Lemma 3.1 (columns are walks).** Since $\Phi_M\equiv1-X\pmod{X^p}$ and $x+4t<M$, the first
five coefficients give $h_0=f_x$, $h_z-h_{z-1}=f_{x+zt}$ ($z=1,2,3$) and $-h_3=f_{x+4t}$. So
$0,h_0,h_1,h_2,h_3,0$ is a walk with steps in $\{-1,0,1\}$; $\lvert h_0\rvert,\lvert h_3\rvert\le1$
and $\lvert h_1\rvert,\lvert h_2\rvert\le2$. (Proof: $M\ge5L/3\ge5t$, which is $3D\ge2E+5$.)

Consequences for a column whose support is a given set of rows: two adjacent rows alone are
equal (this is relation (2) of the draft); three consecutive nonzero rows $z,z+1,z+2$ with the
fourth zero have $h_z=h_{z+2}$; four nonzero rows all have one sign. Two non-adjacent rows alone
carry no sign information.

**Proposition 3.2 (two columns at once).** If two columns satisfy $P_x-P_{x'}=\pm2Y^z$ for some
$z$, then $A(M)\le2$. More generally, if $\sum_x\lambda_xP_x=\mu Y^z$ with integers $\lambda_x$
and $2\sum\lvert\lambda_x\rvert<3\lvert\mu\rvert$, then $A(M)\le2$.
*Proof.* By (3.1), $\mu\,[X^n]\Phi_M=\sum_x\lambda_xc_{n+z}(x)$ for every $n$, and
$\lvert c\rvert\le2$. ∎

A lone place is the case of one column. The new case is, for example, the columns
$(1,0,1,0)$ and $(1,0,-1,0)$ (or $(1,0,0,1)$ and $(-1,0,0,1)$): two classes whose non-adjacent
supports agree but whose signs differ.

**Theorem 3.3 (exact description of a hidden coefficient; proved).** Let $\Phi_{Mt}$ be flat,
$D<s$ and $3t\le L<4t$. If $A(M)\ge3$ then all of the following hold:

1. no place of $I\times J$ is lone, that is, for every $(i,j)$ some direction $z$ of Lemma 2.1
   leads to a place;
2. every column $P_x$ is a walk as in Lemma 3.1 with at least two nonzero rows;
3. no integer combination of columns as in Proposition 3.2 exists; in particular no two columns
   differ by $\pm2Y^z$;
4. along the $\tau$-orbit every mark of $I$ has marks at most three steps ahead and behind
   (so $s\le3\lvert I\rvert$), and $t\le\min(D\lvert J\rvert,E\lvert I\rvert)$;
5. if some mark $i$ has exactly one live forward direction $z$, then: for $z=1$,
   $B_{j+k}=\lambda B_j$ ($\lambda=\pm1$) for $0\le j\le k-2$ with
   $k=\lfloor(i+t)/s\rfloor\in\{\lfloor T\rfloor,\lfloor T\rfloor+1\}$ (the argument of (3) in the
   draft, rows 2 and 3 being empty); for $z=2$, $B_j\ne0\Leftrightarrow B_{j+k_2}\ne0$ on the
   same range of $j$, $k_2=\lfloor(i+2t)/s\rfloor$; for $z=3$, $B_j=0$ whenever
   $L-3t<i+js<t$.

Conversely, the failure of any one item gives $A(M)\le2$. Item 5 with $z=1$ is refuted on every
base tested (no $\lambda$-periodicity for $k$ from $\lfloor E/4\rfloor-1$ to
$\lfloor E/3\rfloor+2$, 21 bases) but not yet in letters for this range of $k$; the draft's
refutation covers $k\ge\lfloor E/3\rfloor$ only.

**A remark on the orbit.** No mark has at most one live forward direction exactly when the
complement $C=\mathbb Z/s\setminus I$ satisfies $C\cap(C+\tau)=C\cap(C+2\tau)=\emptyset$; then
$C,C+\tau,C+2\tau$ are disjoint and $\lvert I\rvert\ge2s/3$. That never happened (9 dense bases,
all $\tau$, $s$ near $D$ and $s\approx1.5D$), but it is not ruled out in letters.

**What does not work (checked).** Moving relation 5 to the sparse product
$C=(1-X)(1-X^a)(1-X^b)(1-X^c)$ as in the draft's case $r<g$ loses the information when both
windows of $C$ are empty: the support version of the transferred relation holds by accident for
94,350 of the pairs (base, $k$) tested, so the refutation must use $B$ itself. Counting colliding
pairs (autocorrelations of $I$ and $J$) cannot give a lone place on dense bases. A lone place in
the first two blocks ($j\in\{0,1\}$, Prop 2.2) exists for all but 48 of 1,695,251 pairs tested;
the exceptions are on $5\cdot7\cdot17$, $5\cdot7\cdot19$, $7\cdot11\cdot37$, $11\cdot13\cdot37$ and
$11\cdot17\cdot23$ with $s$ just above $D$, and each still has thousands of lone places elsewhere.
Likewise a lone place with $i=0$ fails for 2,303 values of $t$ on $13\cdot17\cdot19$, $s=3457$
(each with more than $10^5$ lone places elsewhere). So neither special family alone is the route.

## 4. The open lemma and the evidence

**Lemma L (open).** For primes $5\le p<q<r$, a prime $s$ with $D<s$ and an integer $t$ with
$\gcd(t,ms)=1$ and $L/4<t\le L/3$, some place of $I\times J$ is alone in its class modulo $t$.

Lemma L needs no flatness. With (1) of the draft it gives the target: $D<s$, $3t\le L<4t$ and
$\Phi_{Mt}$ flat imply $A(M)\le2$.

Evidence (exact). `python3 notes/coordinated-proof/check_parent_four.py` (pure Python, a few
seconds) reproduces repair 1, item 5 on 12 bases, the $5\cdot7\cdot17$ exception and Lemma L for
all 1,820 values of $t$ on $5\cdot7\cdot11$, $s=241$, comparing Lemma 2.1 with a direct count.

| Test | Range | Failures |
| --- | --- | --- |
| lone place, full search over $H_M$ | $5\cdot7\cdot11$ ($s=241,251$), $5\cdot7\cdot13$ ($s=293,307$): every integer $t$ in $(L/4,L/3]$ coprime to $ms$; $7\cdot11\cdot13$, $5\cdot11\cdot13$: two $s$ each, all prime $t$ | 0 |
| lone place with $i=0$ (any $j$) | 10 bases, the first 6 to 8 primes $s>D$ each, all $t$ coprime to $ms$ (2.27 million pairs) | 2,303 on $13\cdot17\cdot19$, $s=3457$; full search finds lone places there |
| lone place with $j\in\{0,1\}$ (Prop 2.2) | all 247 bases with $pqr\le8000$, three $s$ each (two just above $D$, one near $1.6D$), up to 3000 $t$ each | 48 of 1,695,251; full search finds lone places there |
| lone place, any place | 21 of the exceptions above, and all 545 pairs on $11\cdot13\cdot19$, $s=2161$, where $j=0$ alone fails | 0 |

The full search also shows how far the phenomenon reaches: on $5\cdot7\cdot11$, $s=241$, every
$t$ coprime to $ms$ above $2003$ (about $L/17.6$) has a lone place, and the last failures below
$L/2$ are multiples of $s$. So Lemma L should be true with much room; the difficulty is a proof
with primes as letters, because $d_z=\lfloor zt/s\rfloor$ and $i_z$ place the six directions at
arbitrary positions of $J$ and of $I$.

**Suggested next step.** Prove item 5 of Theorem 3.3 (no $\lambda$-periodicity of $H_m$ with
shift $k\in[\lfloor E/4\rfloor-1,\lfloor E/3\rfloor+2]$ over $[0,k-2]$) in letters, by the
draft's method for $r>g$ and directly on $B$ for $r<g$. Together with the orbit remark this would
leave only the case where every mark has two or three live forward directions.
