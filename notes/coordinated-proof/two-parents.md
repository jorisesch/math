# Two height-two parents: what the corner inequality says row by row

Status: paper (one reader) plus evidence. Brief: "Agent 1, two height-two parents"
(agent-briefs, 2026-12-24). Nothing here assumes A2 or A2′. Elder's conjecture remains open.

**Summary.**

1. Under the spacing hypothesis, the corner inequalities of Lemma 4A.6a, taken over all
   columns of a row $k$, say exactly $L_s(k)+L_t(k)\le4$ (Lemma 2). Here
   $L_v(k)=\max_{y\in S}|a_y+b_y|$, where $a_y$ and $b_y$ are the normalized walk values at
   one position before and after row $k$.
2. **Audit.** At a row where the window meets a value $\pm2$, before or after the row,
   $L_v(k)\ge4-|c_k|$ (Lemma 3). The brief's implication ("a transition between magnitudes 1
   and 2 forces $L_v(k)\ge3$") holds exactly when $|c_k|=1$, and fails for $|c_k|=3$. When
   $\Phi_m$ is flat it always holds, and a value $\pm2$ sitting in the window of a row with
   $c_k=0$ gives $L_v(k)=4$.
3. **Reflection case, proved for flat $\Phi_m$** (Theorem 4). If $s\equiv\pm t\pmod m$ and
   $\Phi_{mst}$ is flat, every row whose window meets a $\pm2$ of $\Phi_{ms}$ has
   $|c_k|\ge2$. If $\Phi_m$ is flat, both parents are therefore flat. So two parents of
   height two with $s\equiv\pm t$ cannot occur over a flat $\Phi_m$. This needs no height
   bound and no residue condition.
4. **Unrelated residues.** A common transition row with $|c_k|\le1$ excludes the pair
   (Theorem 5). At every transition row of one parent, the other parent's window must be
   "clean" (Corollary 5a). I found **no proof** that the two transition sets must meet. I also
   found **no counterexample**: in every pair of classes of height at most 2 that I could
   compute, the sets meet at a light row (§7). The first row that breaks the corner inequality
   is often a row with $c_k=0$, before the first common transition. So the claim the data
   supports is the clean-window statement, not only the transition statement.

## 1. Setting

Let $5\le p<q<r<s<t$ be primes, $m=pqr$, $D=\varphi(m)$ and $E=m-D$. Write
$c_k=[X^k]\Phi_m$ and $\psi=(X^m-1)/\Phi_m$. Then $\psi=\Phi_{pq}(X)\,\psi_{pq}(X^r)$ has
coefficients in $\{0,\pm1\}$, and $S=\operatorname{supp}\psi\subset[0,E]$. Let $\tilde\psi$
be the $m$-periodic extension of $\psi$.

Assume $m<s$, the spacing hypothesis
$\mathrm{Spacing}(D,E,s,t)$ of `four_corners` (Quinary/Corner.lean), and that $\Phi_{mst}$ is
flat. Nothing below needs the parents to have height exactly 2: the hypotheses force heights
at most 2 (Lemma 3).

**Lemma 1 (walk; the class formula of notes/quinary-not-flat §2).** For a prime $v\nmid m$ with
class $u\equiv v\pmod m$, put
$$B_u(k,x)=-\sum_{j=0}^{k}c_j\,\tilde\psi(x-ju)\qquad(x\in\mathbf Z/m).$$
Then $P_v(k,i)=[X^{kv+i}]\Phi_{mv}=B_u(k,kv+i)$ for $0\le i<v$.

*Proof.* We have $\Phi_{mv}=\Phi_m(X^v)\psi(X)/(X^m-1)=-\Phi_m(X^v)\sum_n\tilde\psi(n)X^n$, because
$\deg\psi=E<m$. At $N=kv+i$ the terms are $j\le k$. ∎

Consequences:

- $B_u(-1,\cdot)=0$ and $B_u(D,\cdot)=0$. The latter holds because the rows beyond the degree
  vanish and each row with $v>m$ meets every residue.
- $B_u(k,x)=B_u(k-1,x)-c_k\tilde\psi(x-ku)$. So row $k$ changes only the window $ku+S$.
- The height of $\Phi_{mv}$ is $\max_{k,x}|B_u(k,x)|$.

For $y\in S$ write
$$a_y(k)=\psi_y\,B_u(k-1,ku+y),\qquad b_y(k)=\psi_y\,B_u(k,ku+y)=a_y(k)-c_k .$$

## 2. The corner inequalities, row by row

In the brief's notation, $L_v(k)=\max_{y\in S}|2\psi_yP_v(k,y)+c_k|$. Since
$\psi_yP_v(k,y)=b_y$ and $2b_y+c_k=a_y+b_y$, we get
$$L_u(k)=\max_{y\in S}\,|a_y(k)+b_y(k)|=\max_{y\in S}|2a_y(k)-c_k| .$$
It depends only on the class $u$.

**Lemma 2.** Under the spacing hypothesis, $\Phi_{mst}$ flat implies $L_s(k)+L_t(k)\le4$ for
every $k$. Conversely, this family of inequalities is exactly what Lemma 4A.6a gives over all
columns.

*Proof.* With $\alpha=\psi_iP_s(k,i)$, $\beta=\psi_jP_t(k,j)$, $A=2\alpha+c_k$ and
$B=2\beta+c_k$, we have $\alpha-\beta=(A-B)/2$ and $\alpha+\beta+c_k=(A+B)/2$. So the pair of
inequalities $|\alpha-\beta|\le2$, $|\alpha+\beta+c_k|\le2$ reads
$\max(|A-B|,|A+B|)=|A|+|B|\le4$. The columns $i,j\in S$ are independent, so maximizing over
both gives $L_s(k)+L_t(k)\le4$. The remaining pairwise differences of the four corner values,
$|U|$, $|V|$, $|U-W|$ and $|V-W|$, are coefficients of the parents and add nothing once the
heights are at most 2. ∎

**Kaplan's reflection.** For $s'\equiv-s\pmod m$ we have
$[X^{s'k+E-i}]\Phi_{ms'}=-[X^{sk+i}]\Phi_{ms}$ (`KaplanReflect.coeff_reflect`) and
$\psi_{E-i}=-\psi_i$. So $\alpha$ at column $E-i$ for $s'$ equals $\alpha$ at column $i$ for
$s$, and $L_{-u}=L_u$.

## 3. Transitions (audit of the brief's implication)

**Lemma 3.** Fix a row $k$ and $y\in S$.

- (a) $|a_y-b_y|=|c_k|$ and $L_u(k)\ge|a_y+b_y|$.
- (b) If $|b_y|=2$ or $|a_y|=2$, then $L_u(k)\ge4-|c_k|$.
- (c) If $\{|a_y|,|b_y|\}=\{1,2\}$, then $|c_k|\in\{1,3\}$. Also $|a_y+b_y|=3$ when
  $|c_k|=1$, and $|a_y+b_y|=1$ when $|c_k|=3$.
- (d) If $c_k=0$ and $|a_y|=2$, then $L_u(k)=4$.

*Proof.* (a) holds by definition. (b): $|a_y+b_y|=|2b_y+c_k|$ is at least $4-|c_k|$ when
$|b_y|=2$, and likewise $|2a_y-c_k|$ when $|a_y|=2$. (c): the values $a$ and $b$ have the same
sign exactly when $|a-b|=1$. (d) follows from (b). ∎

So the brief's implication is **correct when $|c_k|=1$** and **false when $|c_k|=3$**: for
example $a=2$, $b=-1$, $c_k=3$ gives $|a+b|=1$. Over a flat $\Phi_m$ every transition has
$|c_k|=1$, and the implication holds. The general form is (b): any row whose window touches a
$\pm2$ has $L\ge4-|c_k|$, and this includes rows with $c_k=0$, where the 2 merely sits in the
window.

Call a row $k$ a **transition row** of $u$ if the window $ku+S$ meets a value $\pm2$ of
$B_u(k-1,\cdot)$ or $B_u(k,\cdot)$. Call it **light** if $|c_k|\le1$. Let $T_u$ be the set of
transition rows. Every value $\pm2$ is created at a transition row: the first row where a
column $x_0$ reaches $\pm2$ changes $x_0$, so $x_0\in ku+S$. Each 2 is also destroyed at a
transition row, since $B_u(D,\cdot)=0$.

## 4. The reflection case

**Theorem 4.** In the setting of §1, let $s\equiv\pm t\pmod m$. Then:

1. $L_s(k)\le2$ for every row $k$.
2. Every transition row $k$ of $s$ has $2\le|c_k|\le4$. Normalizing so that $c_k>0$, the pair
   $(a_y,b_y)$ at each $y\in S$ lies in $\{(2,0),(1,-1),(0,-2)\}$ for $c_k=2$, in
   $\{(2,-1),(1,-2)\}$ for $c_k=3$, and equals $(2,-2)$ for $c_k=4$.
3. If $\Phi_m$ is flat, then $\Phi_{ms}$ and $\Phi_{mt}$ are flat. In particular two parents of
   height two with $s\equiv\pm t\pmod m$ are impossible over a flat $\Phi_m$.

*Proof.* (1): $L_t=L_s$ (same class, or Kaplan's reflection), so $2L_s(k)\le4$ by Lemma 2.

(2): $|a+b|\le2$ together with $|a|=2$ or $|b|=2$ forces the other value to be 0 or of the
opposite sign, so $|c_k|=|a-b|\ge2$. Listing the integer pairs with $|a|,|b|\le2$,
$a-b=c_k$ and $|a+b|\le2$ gives the table.

(3): take the first row $k$ at which some column $x_0$ reaches $|B|\ge2$. Then $x_0=ku+y$ with
$y\in S$, $|a_y|\le1\le2\le|b_y|$ and $|a_y-b_y|=|c_k|\le1$. So $a_y$ and $b_y$ have the same
sign and $|a_y+b_y|\ge3>2$, which contradicts (1). ∎

This matches the computer results of notes/quinary-not-flat thm:overlap. For $m=435$ (flat)
the only corner survivors are the reflection pairs $(\pm1,\pm1)$, where the parents are flat.
It also matches §4A.6, where the corner test cannot reach $(\pm1,\pm1)$: by Theorem 4 the corner
inequality can never exclude a reflection pair of flat parents by a value of a parent. What is
left there is A4 with two flat parents, which is the subject of flat-parents-a4.md.

## 5. Unrelated residues: what a common row gives

**Theorem 5 (common light transition).** In the setting of §1, with any classes of $s$ and
$t$: if some light row $k$ (that is, $|c_k|\le1$) is a transition row of both $s$ and $t$, then
$\Phi_{mst}$ is not flat. More generally, a common transition row needs $|c_k|\ge2$.

*Proof.* By Lemma 3(b), $L_s(k)+L_t(k)\ge8-2|c_k|$, which exceeds 4 when $|c_k|\le1$. ∎

**Corollary 5a (clean windows).** Let $k$ be a light transition row of $s$. If $c_k=0$, then
$B_t(k,kt+y)=0$ for every $y\in S$. If $c_k=\pm1$, then $\psi_yB_t(k-1,kt+y)\in\{0,c_k\}$ for
every $y\in S$, and so $\psi_yB_t(k,kt+y)\in\{-c_k,0\}$.

*Proof.* $L_t(k)\le4-L_s(k)\le|c_k|$. For $c_k=0$ this reads $|2a_y|\le0$. For $c_k=\pm1$ it
reads $|2a_y-c_k|\le1$. ∎

So a flat child with two height-two parents needs every transition row of one parent to be a
clean row of the other. For flat $\Phi_m$, a common transition row is never clean, which gives
Theorem 5.

**Proposition 6 (the first $q$ rows, all classes).** Since
$\Phi_{pqr}\equiv(1-X^p)/(1-X)\pmod{X^q}$, we have $c_k=1$ for $k<p$ and $c_k=0$ for
$p\le k<q$. Hence:
$$L_u(k)=\max_{y\in S}\Bigl|1+2\psi_y\sum_{i=1}^{k}\tilde\psi(y+iu)\Bigr|\quad(1\le k\le p-1),
\qquad
L_u(k)=2\max_{y\in S}\Bigl|\sum_{i=k-p+1}^{k}\tilde\psi(y+iu)\Bigr|\quad(p\le k<q).$$
In particular $L_u(1)=3$ if some $y\in S$ has $\tilde\psi(y+u)=\psi_y$, and $L_u(1)=1$
otherwise. So under spacing, two classes that both contain such a same-sign pair at their own
step cannot both be parents of a flat $\Phi_{mst}$. This is the row-1 condition, here for a
pair.

*Proof.* Substitute these values of $c_k$ into $a_y=-\psi_y\sum_{j\le k-1}c_j\tilde\psi(y+(k-j)u)$. ∎

These are statements with letters and any residues, but they only see the first $q$ rows.
The hard classes have their first 2 much later (row 1539 over $5\cdot19\cdot14249$ below).

## 6. The auxiliary claim

*Claim (brief).* If $\Phi_{ms}$ and $\Phi_{mt}$ both have height 2, then $T_s\cap T_t$
contains a light row.

By Theorem 5 this claim, with spacing, excludes the pair. For $s\equiv\pm t$ it holds over flat
$\Phi_m$ by Theorem 4 (indeed $T_s=T_t$). For unrelated residues I have no proof. Things that
do not work:

- **First events.** The first 2 of each class need not come at the same row: rows 1539 and 3059
  in the example below.
- **Row-1 or low-row tests (Proposition 6).** For the family $\pm1/w$ the first 2 comes far
  beyond row $q$.
- **Averaging.** Summing over the window gives
  $\sum_y(a_y+b_y)=-2\sum_{i\ge1}c_{k-i}R(iu)-c_k|S|$, with $R$ the cyclic autocorrelation of
  $\psi$. This bounds $L_u(k)$ only from below by an average. It is too weak to force a common
  row.
- **Time reversal.** The palindrome of $\Phi_{mv}$ maps the window $ku+S$ to $u-D-S$, not to
  $S$. So $T_u$ has no symmetry that two classes would share.

A proof will have to use the common driving sequence $(c_k)$, which is $pq$-periodic on
$[0,r)$, with $c_k=-\chi(k)$ in the notation of §4A, and its block structure on each
$[jr,(j+1)r)$. It will also have to use where the 2s of a height-two walk can sit. That is the
same information that classifies height-two classes (A2′), so the claim does not obviously
bypass the classification.

## 7. Evidence (fixed bases, not proof)

[check_two_parents.py](check_two_parents.py) (numpy, about 2 minutes) checks:

- Lemma 1 against the direct coefficients of $\Phi_{mv}$, for 6 primes $v$ over $105$ and 2
  over $385$.
- $L_{-u}=L_u$, and Lemma 3(b), for every class of 8 bases.
- That every height-two class has a light transition row.
- For every pair of classes of height at most 2: the first common light transition row and the
  first row with $L_u+L_w\ge5$.

| base | $A(m)$ | classes of height $\le2$ (up to sign) | pairs: first common light $T$ row / first violating row |
| --- | --- | --- | --- |
| 3·5·7 | 2 | 1, 4 | (1,4): 6 / 6 |
| 3·7·11 | 1 | 1, 115 | (1,115): 12 / 12 |
| 3·5·29 | 1 | 104, 121, 194, 209 (1 is flat) | 20/9, 5/5, 6/6, 15/12, 15/11, 12/11 |
| 3·13·17 | 1 | 1, 331 | (1,331): 57 / 55 |
| 5·7·13, 5·7·23, 5·11·23, 5·19·37 | 2 | 1 only | reflection (1,1): 3, 7, 3, 21 |

A scan of all classes over 34 bases with $p\ge5$ and $m<5\cdot10^4$ (same C walk) found no
class of height at most 2 other than $\pm1$. The class $\pm1$ has height 2 over 13 non-flat
bases and height 1 over the 4 flat ones. That fits A2′: unrelated height-two pairs with
$p\ge5$ need $\varphi(pq)w<r$.

The A2′ family, for $5\cdot19\cdot14249$ ($m=1353655$, $D=1025856$, flat), comes from a C walk,
[two_parents_walk.c](two_parents_walk.c). The classes $1/96$ and $1/191$ both have height 2,
and $|T|=20948$ and $41872$. Their intersection has 9914 rows, all light, the first at row
$12160=128\cdot95$. The first row with $L_s+L_t\ge5$ is earlier, row $11405$: there $c_k=0$,
$L_{1/191}=4$ and $L_{1/96}=2$. This is a failure of Corollary 5a, not a common transition. By
reflection, the pair $(1/96,-1/191)$ has the same rows. Theorems 4A.6c and 4A.6d already
exclude these pairs with letters.

## 8. Exact hypotheses and remaining gaps

Proved (paper, one reader): Lemmas 2 and 3, Theorem 4, Theorem 5, Corollary 5a and
Proposition 6. The hypotheses are:

- primes $p<q<r$, $m=pqr$ (only flatness of $\psi_m$ and, for Prop. 6, $p<q$ are used);
- primes $m<s<t$ with the spacing hypothesis of `four_corners`;
- $\Phi_{mst}$ flat;
- Theorem 4(3) and the clean-window form also need $\Phi_m$ flat. Theorems 4(1), 4(2) and 5
  do not.

There is no condition on the residues of $q$, $r$, $s$ or $t$ beyond $s\equiv\pm t$ in
Theorem 4, and no use of A2 or A2′.

Gaps:

- **G1 (main).** Unrelated residues: prove that two height-two classes have a common light
  transition row, or more broadly that some light transition row of one class is not clean for
  the other. The brief's claim is unproved. No counterexample exists among the computable
  pairs.
- **G2.** The reflection case over a non-flat $\Phi_m$. By Theorem 4(2), the 2s of the
  parents may change only at rows with $|c_k|\ge2$. In 13 non-flat bases with $p\ge5$ the only
  height-two class was $\pm1$, which is A4, and it always had light transition rows. There is
  no proof with letters.
- **G3.** Without spacing, the relation terms of notes/quinary-not-flat sec:overlap enter $U$,
  $V$ and $W$, and the row form of Lemma 2 no longer holds as stated.
