# Equal-sign reciprocal families with step one: the classes ℓ ≡ 0, 1 mod p

**Status.** W1 (Agent 3 brief of Ada's "Parent step 1" update). Theorems A to D and Lemmas 1 to 3
are **paper** (letters), checked on 14 bases by [check_equal_d1.py](check_equal_d1.py) (output
[check_equal_d1.txt](check_equal_d1.txt)); the checks are **evidence**. Section 5 audits Ada's
Café Galois #686 proof. Not yet reviewed by a second reader.

**Summary.** For step $d=1$ and the two classes excluded by $p\nmid d\ell(\ell-d)$, with the
columns of the framework below $r$:
- $\ell\equiv0\pmod p$, $p\le\ell\le g-1$, $\ell\ne q$: a witness always exists (Theorems B, D).
- $\ell\equiv1\pmod p$: a witness exists **if and only if** $c+\lfloor(pt+c\ell)/q\rfloor=p$ for
  some $2\le c\le p-1$ and some multiple $pt<q$ (Theorem C). This holds for every $\ell<q$, and
  fails for $g<2\ell$ and, for $7\le p$, in gaps near $(p-c)q/(c+1)\le\ell\le(p-c-1)q/c$,
  $2\le c<(p-1)/2$. There the exact obstruction is: every line of (1) carries products of one
  sign only.

## 1. Setting

Family of §4A.6: $5\le p<q<r$, $q\equiv-1\pmod p$, $r\equiv\pm1\pmod{pq}$, two classes
$s w\equiv tW\equiv\pm1\pmod{pqr}$ with the same sign (equal signs), and a primitive relation
$\ell s-dt=\delta$. Put $n=pq$, $g=(p-1)(q-1)$, $b_k=[X^k]\Phi_n$, $h=\ell-d$, and

$$
\chi(u)=[u\bmod n<p]-[q\le u\bmod n<q+p],\qquad F_I(u)=\sum_{a\le I}b_a\,\chi(u-a).
$$

In the framework of Café #649/#652 (Ada), the coefficient of $\Phi_{pqrst}$ at
$is+jt+x$, with $x$ deep in ternary row $I$ ($0\le I\le g-1$) at residue $y$, is up to sign
the line sum

$$
S(i,j,I,y)=\sum_z b_{i-z\ell}\,b_{j+zd}\,F_I(y+zh). \tag{1}
$$

A witness is a choice with $|S|=2$. The columns $i,j$ enter through $h_i=[X^i]\psi_{pqr}=b_i$
for $i<r$, which vanishes on $(g,r)$; so "columns below $r$" means $0\le i,j\le g$. The
theorem attached to #686 assumes $p\nmid d\ell(\ell-d)$; for $d=1$ this excludes exactly
$\ell\equiv0$ and $\ell\equiv1\pmod p$. Below, $d=1$, $h=\ell-1$, and $\ell\le g-1$ (the
framework needs $\ell\le dK$ with $K\le g-1$). A *line* is the set of products
$c_z=b_{i-z\ell}b_{j+z}$ for fixed $(i,j)$.

## 2. Lemmas (paper)

Let $B(k)=[k\in p\mathbb N+q\mathbb N]$ ($B(k)=0$ for $k<0$), so $b_k=B(k)-B(k-1)$.

**Lemma 1 (block formula).** For $0\le k\le g$ put $K=\lfloor k/q\rfloor$ ($\le p-2$). Then

$$
B(k)=[(-k\bmod p)\le K]\quad(k<(p-1)q),\qquad b_k=[k\equiv-K]-[k\equiv1]\pmod p .
$$

*Proof.* $k=ap+cq$ forces $c\equiv-k\pmod p$ since $q\equiv-1$, and the least such $c$ works
iff $cq\le k$. For $b_k$: if $q\nmid k$ and $k\not\equiv1$, the residue $-k\bmod p$ drops by one
from $k-1$ to $k$ and $K$ is unchanged, so $b_k=[-k\bmod p=K]$. If $k\equiv1$, then
$-k\bmod p=p-1>K$ and $-(k-1)\bmod p=0$, so $b_k=-1$. If $k=Kq$, then $B(k)=1$ and
$k-1$ has residue $K+1$ in block $K-1$, so $b_k=1$. ∎

So $b_k=+1$ ("type P") iff the residue of $k$ is minus its block, and $b_k=-1$ ("type N") iff
$k\equiv1$. In particular $B(k)=0$ for $k\equiv1$, $k<(p-1)q$: every $p$ consecutive integers
below $(p-1)q$ contain a $k$ with $B(k)=0$.

**Lemma 2 (values of $F_I$).** By Lemma 4A.4a, $F_I(z)=T_I(z)-T_I((z-q)\bmod n)$ with
$T_I(z)=B(\min(z,I))-B(\min(z-p,I))$, $0\le z<n$. In the class $\rho\bmod p$ let $\sigma q$
($\sigma=-\rho\bmod p$) be the least element of $p\mathbb N+q\mathbb N$ and $z_\rho$ the element
of $(I,I+p]$. Then

$$
T_I|_\rho=[\sigma q\le I]\,[\sigma q]+\big(B(I)-[\sigma q\le I]\big)[z_\rho]. \tag{2}
$$

*Proof.* In the class, $B(z)=[z\ge\sigma q]$ for $z<n$. For $z\le I$, $T_I(z)=[z=\sigma q]$;
$T_I(z_\rho)=B(I)-B(z_\rho-p)$ and $z_\rho-p\ge\sigma q$ iff $\sigma q\le I$; $T_I(z)=0$ for
$z>I+p$. ∎

Consequences used below (all from (2), with $q\equiv-1$ so that $z\mapsto z-q$ maps the class
$\rho$ onto $\rho+1$):
- (2a) If $B(I)=0$ and $A$ is the multiple of $p$ in $(I,I+p]$: $F_I=[0]-[A]$ on the class $0$.
- (2b) If $B(I)=0$ and $q\le I$: $F_I=-[z_{-1}]+[A+q]$ on the class $-1$.
- (2c) If $B(I)=1$, $I<q$, $p\mid I$: $T_I=[0]+\mathbf 1_{[I+1,\,I+p-1]}$.

**Lemma 3 (one sign per class).** For every row $I$ and every class $\rho\bmod p$, $F_I$ takes
the value $+1$ at most once and $-1$ at most once on the class (residues mod $n$), and no other
nonzero values.

*Proof.* By (2), $F_I|_\rho$ is a combination of the four point masses $[\sigma q]$, $[z_\rho]$
(from $T_I|_\rho$, total weight $B(I)$) and $[\sigma'q+q]$, $[z_{\rho+1}+q]$ (from $T_I|_{\rho+1}$,
total weight $B(I)$), $\sigma'=-(\rho+1)\bmod p$. If $\sigma\ge1$ then $\sigma'q+q=\sigma q$, so
$F_I|_\rho=x[\sigma q]+y[z_\rho]+w[z_{\rho+1}+q]$ with $x=[\sigma q\le I]-[(\sigma-1)q\le I]\in\{0,-1\}$,
$y=B(I)-[\sigma q\le I]$, $w=[(\sigma-1)q\le I]-B(I)$, all in $\{-1,0,1\}$ and $x+y+w=0$. If
$\sigma=0$ the same holds with $x=1$, $y=B(I)-1$, $w=-B(I)$ (here $(p-1)q>I$). Three values in
$\{-1,0,1\}$ with sum $0$ (merged where points coincide) contain at most one $+1$ and one
$-1$: two equal nonzero values would force the third to be $\mp2$. ∎

**Lemma 4 (isolation for ℓ ≡ 1).** If $\ell\equiv1\pmod p$, then all arguments $y+zh$ of (1)
lie in one class mod $p$, and distinct $z$ of one line give distinct points mod $n$.

*Proof.* $p\mid h$. A line has $0\le i-z\ell\le g$, so its $z$ span at most $g/\ell<q$
($\ell\ge p+1$). And $zh\equiv z'h\pmod n$ iff $q\mid(z-z')h/p$ iff $q\mid z-z'$, since
$0<h/p<q$. ∎

## 3. Theorems

**Theorem C (ℓ ≡ 1 mod p: exact criterion; paper).** Let $d=1$, $\ell\equiv1\pmod p$,
$p+1\le\ell\le g-1$. The following are equivalent:
1. some $(i,j,I,y)$ with $0\le i,j\le g$ gives $|S|=2$;
2. some line has products of both signs;
3. (criterion) there are $2\le c\le p-1$ and $0\le t$ with $pt<q$ and
   $\lfloor(pt+c\ell)/q\rfloor=p-c$.

The criterion holds for every $\ell<q$. It fails for $g<2\ell$.

*Proof.* (1)⇒(2): by Lemma 4 the terms of (1) sit at distinct points of one class, where $F_I$
has at most one $+1$ and one $-1$ (Lemma 3). So $S=c_{z_+}-c_{z_-}$ (a missing term counts
$0$), and $|S|=2$ forces $c_{z_+}=-c_{z_-}=\pm1$.

(2)⇒(1): let $c_{z_1}=-c_{z_2}=1$. Then $q\nmid z_2-z_1$ (Lemma 4), so $(z_2-z_1)h\equiv\pm mp\pmod n$
with $1\le m\le(q-1)/2$. Put $A=mp$; then $A\le p(q-1)/2<g$, and $[A-p,A-1]$ contains an $I$
with $B(I)=0$ (Lemma 1), so $F_I=[0]-[A]$ on the class $0$ by (2a). Put $y$ so that the two
arguments $y+z_1h$, $y+z_2h$ are $0$ and $A$ in the order the sign requires. By Lemma 4 no
other term meets $0$ or $A$, so $S=\pm2$.

(3)⇒(2): this is Theorem A below.

(2)⇒(3): for $\ell<q$, (3) always holds (Theorem A). Let $\ell\ge q$. A line has at most
$\lfloor g/\ell\rfloor+1\le p-1$ terms, so two of its terms are $c$ steps apart with
$1\le c\le p-2$. Write the terms as $(a+k\ell,\,j_0-k)$. On the left the residue moves by $+1$
per step ($\ell\equiv1$) and the block by $\lfloor\cdot\rfloor$-increments. On the right the
residue moves by $-1$ per step and the block drops by at most one over $c<q$ steps. By Lemma 1:
- left P→P at distance $c$: residues $-K$, $-K'$ with $-K'\equiv-K+c$, so $K'-K=p-c$;
- right P→P at distance $c$: $J'\equiv J+c$ with $J'-J\in\{0,-1\}$, so $c=p-1$, excluded;
- N→N on either side needs $c\equiv0$, excluded.

A product is $+$ for (P,P) or (N,N) and $-$ for (P,N) or (N,P). Going through the
combinations, a $+$ and a $-$ on one line need the left side to be P at both terms and the
right side to change type (P→N or N→P). So some $a+k\ell$ is P in block $K$ and
$a+(k+c)\ell$ is P in block $K+p-c$. Write $a+k\ell=Kq+pt$ with $0\le pt<q$; such a $t$
exists for a type P element, and $pt\le q+1-p$. Subtracting $Kq$ moves both blocks down by
$K$, so $pt+c\ell$ lies in block $p-c$. Also $c\ge2$, because $c=1$ would need a block jump
of $p-1$. This is (3).

Failure for $g<2\ell$: (3) needs $pt+c\ell$ in block $p-c$ with residue $c$. For $c=2$ that
is an element $\equiv2$ of block $p-2$, and the largest one is $g$, so $2\ell\le g$. For
$c\ge3$, $c\ell\ge3\ell>(p-c+1)q$ when $g<2\ell$, so $pt+c\ell$ lies above block $p-c$. ∎

**Theorem A (the witness for the criterion; paper).** Let $\ell\equiv1\pmod p$ and $(c,t)$ as
in (3); put $k=c$, $M=p-k$, $i=pt$, and $j\in[\max((M-1)q,k),Mq)$ with $j\equiv1-M\pmod p$.
Then $c_0=1$ and $c_{-k}=-1$, so $(i,j)$ is a witness by Theorem C (2)⇒(1). For every $\ell<q$
such $(c,t)$ exist.

*Proof.* $b_{pt}=1$ (block $0$, residue $0$). $b_j=1$: $j$ is in block $M-1$ with residue
$-(M-1)$, and $M\in[1,p-2]$, so the residue is not $1$. Next, $pt+k\ell$ lies in block
$M$ with residue $k\equiv-M$, and $k\not\equiv1$, so $b_{pt+k\ell}=1$; it is at most $g$ because
an element of block $p-2$ with residue $2$ is at most $g$. Finally $j-k\equiv1-p\equiv1$ lies
in a block below $p-1$, so $b_{j-k}=-1$.

Existence for $\ell<q$. If $q\le(p-1)\ell$: put $v(k)=k+\lfloor k\ell/q\rfloor$. Then $v(1)=1$,
the steps of $v$ are $1$ or $2$, and $v(p-1)\ge p$, so some $k\ge2$ has $v(k)\in\{p-1,p\}$.
If $v(k)=p$, take $t=0$. If $v(k)=p-1$, then $v(k+1)=p+1$, so $k\ell<Mq\le(k+1)\ell$ with
$M=p-k$. Here $Mq-k\ell\equiv-p\equiv0$, so take $pt=Mq-k\ell\le\ell<q$. If $(p-1)\ell<q$:
take $c=p-1$ and $pt=q-(p-1)\ell$. This is $\equiv0$, and $pt\le q+1-p$, and
$pt+(p-1)\ell=q$ lies in block $1$. ∎

**Theorem B (ℓ ≡ 0 mod p, above q; paper).** Let $d=1$, $\ell\equiv0\pmod p$ and
$q<\ell\le g-1$. Then $(i,j)=(1,1)$ is a witness. Take $I=0$, $y=q$ if $\ell=q+1$; otherwise
take $y=h$ and $I\in[h-p,h-1]$ with $B(I)=0$.

*Proof.* The line is $z\in\{-1,0\}$: $z\ge1$ needs $1-\ell\ge0$, and $z\le-2$ needs
$1+z\ge0$. By Lemma 1, $b_1=-1$, $b_0=1$ and $b_{1+\ell}=-1$, so $S=F_I(y)-F_I(y-h)$ with
$h\equiv-1$. If $\ell=q+1$, then $F_0=\chi$ and $S=\chi(q)-\chi(0)=-2$. Otherwise
$q\le h-p$ and $h\le g-2$, so $I$ exists below $g$. Then $F_I(0)=1$ by (2a). By (2b),
$F_I(h)=-1$, because $h=z_{-1}$ and $h\ne A+q$. So $S=-2$. ∎

**Theorem D (ℓ ≡ 0 mod p, below q; paper).** Let $d=1$, $\ell\equiv0\pmod p$, $p\le\ell<q$.
Then $(i,j)=(1,p)$ is a witness, with
- $y=q$, $I=q+1-(p-1)\ell$ if $(p-1)\ell\le q+1$;
- $y=0$, $I=z-p+2$ with $z=pq-(p-1)h$ otherwise.

*Proof.* Left side: $1+k\ell\equiv1$, so $b=-1$ whenever $1+k\ell\le g$. Right side: $b_{p-k}$
for $0\le k\le p$ is nonzero only at $k=0$ ($+1$), $k=p-1$ ($b_1=-1$), $k=p$ ($b_0=+1$). Since
$\ell\le q+1-p$, $1+(p-1)\ell\le g$. So the line is

$$
S=-F_I(y)+F_I(y-(p-1)h)-\epsilon F_I(y-ph),\qquad \epsilon=[1+p\ell\le g].
$$

*First case.* $I\equiv0$, $I<q$, so $B(I)=1$ and $T_I=[0]+\mathbf 1_{[I+1,I+p-1]}$ by (2c).
- $F_I(q)=T_I(q)-T_I(0)=0-1=-1$, since $I+p-1<q$.
- $y-(p-1)h=I+p-2$ lies in the interval, and $I+p-2-q+n=z$ does not ($z>g$ here), so
  $F_I(I+p-2)=1$.
- $y-ph=I+p-1-\ell$: it is $\equiv-1$ and not $I+p-1$ mod $n$, so $T_I=0$ there; and
  $y-ph-q=p-p\ell\equiv0$ is neither $0$ nor in the interval mod $n$. So $F_I(y-ph)=0$.

Hence $S=1+1=2$.

*Second case.* $(p-1)\ell\ge q+2p-2$, since $(p-1)\ell=q+1+p$ would make $q$ even. So
$z\le g$. Also $z-p\ge q$, because $(p-1)h\le g-1$. Then $I=z-p+2\equiv1$ has $B(I)=0$ and
$q\le I$, and $z=z_{-1}$, $A=z+1$.
- $F_I(0)=1$ by (2a).
- $F_I(z)=-1$ by (2b), since $A+q\ne z$.
- $y-ph\equiv z-h$ is $\equiv0$ and neither $0$ nor $A$, so it gives $0$.

Hence $S=-1-1=-2$. ∎

Theorems B and D cover all $\ell\equiv0$ with $p\le\ell\le g-1$ (and $\ell\ne q$ trivially).

## 4. What is left

- **ℓ ≡ 1 where the criterion fails** ($g<2\ell$, and the gaps for $7\le p$): by Theorem C no
  witness of shape (1) has columns below $r$. Every line there carries one sign only.
  A coefficient $\pm2$ there would need a column $\ge r$ (the periodic part of $\psi$), another
  row structure than (1), or more than one line. Open.
- The framework's own hypotheses (Café #649/#652 localization, $\ell\le dK$) are kept as they
  are; this note only replaces the condition $p\nmid\ell(\ell-1)$ for $d=1$.

## 5. Audit of Café #686 (Ada)

- The bound $e=|\delta|\le gd$ via the reversed offset $u=0$ at Ada's late row (#645) and the
  localization (6) holds on paper for $\ell\le dK$. The key inequality reduces to $2g-1-v>0$ with
  $v=n$, true for $5\le p$. The expansion bounds also check out.
- **Gap.** The witness $(i,j)=(g-U,\,g-V-d)$, $U=(\alpha-1)q$, $V=(\beta-1)q$, names no row $I$
  and no residue $y$, and the proof does not show $|S|=2$ for it. The stamp attached to #686
  reports `adaReflect686(23,22,114,151,0) = -1`. At $(\ell,d)=(23,22)$ the recipe with $I=0$
  gives $-1$, while a different choice $(141,59,0)$ gives $-2$. So the recipe, as stated, is
  not shown to give a witness. A fix must specify $(I,y)$ and isolate the terms, as in
  Theorems A and B.
- Under the hypothesis $p\nmid d\ell(\ell-d)$ the remaining argument is unaffected by this
  note. Theorems A to D are offered as the $d=1$ replacement for the two excluded classes.
