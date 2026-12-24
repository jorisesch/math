# Equal-sign reciprocal families with step one: the classes ℓ ≡ 0, 1 mod p

**Status.** W1 (Agent 3 brief of Ada's "Parent step 1" update). Theorems A and B are
**paper** (letters; checked on 14 bases by [check_equal_d1.py](check_equal_d1.py), output
[check_equal_d1.txt](check_equal_d1.txt)). Section 4 is **evidence** only. Section 5 audits
Ada's Café Galois #686 proof. Not yet reviewed by a second reader.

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

A witness is a choice with $|S|=2$. The theorem attached to #686 assumes
$p\nmid d\ell(\ell-d)$. For $d=1$ this excludes exactly $\ell\equiv0$ and $\ell\equiv1\pmod p$.
Theorems A and B give witnesses in these two classes for $d=1$, keeping every other
hypothesis of the framework. Below, $d=1$, so $h=\ell-1$.

## 2. Two lemmas (paper)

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

In particular $B(k)=0$ for $k\equiv1\pmod p$, $k<(p-1)q$, so every $p$ consecutive integers
below $(p-1)q$ contain a $k\notin p\mathbb N+q\mathbb N$.

**Lemma 2 (two values of $F_I$).** Let $0\le I<g$ with $B(I)=0$, and let $A$ be the multiple of
$p$ in $(I,I+p]$. Then on the class $0\bmod p$ (residues mod $n$), $F_I=[0]-[A]$.
If moreover $q\le I$ and $h\equiv-1\pmod p$ with $h-p\le I<h$, then $F_I(h)=-1$.

*Proof.* By Lemma 4A.4a, $F_I(z)=T_I(z)-T_I(z-q)$ with
$T_I(z)=B(\min(z,I))-B(\min(z-p,I))$ for $0\le z<n$. For $z\equiv0$: $T_I(z)=[z=0]$ when
$z\le I$, $T_I(A)=B(I)-B(A-p)=-1$, and $T_I(z)=0$ for $z>A$. For $z\equiv0$ the point $z-q$
is $\equiv1$, and there $T_I=0$ since $B$ vanishes on the class $1$ below $g$. For the second
claim, $T_I(h)=-B(h-p)=-1$ because $h-p\equiv-1$ and $h-p\ge q$; and $h-q\equiv0$ with
$p\le h-q\le I$, so $T_I(h-q)=B(h-q)-B(h-q-p)=0$. ∎

## 3. Theorems

**Theorem A (ℓ ≡ 1 mod p, below q; paper).** Let $d=1$, $\ell\equiv1\pmod p$, $q\le(p-1)\ell$
and $\ell<q$. Then a witness exists. Explicitly, put $v(k)=k+\lfloor k\ell/q\rfloor$ and take
the least $k\ge2$ with $v(k)\in\{p-1,p\}$. Put $M=p-k$,

$$
i=pt,\quad t=\begin{cases}0,&v(k)=p,\\ (Mq-k\ell)/p,&v(k)=p-1,\end{cases}\qquad
j\in[\max((M-1)q,k),\,Mq),\ j\equiv1-M\pmod p .
$$

With $m_1=(-k\,h/p)\bmod q$ and $m_2=q-m_1$, take $(y,A)=(0,m_1p)$ if $m_1\le m_2$ and
$(y,A)=(A,m_2p)$ otherwise, and $I\in[A-p,A-1]$ with $B(I)=0$. Assume (H): no
$z\notin\{0,-k\}$ with $z\equiv0$ or $z\equiv-k\pmod q$ has $b_{i-z\ell}b_{j+z}\ne0$. Then
$S(i,j,I,y)=\pm2$. (H) holds when $(p-1)^2+p\le q$.

*Proof.* Existence of $k$: $v(1)=1$, steps of $v$ are $1$ or $2$ because $\ell<q$, and
$v(p-1)\ge p$ because $q\le(p-1)\ell$. So $v$ meets $p-1$ or $p$. Since $\ell<q$, $v(1)=1<p-1$,
so $k\ge2$, and $M=p-k\in[1,p-2]$. In both cases $\lfloor(pt+k\ell)/q\rfloor=M$: if $v(k)=p$
this is $\lfloor k\ell/q\rfloor$. If $v(k)=p-1$ then $v(k+1)=p+1$, so
$k\ell<Mq\le(k+1)\ell$. The number $Mq-k\ell\equiv-M-k=-p\equiv0$, so $t$ is an integer and
$pt\le\ell<q$.

The two terms. $z=0$: $b_{pt}=1$ (block $0$, residue $0$) and $b_j=1$ by Lemma 1 (block $M-1$,
residue $1-M=-(M-1)$, and $1-M\not\equiv1$). $z=-k$: $pt+k\ell$ lies in block $M$ with residue
$k\equiv-M$, and $k\not\equiv1$, so $b_{pt+k\ell}=1$. It is at most $g$ because $g\equiv2$ is the
top of its class below $(p-1)q$. Also $j-k\equiv1-p\equiv1$ lies in a block below $p-1$, so
$b_{j-k}=-1$. Hence the coefficients are $c_0=1$, $c_{-k}=-1$.

Isolation. Since $h\equiv0\pmod p$, every argument $y+zh$ stays in the class $0\bmod p$, where
$F_I=[0]-[A]$ by Lemma 2. ($A$ is the multiple of $p$ in $(I,I+p]$, and $A\le p(q-1)/2<g$, so
$I$ exists by Lemma 1.) Since $0<h/p<q$ and $k<q$, we get $zh\equiv0\pmod n$ iff $q\mid z$.
Also $-kh\equiv m_1p$ and $kh\equiv m_2p$. For $y=0$ the line sum is
$c_0F_I(0)+c_{-k}F_I(A)=1+1$. For $y=A=m_2p$ it is $c_0F_I(A)+c_{-k}F_I(0)=-2$. Every other
$z$ meets $F_I=0$ by (H). For (H): $i<q$ and $\ell\ge q/(p-1)$ give
$-(p-1)^2<z<p-1$ on the support. ∎

**Theorem B (ℓ ≡ 0 mod p, above q; paper).** Let $d=1$, $\ell\equiv0\pmod p$ and
$q<\ell\le g-1$. Then $(i,j)=(1,1)$ is a witness. Take $I=0$, $y=q$ if $\ell=q+1$; otherwise
take $y=h$ and $I\in[h-p,h-1]$ with $B(I)=0$.

*Proof.* The support of (1) is $z\in\{-1,0\}$: $z\ge1$ needs $1-\ell\ge0$, and $z\le-2$ needs
$1+z\ge0$. By Lemma 1, $b_1=-1$, $b_0=1$, and $b_{1+\ell}=-1$: residue $1$, block
$K\le p-2$, so $1\not\equiv-K$. So $S=F_I(y)-F_I(y-h)$, and $h\equiv-1\pmod p$.
If $\ell=q+1$, then $h=q$ and $F_0=\chi$, so $S=\chi(q)-\chi(0)=-2$.
Otherwise $\ell\ge q+p+1$, so $h-p\ge q$. Since $h\le g-2$, the window $[h-p,h-1]$ lies below
$g$, and it contains an $I$ with $B(I)=0$ (Lemma 1). Lemma 2 gives $F_I(0)=1$ and
$F_I(h)=-1$, so $S=-2$. ∎

For $\ell<q$ in the class $0$ the pair $(1,1)$ needs an opposite pair of $F_I$ at a distance
$h\equiv-1$ with $h\le q-p$. On the bases checked, no row $I$ has one (evidence, the NOOP set of
the realizability scan). So the witness must come from elsewhere (Section 4).

## 4. What is left (evidence)

- **ℓ ≡ 0, ℓ < q.** Witnesses exist for every such $\ell$ on $(5,59)$, but in several shapes:
  three terms at $(i,j)=(0,p)$ or $(1,p)$ ($z\in\{-5,-4,0\}$ or $\{-4,0\}$), or two terms at
  $(0,q)$ or $(0,q+2)$. No uniform letters family yet.
- **ℓ ≡ 1, q < ℓ < 2q.** Two terms at $z\in\{-2,0\}$ with $j=q+2$ (on $(5,59)$ and $(7,41)$),
  for example $(i,j)=(5,q+2)$ at $\ell=q+7$ on $(5,19)$. Not yet written in letters.
- **ℓ ≡ 1, 2q < ℓ < g: candidate exact obstruction.** On $(5,19)$
  ($\ell=41,\dots,66$) and $(7,41)$ ($\ell=141,176,211$), no pair $(i,j)$ with $i,j\le g$, any
  row $I$ and residue $y$, gives $|S|=2$. Since $h_i=b_i$ vanishes on $(g,r)$, this covers every
  column below $r$. So in this range a witness of shape (1) needs a column $i$ or $j\ge r$ (the
  periodic part of $\psi$), or does not exist. The statement in letters is not proved.
- **ℓ ≡ 1, ℓ < q/(p−1)** is not covered by Theorem A.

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
  note. Theorems A and B are offered as the $d=1$ replacement for the two excluded classes.
