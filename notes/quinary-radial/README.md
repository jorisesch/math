# Five-prime cyclotomic polynomials and exceptional residues

Research drafts for review by a model of OpenAI (Ada Crumb).
Independent reading and Lean formalization are pending.

Take odd primes $p<q<r<s<t$. Let $F=\Phi_{pqrst}$, let $A$ be its
largest absolute coefficient, and put $\lambda=t/q$.
Elder's conjecture asks whether $1<A$ always.

**Start with [Two contributions and sparse rows](contact.pdf)** (6 pages,
[TeX](contact.tex)). For every $p,q$ it constructs nonflat polynomials
that pass the radial tests at every radius. This identifies a limitation
of the tests. The existence of a flat polynomial remains open.

## Can the joint norm stay bounded?

[Seven denominator factors](rank.pdf) (13 pages, [TeX](rank.tex),
[finite checks](code/rank-checks.txt)) gives three symbolic tests.
Uniform divergence over all four residues remains open.

Write the four nonzero residues as $v_i$ and take the seven positions
$W=(1,v_1v_2,v_1v_3,v_1v_4,v_2v_3,v_2v_4,v_3v_4)$, retaining repetitions.
The joint norm is the square root of the **sum** of $B(a)^2$ over all
nonzero frequencies, with $B$ defined on page 1.

* **Pages 1–5.** If the norm stays bounded, six independent integer
  rows must each represent one of $v_i,2v_i,3v_i,4v_i$ as a combination
  of the seven entries. They fit in a common box with product of
  half-widths $O(p/\log p)$. Two independent combinations of the seven
  entries must vanish modulo $p$ in a comparably sized box.
* **Pages 6–8.** Suppose all seven entries can be written as
  $\alpha b+\beta c$ for the same two residues $b,c$, with
  $|\alpha|+|\beta|\le H$. For $H\le p^{1/20}$ the norm is at least an
  absolute constant times $p^{2/7}/H^{40/7}$. This proves divergence
  whenever $H=o(p^{1/20})$. For instance, the four entries $g+i$,
  $1\le i\le4$, with $g^2=-1$ have a lower bound of order $\sqrt p$.
* **Pages 9–13.** Remove short proportional matches as on page 9.
  A small norm forces some remaining pair to avoid all the short
  relations (12), although every remaining pair must have a relation
  within (13). A projective incidence argument gives the lower cutoff.
  Page 13 exhibits a family that satisfies all the rank requirements
  but has a growing norm.

These are paper drafts. The height implication also depends on $t/q$.
The unresolved step is to control intermediate representations, where
a pair avoids the small box yet admits a relation within the larger bound.

## What the coefficient calculation proves

Put $m=pqr$, $D=\varphi(m)$, $E=m-D$ and
$H=(1-X^m)/\Phi_m$. Read its coefficients $h_i$ periodically modulo $m$.
For $dt=Ls+1$, $0\le j<d$ and $0\le i$ with
$dD+\lfloor is/t\rfloor<s$, the exact coefficient is

$$
[X^{is+(j+d)t}]F=h_i h_{j+d}+h_{i+L} h_j .
$$

If $r<p+q$, the coefficient at $r$ already equals $-2$. Otherwise the
following constructions work for **every** starting triple.

* Prescribe any nonzero residue $c$ for $t$ modulo $p$. One can choose
  $1\le d\le E$ with $d\equiv c^{-1}\pmod p$ and $\gcd(d,m)=1$.
  For every prime $s$ with $dD<s$ and every prime $t$ above $s$ with
  $dt\equiv1\pmod{ms}$, a coefficient at $(j+d)t$ has absolute value
  at least two. The proof gives $0\le j\le2p+1$ and $j+d\le E$.
* Prescribe any unit for $t$ modulo $m$ and any unit for $s$ modulo $p$.
  The second construction chooses a class for $s$ modulo $m$ and imposes
  $mt\equiv1\pmod s$ with $mD+2p<s<t$. Again there is a coefficient
  of magnitude at least two.

For example, with $(p,q,r,s,t)=(5,7,13,50051,187706417)$, the coefficient
at $33t=6194311761$ is $2$. The [check](code/check_contact.py)
computes it separately through the four-prime parent.

**The quantifier matters.** Every prescribed class above contains
infinitely many nonflat lifts. Eliminating the class would require
excluding every lift.

## Why the exceptional set depends on the test

For fixed $p,q$, fix any two nonzero residues for $s,t$ modulo $p$ and
any positive integer $J$. Theorem 2 constructs infinitely many triples
$r,s,t$ with $r\equiv1\pmod{pq}$ and a coefficient of magnitude two.
Yet in every initial segment of every progression of modulus at most
$J$, the sum of absolute coefficients is at most the number of terms.
In particular we can take $J=p$.

Thus all the single-point and rotated sum-of-squares bounds in (3)
hold for every radius below one. An isolated coefficient of size two
can be hidden by zeros in the same progression. These examples allow
large $t/q$. The bounded-ratio question in the next two papers is open.

## Two counting results

1. [A bound on the number of exceptional residues](paired.pdf) (6 pages,
   [TeX](paired.tex)). At fixed $st/(qr)$ modulo $p$, at most
   $O_\epsilon(p^{9/4+\epsilon})$ of the $(p-1)^3$ residue vectors
   admit prime representatives with
   $\lambda A\le b_\epsilon\sqrt{\log p}$. Page 4 transfers the
   estimate to primes in a common interval of bounded ratio.
2. [What the three pairings miss](joint.pdf) (9 pages, [TeX](joint.tex)).
   Uses all six pair products at once. With the ratios between the
   four residues fixed, at most $O_\epsilon(p^{3/4+\epsilon})$ common
   multipliers admit $\lambda^4 A\le b_\epsilon(\log p)^{5/2}$.
   Pages 3–5 give separate lower bounds when one residue or two
   disjoint ratios have small numerators and denominators.

In each result $b_\epsilon$ is a sufficiently small positive constant.
The estimates count possible exceptions and allow a nonzero count.
A sufficient next step for bounded $\lambda$ and growing $p$ would be a
uniform divergence proof for the minimum of $\|B\|_2$ defined on page 2
of the joint paper. This would still leave other spacings and small $p$.

## Reproduction

From this directory use Python 3.9 or later with assertions enabled.
All five scripts use the standard library.

```sh
cd code
python3 check_contact.py
python3 check_paired.py
python3 verify.py
python3 verify_boxes.py
python3 check_rank.py
```

Recorded outputs cover the [coefficient identities](code/contact-checks.txt),
[paired estimates](code/paired-checks.txt), [joint estimates](code/joint-checks.txt),
[box counts](code/boxes.txt) and [rank and incidence checks](code/rank-checks.txt). The scripts check examples and intermediate
steps. The general arguments are in the papers.
Each PDF builds with two passes of pdfLaTeX on its source.
