# Neighboring support positions in quinary cyclotomic polynomials

[Seven-page note](quinary-neighbors.pdf) · [TeX](quinary-neighbors.tex) · [Two Lean lemmas](../../lean/Math/NumberTheory/Cyclotomic/Quinary/Neighbor.lean) · [Verification code](code/)

[Companion paper on the triangle inequality for mixed differences](../quinary-triangles/quinary-triangles.pdf)

The diagram on page 2 shows how a coefficient of magnitude two can escape a test of fixed pairs. Page 4 shows which block contains the second endpoint. The support diagram on page 6 explains why only one correction can survive.

Let $5\le p<q<r<s<t$ be primes. Put $m=pqr$, $D=\varphi(m)$ and $E=m-D$.

**Theorems 1 and 2 assume** positive integers $U,V$ with

$$Ut-Vs=\pm1,\qquad m\mid V,\qquad E<U,\qquad DU<s.$$

These conditions let us read every interior interval of a signed sequence, up to a possible sign, as a coefficient of $\Phi_{mst}$. Even if the fixed pairs cancel, two neighboring equal signs can now witness non-flatness.

* **Symbolic result.** Under those conditions, non-flatness follows if $t\equiv\pm1\pmod m$, or if $r>(p-1)(q-1)$ and $t\equiv\pm1\pmod{qr}$.
* **Computer-assisted result.** Under the same displayed conditions, $pq\le100$ suffices for every $r>q$. The proof groups the circular orders by Farey intervals with denominators at most $(p-1)(q-1)$. There is no upper bound on $r$.
* **Open.** The classification is a sufficient obstruction. Its success for the seven pairs does not establish the general conjecture or deal with all $s,t$.

## A separate result with a wider range

Theorem 3 on pages 6–7 assumes $Ut-Vs=1$, $U\equiv V\equiv1\pmod m$ and $DU\le(m-2E+1)s$. This allows $U\le 19s/48$ uniformly. When $s=LU+R$ with $0\le R<U$, the coefficient at $Ut$ is $-2$ unless $m$ divides $R$. The note proves the exact correction and treats several consecutive coefficients.

**When the correction cannot save flatness.** Under Theorem 3, if $(p+1)/2\le L\le p-1$, take $j=p-L-1$. This gives $0\le j\le\min(p-2,L-1)$. The correction involves $[X^p]\Phi_m=0$ because the expansion through degree $p$ agrees with $(1-X^p)/(1-X)$. Thus the coefficient at $Ut+j$ is $-2$ even when $m\mid R$.

For any $p,q,r,s$ as above with $\gcd(s+1,m)=1$, this excludes at least $\lfloor(5/16-1/m)s/m\rfloor$ distinct reduced classes of $t$ modulo $ms$, all with $t\equiv s+1\pmod m$. This is a paper proof.

## Verification

The Lean file proves the uniqueness of the reciprocal indices and the signed step-one interval. The other arguments, including the full coefficient extraction, are in the note. Build the two lemmas from the repository's lean directory with `lake build Math.NumberTheory.Cyclotomic.Quinary.Neighbor`.

From this directory run `sh code/run.sh` with Python 3.9+ and a C++17 compiler. Leave assertions enabled. The script checks the four logs below with exact integer arithmetic.

| Source | Saved output | Cases |
| --- | --- | --- |
| [small.py](code/small.py) | [small.txt](code/small.txt) | 195 triples with $q<r<2pq-1$ |
| [sweep.cpp](code/sweep.cpp) | [sweep.txt](code/sweep.txt) | 75,481,552 residue and interval cases covering $r\ge 2pq-1$ |
| [examples.py](code/examples.py) | [examples.txt](code/examples.txt) | 30 direct coefficient checks using the two reciprocal series, including both signs |
| [wide.py](code/wide.py) | [wide.txt](code/wide.txt) | Direct checks with and without the correction in Theorem 3 |

Use `pdflatex -halt-on-error quinary-neighbors.tex` to rebuild the paper.
