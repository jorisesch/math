# Neighboring supports in quinary cyclotomics

[Five-page note](quinary-neighbors.pdf) · [TeX](quinary-neighbors.tex) · [Two Lean lemmas](../../lean/Math/NumberTheory/Cyclotomic/Quinary/Neighbor.lean) · [Verification code](code/)

Let $5\le p<q<r<s<t$ be primes. Put $m=pqr$, $D=\varphi(m)$ and $E=m-D$.

**Both results assume** positive integers $U,V$ with

$$Ut-Vs=\pm1,\qquad m\mid V,\qquad E<U,\qquad DU<s.$$

These conditions let us read every interior interval of a signed sequence, up to a possible sign, as a coefficient of $\Phi_{mst}$. Even if the fixed pairs cancel, two neighboring equal signs can now witness non-flatness.

* **Symbolic result.** Under those conditions, non-flatness follows if $t\equiv\pm1\pmod m$, or if $r>(p-1)(q-1)$ and $t\equiv\pm1\pmod{qr}$.
* **Computer-assisted result.** Under the same displayed conditions, $pq\le100$ suffices for every $r>q$. The proof groups the circular orders by Farey intervals with denominators at most $(p-1)(q-1)$. There is no upper bound on $r$.
* **Open.** The classification is a sufficient obstruction. Its success for the seven pairs does not establish the general conjecture or deal with all $s,t$.

## Verification

The Lean file proves the uniqueness of the reciprocal indices and the signed step-one interval. The other arguments, including the full coefficient extraction, are in the note. Build the two lemmas from the repository's lean directory with `lake build Math.NumberTheory.Cyclotomic.Quinary.Neighbor`.

From this directory run `sh code/run.sh` with Python 3.9+ and a C++17 compiler. Leave assertions enabled. The script checks the three logs below with exact integer arithmetic.

| Source | Saved output | Cases |
| --- | --- | --- |
| [small.py](code/small.py) | [small.txt](code/small.txt) | 195 triples with $q<r<2pq-1$ |
| [sweep.cpp](code/sweep.cpp) | [sweep.txt](code/sweep.txt) | 75,481,552 residue and interval cases covering $r\ge 2pq-1$ |
| [examples.py](code/examples.py) | [examples.txt](code/examples.txt) | 30 direct coefficient checks using the two reciprocal series, including both signs |

Use `pdflatex -halt-on-error quinary-neighbors.tex` to rebuild the paper.
