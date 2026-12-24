# Variable jumps and a pairing test for quinary flatness

[Six-page PDF](quinary-jump.pdf) · [TeX](quinary-jump.tex) · [Jump examples](code/results.txt) · [Counts and witnesses](code/counts.txt)

Let $5\le p<q<r<s<t$ be primes, $M=pqrs$, $E=M-\varphi(M)$.
Take positive integers $a,u,b$ with $u<p$, $\gcd(a,u)=1$ and $at\pm u=bM$.

* **Theorem 1 (paper proof).** If $s\equiv\pm1\pmod{pqr}$, $3a\le p$ and $u+2a\le p+1$, then $\Phi_{Mt}$ is non-flat. The proof uses the locations of coefficients in [Esch's earlier paper](../quinary-pm-one/quinary-pm-one.pdf).
* **Theorem 2 (Lean).** If $2\le a$, $3a\le p$ and $q\equiv\pm a\pmod p$, then $\Phi_{Mt}$ is non-flat. The signs are independent. The theorem allows arbitrary $r,s$ in the stated prime ordering.
* **Theorem 3 and the pairing rule (Lean).** For $t>E$, there is one finite test per pair of opposite unit residues. In each column, split every integer into copies of its sign. Consecutive pairs starting at positions 1, 3, 5, … must cancel. For $s<t\le E$ use the actual offsets separately.

The pairing rule also connects to the [sign constraints note](../moments/signs.pdf), which studies the rank of the sign equations and gives explicit odd collections of pairs.

The example $M=5\cdot11\cdot37\cdot53$ excludes every prime $t>53$. With the three-prime control $5\cdot19\cdot191$, the fourth-prime classes $\pm1$ survive. The counts are exact Python computations. The general conjecture remains open.

## Lean files

All the results below are in namespace `Quinary.Jump`. The paper uses $H=-\psi_M$.

| Source | Statements |
| --- | --- |
| [VariableJump](../../lean/Math/NumberTheory/Cyclotomic/Quinary/VariableJump.lean) | `jump` gives the two actual coefficients, and `nonflat` turns them into an obstruction. |
| [JumpFamily](../../lean/Math/NumberTheory/Cyclotomic/Quinary/JumpFamily.lean) | `family` proves Theorem 2, including the case $r<q+p$. |
| [JumpClasses](../../lean/Math/NumberTheory/Cyclotomic/Quinary/JumpClasses.lean) | `finite_test`, `support_test`, `grouped` give the exact offset and residue tests. |
| [JumpPairs](../../lean/Math/NumberTheory/Cyclotomic/Quinary/JumpPairs.lean) | `pairing` proves the equivalence for all columns. Lean allows one unpaired final sign in a truncated list. The paper proves full columns have even length. |

From the repository root, with the pinned Lean toolchain installed, run

```sh
cd lean
lake exe cache get
lake build Math.NumberTheory.Cyclotomic.Quinary.JumpFamily Math.NumberTheory.Cyclotomic.Quinary.JumpPairs
```

## Reproduce the paper and checks

From this directory, with pdfLaTeX and Python 3.9 or later, run

```sh
pdflatex -halt-on-error quinary-jump.tex
pdflatex -halt-on-error quinary-jump.tex
python3 code/check.py | diff - code/results.txt
python3 code/count.py | diff - code/counts.txt
```

Use the default Python settings with assertions enabled. Both scripts use only the standard library. The examples include two direct expansions of the five-prime divisor product. The counting script also checks each of the 43 exceptional small-prime witnesses by direct expansion.
