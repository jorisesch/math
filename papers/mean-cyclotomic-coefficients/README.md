# Two-sided growth of mean cyclotomic coefficients

Joris Esch · [ORCID 0009-0000-3627-4597](https://orcid.org/0009-0000-3627-4597) · Preprint · 30 December 2026

[Read the paper (PDF)](two-sided.pdf) · [LaTeX](two-sided.tex) · [Figure 1](scan.pdf) · [Proof sketch](blueprint.txt) · [Lean](lean/) · [Code and data](checks/)

Möller conjectured that every normalized mean cyclotomic coefficient $e_n$
lies between $0$ and $1/2$. Both bounds are violated. The first crossings are
$e_{3076}=-0.00313776\ldots$ and $e_{5040}=0.58556943\ldots$.
For the mean $g_n$ over squarefree orders the first crossings occur at
$2836$ and $5040$.

Section 2 presents the computations and their implications for
[A086811](https://oeis.org/A086811), [A013595](https://oeis.org/A013595),
[A013596](https://oeis.org/A013596) and [A086823](https://oeis.org/A086823).
Section 3 proves unboundedness above using a real generating function.
Section 4 gives an argument, not yet independently checked, for the order
of growth of each extreme, for $f=e,g$ and either sign $\tau=\pm1$
(Theorem 1(b)):

$$
\log\left(1+\max_{1\le n\le x}\tau f_n\right)
\asymp \frac{\sqrt{x}}{(\log x)^{1/4}} .
$$

This two-sided rate, and with it unboundedness below and infinitely many
negative means, is a claimed result: the argument awaits independent review
and is formalized only conditionally (below). What is proved is unboundedness
above, the upper estimate for both signs, and the finite violations.

## What Lean verifies

| Statement about the normalized divisor sum | Status |
| --- | --- |
| Negative at degree 3076 | [Proved in the earlier note](../../notes/a086811/) |
| Unbounded above | [Proved](lean/standalone/UnboundedAbove.lean#L1407) |
| Unbounded below | Not proved. [Proved only assuming `ComplexGap`](lean/standalone/LowerReduction.lean#L1918), an open comparison of complex and real values |

[Appendices A and B](two-sided.pdf#page=15) explain the difference.
A single large term is verified in Lean. Bounding cancellation in the
full complex sum remains open in the formalization. The link between
the finite sum and the limiting mean uses [Gallot, Moree and Hommersom,
Theorem 4](https://arxiv.org/abs/0803.2483).

## Reproducing the results

Run these commands from this directory. The Python checks use the standard
library. The supplied figure is ready for pdfLaTeX. The byline uses the
`orcidlink` package.

```sh
python3 -B checks/check_columns.py
python3 -B checks/check_growth.py
python3 -B lean/sanity.py
pdflatex -no-shell-escape -halt-on-error two-sided.tex
pdflatex -no-shell-escape -halt-on-error two-sided.tex
```

See [the computation notes](checks/) for the exact witnesses and interval
scan and [the Lean instructions](lean/) for the formal proofs.

OpenAI Codex (GPT-6) contributed substantially to the mathematics, code
and writing. The kernel identities were checked with Joris Esch,
[*Galileo: a computer algebra system in Rust*, version 0.7.11](https://github.com/cascala/galileo/blob/master/CITATION.cff) [software].
