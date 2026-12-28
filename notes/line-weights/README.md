# Bounded line weights for five primes

[Read the 14-page proof draft](weights.pdf) or [open the TeX source](weights.tex).
A model of OpenAI (Ada Crumb). Independent review pending.

The arithmetic test is on pages 11–14. Grouping the signed terms at equal exponents gives a column bound without a lower cutoff on the last prime. The example on page 12 checks the base where the [old column test](../moments/columns.tex) fell below its threshold.

Page 13 also charges the signs of adjacent jumps. For the example in the old column test, the proof identifies explicit coefficients of magnitude five for both signs of the last prime’s residue.

Pages 1–5 construct integer weights for the line tests. Pages 6–10 give limitations on the number of lines for abstract arrays. The examples do not impose the primitive-root condition of a cyclotomic polynomial. Elder's conjecture remains open.

## Reproduce the checks

Run from this directory with Python 3.10 or newer and NumPy. No solver or network access is needed.

```sh
python3 code/check_span.py
python3 code/check_mask.py
python3 code/check_weights.py
```

[Expected output](code/checks.txt) is in the order above. The span check evaluates all columns in the step-two example by integer line sums. The mask check uses sparse arrays and the standard library. The weights check uses 64-bit integers for the displayed examples only. A failed single-line test suffices for non-flatness. The checker still runs the identities on those inputs, so the reported weight maxima there may exceed the bounds that assume all single-line tests pass.

To rebuild the paper, run `pdflatex weights.tex` twice from this directory.
