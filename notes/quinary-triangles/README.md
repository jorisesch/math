# Two triangles with a common prime

[Read the paper](quinary-triangles.pdf) · [TeX with TikZ figures](quinary-triangles.tex) · [Companion paper on neighboring supports](../quinary-neighbors/quinary-neighbors.pdf)

Page 2 shows the two triangles and their intervals. With five vertices the left and right calculations can disagree even when every four-vertex comparison passes. Page 3 computes the labels from the polynomial, including the edge connecting 5 and 11. Pages 4–5 explain which linear tests this covers and which tables fail.

The example illustrates a known non-flat family. The general conjecture remains open. The classification counts normalized integer tables, including ones that may never arise from a polynomial.

## Reproduction

Run these commands from this directory with Python 3.9 or later and NumPy. Keep assertions enabled.

```sh
python3 -B code/ten.py --direct > /tmp/quinary-ten.txt
diff -u code/ten.txt /tmp/quinary-ten.txt
python3 -B code/partitions.py > /tmp/quinary-partitions.txt
diff -u code/partitions.txt /tmp/quinary-partitions.txt
```

The first script computes the coefficients for the entire example class in integer arithmetic. The optional `--direct` check also expands the divisor product modulo 256 at the prime 15017. The second script checks the four-prime family and enumerates the normalized tables and all 59,049 local assignments of the ten double shifts. These checks are independent of the Lean lemmas in the companion paper.

To rebuild the paper, run `pdflatex -halt-on-error quinary-triangles.tex` twice for cross-references.
