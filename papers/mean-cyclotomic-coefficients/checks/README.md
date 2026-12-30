# Computations for the preprint

Run these checks from this directory with Python 3 and assertions enabled.

```sh
python3 -B check_columns.py
python3 -B check_growth.py
python3 -B check_upper.py
```

[check_columns.py](check_columns.py) verifies the exact inequalities at 3076
and 5040 and the rounding of every entry in the table in Section 2.
Each line in [witnesses.txt](witnesses.txt) gives the degree, the exact
unnormalized mean as a rational multiple of $1/\pi^2$, and the integer
$b_n=e_n n\prod_{p\le n}(p+1)$. The exact outputs use Joris Esch,
[*Galileo: a computer algebra system in Rust*, version 0.7.11](https://github.com/cascala/galileo/blob/master/CITATION.cff) [software].
For optional tests of the coefficient tables, pass a directory containing
the OEIS files b013595.txt, b013596.txt and b086823.txt as an argument.

[check_growth.py](check_growth.py) tests the eighth-root identities and the
finite product expansion on small examples. It also checks the first
crossings and the minima from the saved intervals. [check_upper.py](check_upper.py)
checks the numerical bounds for the separate estimate concerning an even
degree at most one million with $e_n>100$.

## Figure 1 and the interval scan

The first line of [intervals.txt](intervals.txt) gives the scale $2^{66}$.
Each subsequent row lists the degree and two integer endpoints each for
$e_n$ and $g_n$, in that order. Divide the endpoints by the scale.
To regenerate the intervals with GCC or Clang and signed 128-bit integers, run

```sh
c++ -std=c++17 -O3 -pthread enclose.cpp -o enclose
./enclose 5040 > new-intervals.txt
cmp intervals.txt new-intervals.txt
```

To redraw [Figure 1](../scan.pdf), run `python3 -B figure.py` with
ReportLab and the Lato TrueType fonts available through `kpsewhich`.
Each plotted point represents the midpoint of its interval.
