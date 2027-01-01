# A proof of the Kauers–Koutschan recurrence for A189281

Joris Esch · [ORCID 0009-0000-3627-4597](https://orcid.org/0009-0000-3627-4597) · Preprint · 1 January 2027

[Read the paper (PDF)](a189281.pdf) · [LaTeX](a189281.tex) · [Code and data](checks/)

Let $a(n)$ be the number of permutations $\pi$ of $\{1,\dots,n\}$ with
$\pi(i+2)-\pi(i)\ne2$ for every $i$. This is [A189281](https://oeis.org/A189281):
1, 1, 2, 5, 18, 75, 410, 2729, 20906, …

[Kauers and Koutschan](https://arxiv.org/abs/2202.07966) conjectured a linear
recurrence of order 8 and degree 11 for $a(n)$, and Zeilberger found an equivalent one
of order 13 and degree 3. [Spahn and Zeilberger](https://arxiv.org/abs/2211.02550)
asked for a rigorous proof (their Challenge 1). The paper proves both recurrences for
every $0\le n$.

## Status

| Part | How it is proved |
| --- | --- |
| $a(n)$ as the value of an explicit polynomial (Sections 3 and 4) | By hand |
| 19 polynomial identities and the linear algebra over $\mathbb Q(m)$ (Sections 5 to 7) | Exact computer check, [verify.py](checks/verify.py) |
| Formal proof in Lean | None |
| Independent review | Not yet |

## Reproducing the results

Run these commands from this directory. The first check needs the package
`python-flint`. The second uses the standard library.

```sh
pip install python-flint
python3 -B checks/verify.py
python3 -B checks/check_counts.py
pdflatex -no-shell-escape -halt-on-error a189281.tex
pdflatex -no-shell-escape -halt-on-error a189281.tex
```

See [the notes on the checks](checks/) for the data files.

Anthropic Claude (Opus 5.6) contributed substantially to the mathematics, code and
writing.
