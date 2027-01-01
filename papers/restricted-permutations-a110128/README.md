# A proof of Kauers's recurrence for A110128

Joris Esch · [ORCID 0009-0000-3627-4597](https://orcid.org/0009-0000-3627-4597) · Preprint · 1 January 2027

[Read the paper (PDF)](a110128.pdf) · [LaTeX](a110128.tex) · [Code and data](checks/)

Let $a(n)$ be the number of permutations $\pi$ of $\{1,\dots,n\}$ with
$|\pi(i+2)-\pi(i)|\ne2$ for every $i$. This is [A110128](https://oeis.org/A110128):
1, 1, 2, 4, 16, 44, 200, 1288, 9512, 78652, …

Kauers guessed from 600 terms a linear recurrence of order 24 and degree 64 for $a(n)$.
[Spahn and Zeilberger](https://arxiv.org/abs/2211.02550) asked for a rigorous proof
(their Challenge 2′). The paper proves the recurrence for every $0\le n$.

## Status

| Part | How it is proved |
| --- | --- |
| $a(n)$ as the value of an explicit polynomial (Section 1) | By hand |
| 44 polynomial identities and the linear algebra over $\mathbb Q(k)$ (Sections 2 to 4) | Exact computer check, [verify.py](checks/verify.py) |
| Formal proof in Lean | None |
| Independent review | Not yet |

## Reproducing the results

Run these commands from this directory. The check needs the package `python-flint`
and takes about three minutes.

```sh
pip install python-flint
python3 -B checks/verify.py
pdflatex -no-shell-escape -halt-on-error a110128.tex
pdflatex -no-shell-escape -halt-on-error a110128.tex
```

See [the notes on the checks](checks/) for the data files.

Anthropic Claude (Opus 5.5) contributed substantially to the mathematics, code and
writing.
