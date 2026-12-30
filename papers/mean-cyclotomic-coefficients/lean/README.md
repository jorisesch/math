# Lean verification of the growth results

The formal sequence is the finite divisor sum of [A086811](https://oeis.org/A086811)
divided by $n\prod_{p\le n}(p+1)$ for $n\ge 2$. The proof covers every
auxiliary prime $q>n$. The identification with the limiting average uses
[Gallot, Moree and Hommersom, Theorem 4](https://arxiv.org/abs/0803.2483)
outside Lean.

[Section 3.1](../two-sided.pdf#page=4) proves the generating-function
identity for both means. In Lean the all-order series uses a finite sum
with the extra multiplicity restricted to $t\le N$. Its first $N$
coefficients are exact. The [partial-sum identity and tail bound](standalone/LowerReduction.lean#L1804-L1845)
justify the evaluation at complex arguments for $N=m^6$.

- [UnboundedAbove.lean](standalone/UnboundedAbove.lean#L1407) proves
  `MeanGrowth.unbounded_above`. For every real $B$ and natural $K$ there is
  an $n\ge K$ with $e_n>B$.
- [LowerReduction.lean](standalone/LowerReduction.lean#L1918) proves the
  analogous statement with $e_n<B$ assuming [`ComplexGap`](standalone/LowerReduction.lean#L1873).
  This hypothesis asks whether the finite generating function can have
  a sufficiently large modulus at a complex point compared with its value
  at a positive real radius.
- [`large_preferred_term`](standalone/LowerReduction.lean#L1429) proves an
  unconditional growth bound on one contribution. The full sum needs
  control of cancellation and uniform estimates for the other products.
  [`EighthEstimate`](standalone/LowerReduction.lean#L2048) and
  [`RelativeEstimate`](standalone/LowerReduction.lean#L2137) are sufficient
  conditions. Both remain open.

[Appendices A and B](../two-sided.pdf#page=15) explain the scope.
The sharp growth rates and the squarefree means are outside these checks.

## Verification

Use the Lean and Mathlib revisions in [verification.txt](verification.txt).
Set `proofs` to the absolute path of this directory. Run the files separately
in a Mathlib project because they share declarations.

```sh
python3 -B "$proofs/sanity.py"
lake env lean "$proofs/standalone/UnboundedAbove.lean"
lake env lean "$proofs/standalone/LowerReduction.lean"
```

The verification log also records the original modular build. The standalone
files each import only Mathlib. The upstream definitions are credited to
Sudharsan Rajendiran. The reduction at degree 3076 is by
[@jorisesch](https://github.com/jorisesch) with AI assistance.
OpenAI Codex (GPT-6) contributed to the proofs, code and exposition.
