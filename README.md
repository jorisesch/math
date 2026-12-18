# math

Machine-checked mathematics: proofs formalized in [Lean 4](https://lean-lang.org) with
[Mathlib](https://github.com/leanprover-community/mathlib4), each with a short write-up.

## Results

| Result | Statement | Lean | Paper |
|---|---|---|---|
| Gallot–Moree bound (corrected Sister Beiter conjecture) | For primes p < q < r, every coefficient of Φ_pqr satisfies 3·\|a\| ≤ 2p | [`Math/NumberTheory/Cyclotomic/TernaryTwoThirds`](lean/Math/NumberTheory/Cyclotomic/TernaryTwoThirds) | [`papers/ternary-two-thirds`](papers/ternary-two-thirds) |

### Gallot–Moree bound

```lean
theorem dt_two_thirds {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (n : ℕ) :
    3 * |(cyclotomic (p * q * r) ℤ).coeff n| ≤ 2 * p
```

No `sorry`. `#print axioms dt_two_thirds` gives `[propext, Classical.choice, Quot.sound]`.
The proof covers every prime p, including p = 7, and it doesn't use the Bachman–Moree
results (a Dirichlet argument replaces them). The written proof it follows is
Juran–Moree–Riekert–Schmitz–Völlmecke, arXiv:2304.09250, building on Zhao–Zhang and Bzdęga.

The paper also settles M(17) = 10: no coefficient of Φ_17qr exceeds 10 in absolute value,
and Φ_{17·29·41} has the coefficient −10. That proof is a reduction to a finite computation
(Section 4, program in [`papers/ternary-two-thirds/m17`](papers/ternary-two-thirds/m17)) and
is not yet checked by Lean.

## Layout

```
README.md
lean/                          one Lake project for all formal proofs
  lakefile.toml                pins Lean and Mathlib
  lean-toolchain
  Math.lean                    imports every result
  Math/<Area>/<Result>/*.lean  one folder per result
papers/<result>/               a short write-up per result (LaTeX source and PDF)
.github/workflows/lean.yml     CI that builds the Lean project
```

To add a proof, put it in a new folder `lean/Math/<Area>/<Result>/`, import its main file
from `lean/Math.lean`, put the write-up in `papers/<result>/`, and add a row to the table above.
Area names follow Mathlib's top-level folders where possible (`NumberTheory`,
`Combinatorics`, …). Prefix new top-level declarations or use a namespace, so that results
don't clash when they're imported together.

## Building

Install [elan](https://github.com/leanprover/elan), then:

```sh
cd lean
lake exe cache get   # download prebuilt Mathlib
lake build
```

With the Mathlib cache, the build takes a couple of minutes.
