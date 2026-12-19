# math

Machine-checked mathematics: proofs formalized in [Lean 4](https://lean-lang.org) with
[Mathlib](https://github.com/leanprover-community/mathlib4), each with a short write-up.

## Results

| Result | Statement | Lean | Paper |
|---|---|---|---|
| Gallot–Moree bound (corrected Sister Beiter conjecture) | For primes p < q < r, every coefficient of Φ_pqr satisfies 3·\|a\| ≤ 2p | [`Math/NumberTheory/Cyclotomic/TernaryTwoThirds`](lean/Math/NumberTheory/Cyclotomic/TernaryTwoThirds) | [`papers/ternary-two-thirds`](papers/ternary-two-thirds) |
| M(17) = 10 | For primes 17 < q < r, every coefficient of Φ_17qr has \|a\| ≤ 10, and 10 occurs | [`Math/NumberTheory/Cyclotomic/M17`](lean/Math/NumberTheory/Cyclotomic/M17) | [`papers/ternary-two-thirds`](papers/ternary-two-thirds) §5 |
| M(3,5) = 10, M(3,7) = 14 (four primes) | For primes 5 < r < s, every coefficient of Φ_15rs has \|a\| ≤ 10; for 7 < r < s, every coefficient of Φ_21rs has \|a\| ≤ 14; both occur | not yet (computer-assisted, C) | [`papers/quaternary-heights`](papers/quaternary-heights) |
| No flat Φ_pqrst over small or flat bases (five primes) | For odd primes p < q < r < s < t, Φ_pqrst has a coefficient outside {−1, 0, 1} whenever pqrs < 10^5, or pqrs is one of the 11 flat quaternary bases below 2.5·10^6 (all t at once) | not yet (computer-assisted, C) | [`papers/flat-quinary`](papers/flat-quinary) |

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

### M(17) = 10

```lean
theorem M17_eq_ten :
    (∀ q r n : ℕ, q.Prime → r.Prime → 17 < q → q < r →
      |(cyclotomic (17 * q * r) ℤ).coeff n| ≤ 10) ∧
    |(cyclotomic (17 * 29 * 41) ℤ).coeff 4801| = 10
```

No `sorry`. The bound is reduced by hand-checked lemmas (Kaplan's lemma, a cell argument) to a
finite check independent of q and r, which [`M17Checker.lean`](lean/M17Checker.lean) runs with
`native_decide` (about seven minutes). So `#print axioms M17_eq_ten` gives the three standard
axioms plus two `native_decide` axioms: you trust Lean's compiler as well as its kernel. Paper:
Section 5 of [`papers/ternary-two-thirds`](papers/ternary-two-thirds); an independent C scan
is in [`papers/ternary-two-thirds/m17`](papers/ternary-two-thirds/m17).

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

### M(3,5) = 10 and M(3,7) = 14

The largest coefficient of a cyclotomic polynomial with four prime factors 3·5·r·s is 10 in
absolute value (reached at 3·5·71·1039), and for 3·7·r·s it is 14 (reached at 3·7·139·4801).
The proof is an exact coefficient formula with both large primes free, proved on paper, plus a
finite search over residue and Farey-cell patterns that is independent of r and s
([`papers/quaternary-heights/code/cells.c`](papers/quaternary-heights/code/cells.c), about a
minute for (3,5) and 18 minutes for (3,7) on four cores). Not yet in Lean. The paper also gives
the best height for each class of r mod 15 and mod 21, and lower bounds and conjectures for
other (p, q).
