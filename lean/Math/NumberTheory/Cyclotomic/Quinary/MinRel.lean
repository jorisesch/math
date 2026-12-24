import Math.NumberTheory.Cyclotomic.Quinary.NearMultiple

/-!
# A coefficient from the minimal relation (Case III, Theorem 4B.1)

Let `m ≥ 2`, `D = φ(m)`, and let `s < t` be primes with `s ∤ m`, `t ∤ ms`, `D < s`. Below
`st`, the class formula of `Φ_{ms·t}` at `N = tk + c` (`k < s`, `c < t`) reads

`[X^N] Φ_mst = ∑_{j ≤ k} ψ_m(j mod m) ψ_m(Q_j mod m) a_m(R_j)`,

where `N - jt = Q_j s + R_j` with `R_j < s` (`coeff_sparse`). A term needs `R_j ≤ D`, that is,
a lattice point `(Q_j, j)` with `N - Q_j s - jt ∈ [0, D]`.

Take a relation `xs - yt = e` with `|e| ≤ D` and `y ≥ 1` least, and `N = xs + b = yt + c` with
`b, c ∈ [0, D]` (so `c - b = e`). For `0 < j < y` a term would give a relation
`(x - Q_j) s - jt = R_j - b` with `|R_j - b| ≤ D` and `j < y`; so only `j = 0` and `j = y`
remain (`coeff_min_rel`, hypothesis `hmid`):

`[X^{xs+b}] Φ_mst = g_x a_b + g_y a_c`, with `g_i = -ψ_m(i mod m)`.

If `g_x a_b = g_y a_c = ±1` this is `±2` and `Φ_mst` is not flat (`not_flat_min_rel`). No
congruence condition on `s, t` and no threshold beyond `D < s`.

Notes: notes/coordinated-proof/README.md, §4B, Theorem 4B.1.
-/

open Polynomial Finset

namespace Quinary.Window

/-- `a_{ms}(j) = -ψ_m(j mod m)` for `j < s`. -/
lemma coeff_ms_low {m s j : ℕ} (hm : 2 ≤ m) (hs : s.Prime) (hsm : ¬ s ∣ m) (hj : j < s) :
    (cyclotomic (m * s) ℤ).coeff j = -(psi m).coeff (j % m) := by
  have h := class_formula hm hs hsm 0 j hj
  rw [Nat.mul_zero, zero_add] at h
  rw [h, sum_range_one, cyclotomic_coeff_zero ℤ hm]
  simp

/-- **The class formula below `st`, in the coefficients of `Φ_m` and `ψ_m`.** -/
theorem coeff_sparse {m s t k c : ℕ} (hm : 2 ≤ m) (hs : s.Prime) (ht : t.Prime)
    (hsm : ¬ s ∣ m) (htm : ¬ t ∣ m * s) (hD : m.totient < s) (hk : k < s) (hc : c < t) :
    (cyclotomic (m * s * t) ℤ).coeff (t * k + c)
      = ∑ j ∈ range (k + 1), (psi m).coeff (j % m) * (psi m).coeff (((t * (k - j) + c) / s) % m)
          * (cyclotomic m ℤ).coeff ((t * (k - j) + c) % s) := by
  have hms : 2 ≤ m * s := by nlinarith [hs.two_le]
  rw [class_formula hms ht htm k c hc, ← sum_neg_distrib]
  refine sum_congr rfl fun j hj => ?_
  have hjs : j < s := by have := mem_range.1 hj; omega
  have hsplit : t * (k - j) + c = ((t * (k - j) + c) / s) * s + (t * (k - j) + c) % s := by
    have := Nat.div_add_mod (t * (k - j) + c) s
    linarith [mul_comm s ((t * (k - j) + c) / s)]
  rw [coeff_ms_low hm hs hsm hjs]
  conv_lhs => rw [hsplit]
  rw [psi_ms_mod hm hs hsm hD _ (Nat.mod_lt _ hs.pos)]
  ring

/-- **The coefficient at the minimal relation.** If `xs + b = yt + c` with `0 < y < s`,
`b, c ≤ φ(m)`, and no `j` with `0 < j < y` has `(yt + c - jt) mod s ≤ φ(m)`, then
`[X^{xs+b}] Φ_mst = -ψ_m(x mod m) a_m(b) - ψ_m(y mod m) a_m(c)`. -/
theorem coeff_min_rel {m s t x y b c : ℕ} (hm : 2 ≤ m) (hs : s.Prime) (ht : t.Prime)
    (hsm : ¬ s ∣ m) (htm : ¬ t ∣ m * s) (hD : m.totient < s) (hst : s < t)
    (hy0 : 0 < y) (hys : y < s) (hb : b ≤ m.totient) (hc : c ≤ m.totient)
    (hN : x * s + b = t * y + c)
    (hmid : ∀ j, 0 < j → j < y → m.totient < (t * (y - j) + c) % s) :
    (cyclotomic (m * s * t) ℤ).coeff (x * s + b)
      = -((psi m).coeff (x % m) * (cyclotomic m ℤ).coeff b)
        - (psi m).coeff (y % m) * (cyclotomic m ℤ).coeff c := by
  have hq0 : (t * (y - 0) + c) / s = x := by
    rw [Nat.sub_zero, ← hN, Nat.add_comm, Nat.add_mul_div_right _ _ hs.pos,
      Nat.div_eq_of_lt (by omega), zero_add]
  have hr0 : (t * (y - 0) + c) % s = b := by
    rw [Nat.sub_zero, ← hN, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hqy : (t * (y - y) + c) / s = 0 := by
    rw [Nat.sub_self, Nat.mul_zero, zero_add, Nat.div_eq_of_lt (by omega)]
  have hry : (t * (y - y) + c) % s = c := by
    rw [Nat.sub_self, Nat.mul_zero, zero_add, Nat.mod_eq_of_lt (by omega)]
  have hmid0 : ∑ j ∈ range (y - 1), (psi m).coeff ((j + 1) % m)
      * (psi m).coeff (((t * (y - (j + 1)) + c) / s) % m)
      * (cyclotomic m ℤ).coeff ((t * (y - (j + 1)) + c) % s) = 0 := by
    refine sum_eq_zero fun j hj => ?_
    have hj' := mem_range.1 hj
    have hR := hmid (j + 1) (by omega) (by omega)
    rw [coeff_eq_zero_of_natDegree_lt (p := cyclotomic m ℤ) (by rw [natDegree_cyclotomic]; exact hR),
      mul_zero]
  rw [hN, coeff_sparse hm hs ht hsm htm hD hys (by omega), sum_range_succ,
    show y = (y - 1) + 1 by omega, sum_range_succ', ← show y = (y - 1) + 1 by omega, hmid0,
    hq0, hr0, hqy, hry, Nat.zero_mod, psi_coeff_zero hm]
  ring

/-- **Not flat at the minimal relation.** Under the hypotheses of `coeff_min_rel`, if
`ψ_m(x mod m) a_m(b) = ψ_m(y mod m) a_m(c) ≠ 0`, then `Φ_mst` has a coefficient of absolute
value at least `2`. -/
theorem not_flat_min_rel {m s t x y b c : ℕ} (hm : 2 ≤ m) (hs : s.Prime) (ht : t.Prime)
    (hsm : ¬ s ∣ m) (htm : ¬ t ∣ m * s) (hD : m.totient < s) (hst : s < t)
    (hy0 : 0 < y) (hys : y < s) (hb : b ≤ m.totient) (hc : c ≤ m.totient)
    (hN : x * s + b = t * y + c)
    (hmid : ∀ j, 0 < j → j < y → m.totient < (t * (y - j) + c) % s)
    (hsame : (psi m).coeff (x % m) * (cyclotomic m ℤ).coeff b
      = (psi m).coeff (y % m) * (cyclotomic m ℤ).coeff c)
    (hne : (psi m).coeff (y % m) * (cyclotomic m ℤ).coeff c ≠ 0) :
    2 ≤ |(cyclotomic (m * s * t) ℤ).coeff (x * s + b)| := by
  rw [coeff_min_rel hm hs ht hsm htm hD hst hy0 hys hb hc hN hmid, hsame]
  have := Int.one_le_abs hne
  rw [show -((psi m).coeff (y % m) * (cyclotomic m ℤ).coeff c)
      - (psi m).coeff (y % m) * (cyclotomic m ℤ).coeff c
      = -(2 * ((psi m).coeff (y % m) * (cyclotomic m ℤ).coeff c)) by ring, abs_neg, abs_mul,
    show |(2 : ℤ)| = 2 from rfl]
  linarith

end Quinary.Window
