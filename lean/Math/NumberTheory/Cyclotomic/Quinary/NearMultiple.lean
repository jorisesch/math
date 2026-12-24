import Math.NumberTheory.Cyclotomic.Quinary.PairsShift

/-!
# Near multiples: `t = l s ± e` (Proposition 4A.6g)

For `m ≥ 2`, primes `s < t` with `s ∤ m`, `t ∤ ms` and `φ(m) < s`, write `t = l s + e` or
`t = l s - e` with `0 < e < s`. Below `st`, at `N = l s + x` with `x < s`, the class formula of
`Φ_{ms·t}` has at most two terms, and `ψ_{ms}((L s + x) mod ms) = ψ_m(L mod m) a_m(x)`
(`Window.psi_mul_prime_split`). With `g_i = [Y^i] 1/Φ_m = -ψ_m(i mod m)`:

* `coeff_near_plus` (`t = l s + e`): `[X^{ls+x}] Φ_mst = g_l a_x + g_1 a_{x-e}`
  (`a_y = 0` for `y < 0`);
* `coeff_near_minus` (`t = l s - e`, `x + e < s`): `[X^{ls+x}] Φ_mst = g_l a_x + g_1 a_{x+e}`.
  (For `x + e ≥ s` a third term `g_1 g_1 a_{x+e-s}` appears.)
* `not_flat_near` (`m = pqr`, `3 ≤ p`): a coefficient `±2`, so `Φ_pqrst` is not flat, when
  `g_l = -1` and `e < p`, or `g_l = 1` and `e = q`. No congruence condition on `s, t` mod `m`.

Notes: notes/coordinated-proof/README.md, Proposition 4A.6g.
-/

open Polynomial Finset

namespace Quinary.Window

/-- `ψ_{ms}((L s + x) mod ms) = ψ_m(L mod m) a_m(x)` for `x < s`, `φ(m) < s`. -/
lemma psi_ms_mod {m s : ℕ} (hm : 2 ≤ m) (hs : s.Prime) (hsm : ¬ s ∣ m) (hD : m.totient < s)
    (L : ℕ) {x : ℕ} (hx : x < s) :
    (psi (m * s)).coeff ((L * s + x) % (m * s))
      = (cyclotomic m ℤ).coeff x * (psi m).coeff (L % m) := by
  have hmod : (L * s + x) % (m * s) = (L % m) * s + x := by
    have h1 : L * s + x = (L % m) * s + x + m * s * (L / m) := by
      have := Nat.mod_add_div L m
      nlinarith
    have h2 : (L % m) * s + x < m * s := by
      have := Nat.mod_lt L (by omega : 0 < m)
      have : (L % m + 1) * s ≤ m * s := Nat.mul_le_mul_right s this
      nlinarith
    rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2]
  rw [hmod, psi_mul_prime_split (by omega) hs hsm hD _ hx]

/-- `a_{ms}(1) = -ψ_m(1)`. -/
lemma coeff_ms_one {m s : ℕ} (hm : 2 ≤ m) (hs : s.Prime) (hsm : ¬ s ∣ m) :
    (cyclotomic (m * s) ℤ).coeff 1 = -(psi m).coeff 1 := by
  have h := class_formula hm hs hsm 0 1 hs.one_lt
  rw [Nat.mul_zero, zero_add] at h
  rw [h, sum_range_one, cyclotomic_coeff_zero ℤ hm]
  simp [Nat.mod_eq_of_lt (by omega : 1 < m)]

/-- **Near multiples, `t = l s + e`.** For `x < s`:
`[X^{ls+x}] Φ_mst = -ψ_m(l mod m) a_m(x) - [e ≤ x] ψ_m(1) a_m(x - e)`. -/
theorem coeff_near_plus {m s t l e x : ℕ} (hm : 2 ≤ m) (hs : s.Prime) (ht : t.Prime)
    (hsm : ¬ s ∣ m) (htm : ¬ t ∣ m * s) (hD : m.totient < s) (hst : s < t) (hte : t = l * s + e)
    (hes : e < s) (hx : x < s) :
    (cyclotomic (m * s * t) ℤ).coeff (l * s + x)
      = -((cyclotomic m ℤ).coeff x * (psi m).coeff (l % m))
        - (if e ≤ x then (psi m).coeff 1 * (cyclotomic m ℤ).coeff (x - e) else 0) := by
  have hms : 2 ≤ m * s := by nlinarith [hs.two_le]
  have hmsc0 : (cyclotomic (m * s) ℤ).coeff 0 = 1 := cyclotomic_coeff_zero ℤ hms
  by_cases hex : e ≤ x
  · rw [if_pos hex]
    have h := class_formula hms ht htm 1 (x - e) (by omega)
    rw [show t * 1 + (x - e) = l * s + x by omega] at h
    rw [h, sum_range_succ, sum_range_one, hmsc0, coeff_ms_one hm hs hsm, Nat.sub_zero,
      Nat.sub_self, Nat.mul_zero, zero_add, show t * 1 + (x - e) = l * s + x by omega,
      psi_ms_mod hm hs hsm hD l hx,
      show x - e = 0 * s + (x - e) by ring, psi_ms_mod hm hs hsm hD 0 (by omega), Nat.zero_mod,
      psi_coeff_zero hm]
    ring
  · rw [if_neg hex]
    have h := class_formula hms ht htm 0 (l * s + x) (by omega)
    rw [Nat.mul_zero, zero_add] at h
    rw [h, sum_range_one, hmsc0, Nat.sub_zero, Nat.mul_zero, zero_add, psi_ms_mod hm hs hsm hD l hx]
    ring

/-- **Near multiples, `t = l s - e`.** For `x + e < s`:
`[X^{ls+x}] Φ_mst = -ψ_m(l mod m) a_m(x) - ψ_m(1) a_m(x + e)`. -/
theorem coeff_near_minus {m s t l e x : ℕ} (hm : 2 ≤ m) (hs : s.Prime) (ht : t.Prime)
    (hsm : ¬ s ∣ m) (htm : ¬ t ∣ m * s) (hD : m.totient < s) (hst : s < t) (hte : t + e = l * s)
    (hxe : x + e < s) :
    (cyclotomic (m * s * t) ℤ).coeff (l * s + x)
      = -((cyclotomic m ℤ).coeff x * (psi m).coeff (l % m))
        - (psi m).coeff 1 * (cyclotomic m ℤ).coeff (x + e) := by
  have hms : 2 ≤ m * s := by nlinarith [hs.two_le]
  have hmsc0 : (cyclotomic (m * s) ℤ).coeff 0 = 1 := cyclotomic_coeff_zero ℤ hms
  have h := class_formula hms ht htm 1 (x + e) (by omega)
  rw [show t * 1 + (x + e) = l * s + x by omega] at h
  rw [h, sum_range_succ, sum_range_one, hmsc0, coeff_ms_one hm hs hsm, Nat.sub_zero,
    Nat.sub_self, Nat.mul_zero, zero_add, show t * 1 + (x + e) = l * s + x by omega,
    psi_ms_mod hm hs hsm hD l (by omega),
    show x + e = 0 * s + (x + e) by ring, psi_ms_mod hm hs hsm hD 0 hxe, Nat.zero_mod,
    psi_coeff_zero hm]
  ring

/-- `a_pqr(x) = 1` for `x < p`. -/
lemma apqr_lt_p {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q)
    (hqr : q < r) {x : ℕ} (hx : x < p) : (cyclotomic (p * q * r) ℤ).coeff x = 1 := by
  have hpq' : p < p * q := by nlinarith [hq.two_le]
  rw [apqr_lt_r hp hq hr hpq hqr (by omega), Nat.mod_eq_of_lt (by omega),
    psi_pq_coeff hp hq (by omega), if_neg (by omega), if_pos hx]; ring

/-- `a_pqr(q) = -1`. -/
lemma apqr_q {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q)
    (hqr : q < r) : (cyclotomic (p * q * r) ℤ).coeff q = -1 := by
  have hpq' : q + p ≤ p * q := by
    have := hp.two_le; have := hq.two_le; nlinarith
  have hp2 := hp.two_le
  rw [apqr_lt_r hp hq hr hpq hqr hqr, Nat.mod_eq_of_lt (by omega),
    psi_pq_coeff hp hq (by omega), if_pos (by omega), if_neg (by omega)]; ring

/-- **Proposition 4A.6g for `m = pqr`.** Let `3 ≤ p < q < r < s < t` be primes with
`φ(pqr) < s`, and `t = l s ± e` with `0 < e < s`. If `ψ_pqr(l mod pqr) = 1` (`g_l = -1`) and
`e < p`, or `ψ_pqr(l mod pqr) = -1` (`g_l = 1`) and `e = q`, then `Φ_pqrst` has a coefficient
`±2`: at `X^{ls+e}` resp. `X^{ls+q}` (`t = ls + e`), at `X^{ls}` (`t = ls - e`). -/
theorem not_flat_near {p q r s t l e : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (ht : t.Prime) (hp3 : 3 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hst : s < t) (hD : (p * q * r).totient < s) (hes : e < s)
    (hte : t = l * s + e ∨ t + e = l * s)
    (hcase : ((psi (p * q * r)).coeff (l % (p * q * r)) = 1 ∧ 1 ≤ e ∧ e < p)
      ∨ ((psi (p * q * r)).coeff (l % (p * q * r)) = -1 ∧ e = q)) :
    ¬ ∀ x, |(cyclotomic (p * q * r * s * t) ℤ).coeff x| ≤ 1 := by
  intro hflat
  have hm2 : 2 ≤ p * q * r := two_le_mul3 hp hq hr
  have hsm : ¬ s ∣ p * q * r := not_dvd_of_prime_gt hp hq hr hs (by omega) (by omega) hrs
  have htm : ¬ t ∣ p * q * r * s := by
    intro h
    rcases (Nat.Prime.dvd_mul ht).1 h with h | h
    · exact not_dvd_of_prime_gt hp hq hr ht (by omega) (by omega) (by omega) h
    · exact absurd (Nat.le_of_dvd hs.pos h) (by omega)
  have hψ1 := psi_pqr_one hp hq hr hp3 hpq hqr
  have ha0 := apqr_lt_p hp hq hr hpq hqr (x := 0) (by omega)
  have haq := apqr_q hp hq hr hpq hqr
  have two : ∀ N, |(cyclotomic (p * q * r * s * t) ℤ).coeff N| ≤ 1 → (cyclotomic (p * q * r * s * t) ℤ).coeff N ≠ -2 ∧ (cyclotomic (p * q * r * s * t) ℤ).coeff N ≠ 2 := by
    intro N h; constructor <;> intro h2 <;> rw [h2] at h <;> norm_num at h
  rcases hte with hte | hte <;> rcases hcase with ⟨hl, he1, hep⟩ | ⟨hl, rfl⟩
  · have hae := apqr_lt_p hp hq hr hpq hqr hep
    have h := coeff_near_plus hm2 hs ht hsm htm hD hst hte hes hes (x := e)
    rw [if_pos le_rfl, Nat.sub_self, hl, hψ1, hae, ha0] at h
    exact (two _ (hflat _)).1 (by rw [h]; norm_num)
  · have h := coeff_near_plus hm2 hs ht hsm htm hD hst hte hes hes (x := e)
    rw [if_pos le_rfl, Nat.sub_self, hl, hψ1, haq, ha0] at h
    exact (two _ (hflat _)).1 (by rw [h]; norm_num)
  · have hae := apqr_lt_p hp hq hr hpq hqr hep
    have h := coeff_near_minus hm2 hs ht hsm htm hD hst hte (x := 0) (by omega)
    rw [zero_add, hl, hψ1, hae, ha0, add_zero] at h
    exact (two _ (hflat _)).1 (by rw [h]; norm_num)
  · have h := coeff_near_minus hm2 hs ht hsm htm hD hst hte (x := 0) (by omega)
    rw [zero_add, hl, hψ1, haq, ha0, add_zero] at h
    exact (two _ (hflat _)).2 (by rw [h]; norm_num)

end Quinary.Window
