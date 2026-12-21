import Math.NumberTheory.Cyclotomic.Quinary.Parent

/-!
# Four corners: two differences of `Φ_{mst}` at once

Let `m ≥ 2`, `D = φ(m)`, `E = m - D`, `A = Φ_m` and `ψ_m = (X^m - 1)/Φ_m`, so `deg ψ_m = E`.
Let `s < t` be primes not dividing `m`, with `s > D`, and assume the **spacing hypothesis**:
there are no integers `1 ≤ d ≤ E` and `c` with `|d t - c s| ≤ D`.

Write `F = Φ_{mst}` and `f(n)` for its coefficients (`0` at negative indices). For every
`k` and all `i, j ≤ E`, at `n = k s t + i t + j s`:

* `U = f(n) - f(n - ms) = -ψ_m(j) · [X^{ks+i}] Φ_{ms}`,
* `V = f(n) - f(n - mt) = -ψ_m(i) · [X^{kt+j}] Φ_{mt}`,
* `U - (U at n - mt) = f(n) - f(n-ms) - f(n-mt) + f(n-ms-mt) = a_m(k) ψ_m(i) ψ_m(j)`.

They come from `(X^{ms} - 1) F = Φ_{ms}(X^t) ψ_{ms}(X)`, `ψ_{ms}(X) = Φ_m(X) ψ_m(X^s)` and,
multiplying once more by `X^{mt} - 1`, `Φ_m(X^{st}) ψ_m(X^t) ψ_m(X^s) Φ_m(X)`: under the
spacing hypothesis only one term of each product reaches the exponent `n`.

**Corollary** (`four_corners_flat`). If `F` is flat, then `|U - V| ≤ 2` and `|U + V - W| ≤ 2`,
because `U - V = f(n - mt) - f(n - ms)` and `U + V - W = f(n) - f(n - ms - mt)`.

(With `H = -ψ_m = (1 - X^m)/Φ_m` and `h` its coefficients, the three values are the
`h_j [X^{ks+i}]Φ_{ms}`, `h_i [X^{kt+j}]Φ_{mt}` and `a_k h_i h_j` of the informal write-up.)

The four-corner argument is due to a model of OpenAI (posted at Café Galois); the
formalization is ours.
-/

open Polynomial Finset

namespace Quinary

namespace Corner

/-- No `b ∈ [0, D]` has the form `d u - c v` with `0 < |d| ≤ E`. -/
def Sep (D E u v : ℕ) : Prop :=
  ∀ b d c : ℤ, 0 ≤ b → b ≤ D → d ≠ 0 → |d| ≤ E → b ≠ d * u - c * v

/-- `ψ_{mu}(u j) = ψ_m(j)` when `φ(m) < u`. -/
lemma psi_mul_coeff_mul {m u : ℕ} (hm : 2 ≤ m) (hu : u.Prime) (hdiv : ¬ u ∣ m)
    (hD : m.totient < u) (j : ℕ) : (psi (m * u)).coeff (u * j) = (psi m).coeff j := by
  rw [psi_mul_prime (by omega) hu hdiv, mul_comm,
    coeff_expand_mul hu.pos _ _ (le_refl (u * j)), sum_eq_single j]
  · rw [if_pos le_rfl, Nat.sub_self, cyclotomic_coeff_zero ℤ hm, mul_one]
  · intro j' _ hj'
    split_ifs with hle
    · have h1 : j' ≤ j := Nat.le_of_mul_le_mul_left hle hu.pos
      have hlt : j' < j := lt_of_le_of_ne h1 hj'
      have h2 : u ≤ u * j - u * j' := by
        rw [← Nat.mul_sub]
        exact Nat.le_mul_of_pos_right u (by omega)
      rw [coeff_eq_zero_of_natDegree_lt (p := cyclotomic m ℤ), mul_zero]
      rw [natDegree_cyclotomic]
      omega
    · rfl
  · intro hj
    exact absurd (mem_range.2 (by have := Nat.le_mul_of_pos_left j hu.pos; omega)) hj

/-- The only term of `Φ_{mu}(X^v) ψ_{mu}(X)` that reaches `n = k u v + i v + j u`. -/
lemma corner_index {m u v k i j j' : ℕ} (hm : 2 ≤ m) (hu : u.Prime) (hdiv : ¬ u ∣ m)
    (hDv : m.totient < v) (hsep : Sep m.totient (m - m.totient) u v)
    (hj : j + m.totient ≤ m) (hle : v * j' ≤ k * u * v + i * v + j * u)
    (hne : (psi (m * u)).coeff (k * u * v + i * v + j * u - v * j') ≠ 0) :
    j' = u * k + i := by
  obtain ⟨k', b, hk', hb, he⟩ := psi_mul_support (by omega) hu hdiv hne
  have hsum : k * u * v + i * v + j * u = v * j' + (u * k' + b) := by omega
  have hz : ((k * u * v + i * v + j * u : ℕ) : ℤ) = ((v * j' + (u * k' + b) : ℕ) : ℤ) := by
    rw [hsum]
  push_cast at hz
  have hZ : (b : ℤ) = ((j : ℤ) - k') * u - ((j' : ℤ) - (u * k + i)) * v := by
    linear_combination -hz
  have hb0 : (0 : ℤ) ≤ b := by positivity
  by_cases hd : (j : ℤ) - k' = 0
  · rw [hd, zero_mul, zero_sub] at hZ
    have hbv : (b : ℤ) < v := by exact_mod_cast (by omega : b < v)
    have hv0 : (0 : ℤ) ≤ v := by positivity
    have hc : (j' : ℤ) - (u * k + i) = 0 := by
      rcases lt_trichotomy ((j' : ℤ) - (u * k + i)) 0 with h | h | h
      · have : ((j' : ℤ) - (u * k + i)) * v ≤ -1 * v :=
          mul_le_mul_of_nonneg_right (by omega) hv0
        linarith
      · exact h
      · have : 1 * (v : ℤ) ≤ ((j' : ℤ) - (u * k + i)) * v :=
          mul_le_mul_of_nonneg_right (by omega) hv0
        linarith
    have : (j' : ℤ) = u * k + i := by linarith
    exact_mod_cast this
  · exfalso
    refine hsep b ((j : ℤ) - k') ((j' : ℤ) - (u * k + i)) hb0 (by exact_mod_cast hb) hd ?_ hZ
    rw [abs_le]
    constructor <;> push_cast [Nat.cast_sub (Nat.totient_le m)] <;> omega

lemma index_eq {u v k i j : ℕ} : k * u * v + i * v + j * u - v * (u * k + i) = u * j := by
  have : k * u * v + i * v + j * u = v * (u * k + i) + u * j := by ring
  omega

lemma index_le {u v k i j : ℕ} (hv : 0 < v) : u * k + i ≤ k * u * v + i * v + j * u := by
  have h1 : u * k + i ≤ v * (u * k + i) := Nat.le_mul_of_pos_left _ hv
  have h2 : k * u * v + i * v + j * u = v * (u * k + i) + u * j := by ring
  omega

/-- **One corner.** `f(n) - f(n - mu) = -ψ_m(j) [X^{uk+i}] Φ_{mu}` at `n = kuv + iv + ju`. -/
theorem corner_one {m u v : ℕ} (hm : 2 ≤ m) (hu : u.Prime) (hv : v.Prime) (hdiv : ¬ u ∣ m)
    (hvdiv : ¬ v ∣ m * u) (hDu : m.totient < u) (hDv : m.totient < v)
    (hsep : Sep m.totient (m - m.totient) u v) (k i j : ℕ) (hj : j + m.totient ≤ m) :
    (cyclotomic (m * u * v) ℤ).coeff (k * u * v + i * v + j * u)
      - (if m * u ≤ k * u * v + i * v + j * u then
          (cyclotomic (m * u * v) ℤ).coeff (k * u * v + i * v + j * u - m * u) else 0)
      = - (psi m).coeff j * (cyclotomic (m * u) ℤ).coeff (u * k + i) := by
  have hn0 : 0 < m * u := Nat.mul_pos (by omega) hu.pos
  have hAB : cyclotomic (m * u * v) ℤ * (X ^ (m * u) - 1)
      = expand ℤ v (cyclotomic (m * u) ℤ) * psi (m * u) := by
    rw [cyclotomic_expand_eq_cyclotomic_mul hv hvdiv, ← cyclotomic_mul_psi hn0]
    ring
  have h := congrArg (fun f => f.coeff (k * u * v + i * v + j * u)) hAB
  simp only [mul_sub, mul_one, coeff_sub, coeff_mul_X_pow'] at h
  rw [coeff_expand_mul hv.pos _ _ (le_refl _), sum_eq_single (u * k + i)] at h
  · have hle : v * (u * k + i) ≤ k * u * v + i * v + j * u := by
      have : k * u * v + i * v + j * u = v * (u * k + i) + u * j := by ring
      omega
    rw [if_pos hle, index_eq, psi_mul_coeff_mul hm hu hdiv hDu] at h
    linear_combination -h
  · intro j' _ hj'
    split_ifs with hle
    · by_cases hz : (psi (m * u)).coeff (k * u * v + i * v + j * u - v * j') = 0
      · rw [hz, mul_zero]
      · exact absurd (corner_index hm hu hdiv hDv hsep hj hle hz) hj'
    · rfl
  · intro hmem
    exact absurd (mem_range.2 (Nat.lt_succ_of_le (index_le hv.pos))) hmem

/-- `U(n) = f(n) - f(n - mu)` for `F = Φ_{muv}`. -/
noncomputable def U (m u v n : ℕ) : ℤ :=
  (cyclotomic (m * u * v) ℤ).coeff n
    - (if m * u ≤ n then (cyclotomic (m * u * v) ℤ).coeff (n - m * u) else 0)

/-- **Four corners.** `U(n) - U(n - mv) = a_m(k) ψ_m(i) ψ_m(j)` at `n = kuv + iv + ju`. -/
theorem corner_four {m u v : ℕ} (hm : 2 ≤ m) (hu : u.Prime) (hv : v.Prime) (hdiv : ¬ u ∣ m)
    (hvdiv : ¬ v ∣ m * u) (hDu : m.totient < u) (hDv : m.totient < v)
    (hsep : Sep m.totient (m - m.totient) u v) (hsep' : Sep m.totient (m - m.totient) v u)
    (k i j : ℕ) (hi : i + m.totient ≤ m) (hj : j + m.totient ≤ m) :
    U m u v (k * u * v + i * v + j * u)
      - (if m * v ≤ k * u * v + i * v + j * u then
          U m u v (k * u * v + i * v + j * u - m * v) else 0)
      = (cyclotomic m ℤ).coeff k * (psi m).coeff i * (psi m).coeff j := by
  have hm0 : 0 < m := by omega
  have hn0 : 0 < m * u := Nat.mul_pos hm0 hu.pos
  set n := k * u * v + i * v + j * u with hn
  have hAB : cyclotomic (m * u * v) ℤ * (X ^ (m * u) - 1)
      = expand ℤ v (cyclotomic (m * u) ℤ) * psi (m * u) := by
    rw [cyclotomic_expand_eq_cyclotomic_mul hv hvdiv, ← cyclotomic_mul_psi hn0]
    ring
  have hQ : cyclotomic (m * u) ℤ * (X ^ m - 1) = expand ℤ u (cyclotomic m ℤ) * psi m := by
    rw [cyclotomic_expand_eq_cyclotomic_mul hu hdiv, ← cyclotomic_mul_psi hm0]
    ring
  have hG : cyclotomic (m * u * v) ℤ * (X ^ (m * u) - 1) * (X ^ (m * v) - 1)
      = expand ℤ v (expand ℤ u (cyclotomic m ℤ) * psi m) * psi (m * u) := by
    rw [hAB, ← hQ, map_mul, map_sub, map_pow, expand_X, map_one, ← pow_mul, mul_comm v m]
    ring
  -- the left side is the coefficient of the product
  have hL : (cyclotomic (m * u * v) ℤ * (X ^ (m * u) - 1) * (X ^ (m * v) - 1)).coeff n
      = U m u v n - (if m * v ≤ n then U m u v (n - m * v) else 0) := by
    simp only [mul_sub, mul_one, coeff_sub, coeff_mul_X_pow', U]
    split_ifs <;> ring
  rw [← hL, hG, coeff_expand_mul hv.pos _ _ (le_refl n), sum_eq_single (u * k + i)]
  · have hle : v * (u * k + i) ≤ n := by
      have : n = v * (u * k + i) + u * j := by rw [hn]; ring
      omega
    rw [if_pos hle, hn, index_eq, psi_mul_coeff_mul hm hu hdiv hDu]
    -- the inner coefficient
    rw [coeff_expand_mul hu.pos _ _ (le_refl (u * k + i)), sum_eq_single k]
    · rw [if_pos (by omega), show u * k + i - u * k = i by omega]
    · intro w _ hw
      split_ifs with hle'
      · by_cases hz : (psi m).coeff (u * k + i - u * w) = 0
        · rw [hz, mul_zero]
        · exfalso
          have hdeg := le_natDegree_of_ne_zero hz
          have hψ := psi_natDegree hm0
          have hwk : w ≤ k ∨ k < w := le_or_gt w k
          -- `u (k - w) = i' - i`, a nonzero multiple of `u` of size at most `E`
          set i' := u * k + i - u * w with hi'
          have hrel : (i' : ℤ) - i = u * ((k : ℤ) - w) := by
            have : i' + u * w = u * k + i := by omega
            have hc : ((i' + u * w : ℕ) : ℤ) = ((u * k + i : ℕ) : ℤ) := by rw [this]
            push_cast at hc
            linear_combination hc
          have hne : (i' : ℤ) - i ≠ 0 := by
            rw [hrel]
            have : (k : ℤ) - w ≠ 0 := by omega
            exact mul_ne_zero (by exact_mod_cast hu.ne_zero) this
          refine hsep' 0 ((i' : ℤ) - i) (((k : ℤ) - w) * v) le_rfl (by positivity) hne ?_ ?_
          · rw [abs_le]
            constructor <;> push_cast [Nat.cast_sub (Nat.totient_le m)] <;> omega
          · rw [hrel]
            ring
      · rfl
    · intro hk
      exact absurd (mem_range.2 (by have := Nat.le_mul_of_pos_left k hu.pos; omega)) hk
  · intro j' _ hj'
    split_ifs with hle
    · by_cases hz : (psi (m * u)).coeff (n - v * j') = 0
      · rw [hz, mul_zero]
      · exact absurd (corner_index hm hu hdiv hDv hsep hj hle hz) hj'
    · rfl
  · intro hmem
    exact absurd (mem_range.2 (Nat.lt_succ_of_le (index_le hv.pos))) hmem

/-! ## The spacing hypothesis -/

/-- No `1 ≤ d ≤ E` and `c` with `|d t - c s| ≤ D`. -/
def Spacing (D E s t : ℕ) : Prop :=
  ∀ d c : ℤ, 1 ≤ d → d ≤ E → (D : ℤ) < |d * t - c * s|

lemma sep_of_spacing {D E s t : ℕ} (hsp : Spacing D E s t) : Sep D E t s := by
  intro b d c hb hbD hd hdE heq
  rw [abs_le] at hdE
  rcases lt_or_gt_of_ne hd with hneg | hpos
  · have := hsp (-d) (-c) (by omega) (by linarith)
    rw [show -d * (t : ℤ) - -c * s = -(d * t - c * s) by ring, ← heq, abs_neg,
      abs_of_nonneg hb] at this
    linarith
  · have := hsp d c (by omega) hdE.2
    rw [← heq, abs_of_nonneg hb] at this
    linarith

lemma sep_of_spacing' {D E s t : ℕ} (hsp : Spacing D E s t) (hDs : D < s) (hst : s < t) :
    Sep D E s t := by
  -- a relation `|d s - c t| ≤ D` with `1 ≤ d ≤ E` forces `1 ≤ c ≤ d`
  have key : ∀ d c : ℤ, 1 ≤ d → d ≤ E → |d * s - c * t| ≤ D → False := by
    intro d c hd1 hdE h
    rw [abs_le] at h
    have hs0 : (D : ℤ) < s := by exact_mod_cast hDs
    have hst' : (s : ℤ) < t := by exact_mod_cast hst
    have hc1 : 1 ≤ c := by
      by_contra hc
      have : c * (t : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) (by positivity)
      have : (s : ℤ) ≤ d * s := le_mul_of_one_le_left (by positivity) hd1
      linarith
    have hcd : c ≤ d := by
      by_contra hc
      have h1 : (d + 1) * (t : ℤ) ≤ c * t := mul_le_mul_of_nonneg_right (by omega) (by positivity)
      have h2 : d * (s : ℤ) ≤ d * t := mul_le_mul_of_nonneg_left hst'.le (by omega)
      linarith
    have h4 := hsp c d hc1 (by omega)
    rw [abs_sub_comm] at h4
    linarith [abs_le.2 h]
  intro b d c hb hbD hd hdE heq
  rw [abs_le] at hdE
  rcases lt_or_gt_of_ne hd with hneg | hpos
  · refine key (-d) (-c) (by omega) (by linarith) ?_
    rw [show -d * (s : ℤ) - -c * t = -(d * s - c * t) by ring, ← heq, abs_neg, abs_of_nonneg hb]
    exact hbD
  · refine key d c (by omega) hdE.2 ?_
    rw [← heq, abs_of_nonneg hb]
    exact hbD

/-! ## The theorem -/

/-- **The corner theorem.** Let `m ≥ 2`, `D = φ(m)`, `E = m - D`, primes `s < t` not dividing
`m`, `s > D`, and the spacing hypothesis. For every `k` and `i, j ≤ E`, at
`n = k s t + i t + j s`, with `F = Φ_{mst}`:
`f(n) - f(n - ms) = -ψ_m(j) [X^{ks+i}]Φ_{ms}`, `f(n) - f(n - mt) = -ψ_m(i) [X^{kt+j}]Φ_{mt}`
and `f(n) - f(n - ms) - f(n - mt) + f(n - ms - mt) = a_m(k) ψ_m(i) ψ_m(j)`. -/
theorem four_corners {m s t : ℕ} (hm : 2 ≤ m) (hs : s.Prime) (ht : t.Prime) (hsm : ¬ s ∣ m)
    (htm : ¬ t ∣ m) (hst : s < t) (hDs : m.totient < s)
    (hsp : Spacing m.totient (m - m.totient) s t)
    (k i j : ℕ) (hi : i + m.totient ≤ m) (hj : j + m.totient ≤ m) :
    U m s t (k * s * t + i * t + j * s) = - (psi m).coeff j * (cyclotomic (m * s) ℤ).coeff (s * k + i)
    ∧ U m t s (k * s * t + i * t + j * s)
        = - (psi m).coeff i * (cyclotomic (m * t) ℤ).coeff (t * k + j)
    ∧ U m s t (k * s * t + i * t + j * s)
        - (if m * t ≤ k * s * t + i * t + j * s then
            U m s t (k * s * t + i * t + j * s - m * t) else 0)
        = (cyclotomic m ℤ).coeff k * (psi m).coeff i * (psi m).coeff j := by
  have htms : ¬ t ∣ m * s := by
    intro h
    rcases (Nat.Prime.dvd_mul ht).1 h with h | h
    · exact htm h
    · exact hst.ne' ((Nat.prime_dvd_prime_iff_eq ht hs).1 h)
  have hsmt : ¬ s ∣ m * t := by
    intro h
    rcases (Nat.Prime.dvd_mul hs).1 h with h | h
    · exact hsm h
    · exact hst.ne ((Nat.prime_dvd_prime_iff_eq hs ht).1 h)
  have hDt : m.totient < t := by omega
  have hsepU := sep_of_spacing' hsp hDs hst
  have hsepV := sep_of_spacing hsp
  refine ⟨corner_one hm hs ht hsm htms hDs hDt hsepU k i j hj, ?_,
    corner_four hm hs ht hsm htms hDs hDt hsepU hsepV k i j hi hj⟩
  have h := corner_one hm ht hs htm hsmt hDt hDs hsepV k j i hi
  unfold U
  rw [show k * s * t + i * t + j * s = k * t * s + j * s + i * t by ring]
  exact h

/-- **Flat corollary.** If `Φ_{mst}` is flat then, with `P_s = [X^{ks+i}]Φ_{ms}` and
`P_t = [X^{kt+j}]Φ_{mt}`, both `|ψ_m(j) P_s - ψ_m(i) P_t| ≤ 2` (this is `|U - V|`) and
`|ψ_m(j) P_s + ψ_m(i) P_t + a_m(k) ψ_m(i) ψ_m(j)| ≤ 2` (this is `|U + V - W|`). -/
theorem four_corners_flat {m s t : ℕ} (hm : 2 ≤ m) (hs : s.Prime) (ht : t.Prime)
    (hsm : ¬ s ∣ m) (htm : ¬ t ∣ m) (hst : s < t) (hDs : m.totient < s)
    (hsp : Spacing m.totient (m - m.totient) s t)
    (hflat : ∀ x, |(cyclotomic (m * s * t) ℤ).coeff x| ≤ 1)
    (k i j : ℕ) (hi : i + m.totient ≤ m) (hj : j + m.totient ≤ m) :
    |(psi m).coeff j * (cyclotomic (m * s) ℤ).coeff (s * k + i)
        - (psi m).coeff i * (cyclotomic (m * t) ℤ).coeff (t * k + j)| ≤ 2
    ∧ |(psi m).coeff j * (cyclotomic (m * s) ℤ).coeff (s * k + i)
        + (psi m).coeff i * (cyclotomic (m * t) ℤ).coeff (t * k + j)
        + (cyclotomic m ℤ).coeff k * (psi m).coeff i * (psi m).coeff j| ≤ 2 := by
  obtain ⟨hU, hV, hW⟩ := four_corners hm hs ht hsm htm hst hDs hsp k i j hi hj
  set n := k * s * t + i * t + j * s
  have hF : ∀ x, |(cyclotomic (m * t * s) ℤ).coeff x| ≤ 1 := by
    rw [mul_right_comm m t s]; exact hflat
  unfold U at hU hV hW
  rw [mul_right_comm m t s] at hV
  have h0 := abs_le.1 (hflat n)
  constructor
  · rw [abs_le]
    split_ifs at hU hV with h1 h2 h2
    · have := abs_le.1 (hflat (n - m * s)); have := abs_le.1 (hflat (n - m * t))
      constructor <;> linarith
    · have := abs_le.1 (hflat (n - m * s)); constructor <;> linarith
    · have := abs_le.1 (hflat (n - m * t)); constructor <;> linarith
    · constructor <;> linarith
  · rw [abs_le]
    split_ifs at hU hV hW with h1 h2 h3 h4 <;>
    (have := abs_le.1 (hflat (n - m * t - m * s)); constructor <;> linarith)

end Corner

end Quinary
