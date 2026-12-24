import Math.NumberTheory.Cyclotomic.Quinary.StepShort

/-!
# Step one at and above `r` (step-one proof, "Reduction to the remaining offsets")

Setting of `StepShort.lean`. Write `C = p + q - 1`. In the row `K r ≤ z < (K + 1) r` of `Φ_pqr`
(`1 ≤ K ≤ g - 2`), `a_z = -F_{K+1}(K + c)` for `r ≡ 1` and `a_z = F_{K+1}(K + C - c)` for
`r ≡ -1` (`z = K r + c`, `row_pos`, `row_neg`), and `F_{K+1}` vanishes outside
`{0} ∪ [K + 1, K + C]` modulo `pq` (`F_support`). So a row has no two runs of `p` nonzero entries
whose starts differ by `q` (`no_two_runs`).

`not_flat_step_one_rows`: for a relation `ℓ s - t = δ` with `r ≤ |δ| + p + q` and `|δ| ≤ D`,
`Φ_mst` is not flat. Large `|δ| ≥ (g - 2) r` meet an offset `u` in row `3` with `a_u = ±1` and
`u + |δ| > D`; the others take the offsets `u ∈ b + ([0, p) ∪ [q, q + p))`, `b ∈ {0, pq}`, whose
translates by `|δ|` all lie in one row `1 ≤ K ≤ g - 2`. With `not_flat_step_one_below`, a flat
`Φ_mst` with a relation of step one has `|δ| = 1` or `pq ∣ |δ|`, `|δ| + p + q ≤ r`
(`step_one_remaining`).

Notes: notes/coordinated-proof/step-one.md.
-/

open Polynomial Finset

namespace Quinary.Window

variable {p q r s w : ℕ}

/-- **The support of `F_{K+1}`**: outside `{0} ∪ [K + 1, K + C]` modulo `pq` it vanishes. -/
lemma F_support (hp : p.Prime) (hq : q.Prime) (hpq : p < q) {K : ℕ} (hK : K + p + q ≤ p * q)
    (x : ZMod (p * q)) (hx : HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (K + 1) x ≠ 0) :
    x.val = 0 ∨ (K + 1 ≤ x.val ∧ x.val + 1 ≤ K + p + q) := by
  have : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
  by_contra h
  push_neg at h
  apply hx
  rw [← ZMod.natCast_zmod_val x, F_eq_Tz hp hq hpq hK (ZMod.val_lt x)]
  obtain ⟨y, hy⟩ : ∃ y, y = x.val := ⟨_, rfl⟩
  rw [← hy] at h ⊢
  clear hy hx
  obtain ⟨h0, h1⟩ := h
  have hyr : y ≤ K ∨ K + p + q ≤ y := by
    by_cases hc : K + 1 ≤ y
    · right; have := h1 hc; omega
    · left; omega
  clear h1
  have hp0 := hp.pos
  have hdm := Nat.div_add_mod K q
  have hml := Nat.mod_lt K hq.pos
  obtain ⟨N, hN⟩ : ∃ N, N = (K / q + 1) * q := ⟨_, rfl⟩
  have hN1 : K < N := by rw [hN, add_mul, one_mul, mul_comm]; omega
  have hN2 : N ≤ K + q := by rw [hN, add_mul, one_mul, mul_comm]; omega
  have hBz : Bz p q (K : ℤ) = Bv p q K := by simp [Bz]
  unfold Tz Ez
  rw [← hN]
  clear hN
  have c1 : ¬ (y : ℤ) = 0 := by
    intro h0; have : y = 0 := by exact_mod_cast h0
    omega
  have c2 : ¬ (y : ℤ) = ((N : ℕ) : ℤ) := by
    intro h0; have : y = N := by exact_mod_cast h0
    omega
  have c3 : ¬ ((K : ℤ) < y ∧ (y : ℤ) ≤ K + p) := by omega
  simp only [c1, c2, c3, if_false]
  by_cases c4 : (K : ℤ) < (y : ℤ) - q ∧ (y : ℤ) - q ≤ K + p
  · have : (y : ℤ) - q - p = K := by omega
    rw [if_pos c4, this, hBz]; ring
  · rw [if_neg c4]; ring

/-- `(y + j).val = (y.val + j) % n`. -/
lemma val_add_nat {n : ℕ} [NeZero n] (y : ZMod n) {j : ℕ} (hj : j < n) :
    (y + (j : ZMod n)).val = (y.val + j) % n := by
  rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt hj]

/-- A run of `p` places where `F_{K+1}` is nonzero starts in `[K + 1, K + q]`. -/
lemma run_start (hp : p.Prime) (hq : q.Prime) (hpq : p < q) {K : ℕ} (hK1 : 1 ≤ K)
    (hK : K + p + q + 1 ≤ p * q) (y : ZMod (p * q))
    (hrun : ∀ j < p, HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (K + 1)
      (y + (j : ZMod (p * q))) ≠ 0) :
    K + 1 ≤ y.val ∧ y.val ≤ K + q := by
  have : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have hS : ∀ j, j < p → (y.val + j) % (p * q) = 0
      ∨ (K + 1 ≤ (y.val + j) % (p * q) ∧ (y.val + j) % (p * q) + 1 ≤ K + p + q) := by
    intro j hj
    rw [← val_add_nat y (by omega)]
    exact F_support hp hq hpq (by omega) _ (hrun j hj)
  have hv := ZMod.val_lt y
  have h0 := hS 0 hp.pos
  rw [add_zero, Nat.mod_eq_of_lt hv] at h0
  rcases h0 with h0 | h0
  · have h1 := hS 1 hp.one_lt
    rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)] at h1
    omega
  · refine ⟨h0.1, ?_⟩
    by_contra hc
    have h1 := hS (K + p + q - y.val) (by omega)
    rw [show y.val + (K + p + q - y.val) = K + p + q by omega, Nat.mod_eq_of_lt (by omega)] at h1
    omega

/-- **No two runs**: `F_{K+1}` (`1 ≤ K ≤ g - 2`) has no two runs of `p` nonzero places whose
starts differ by `q`. -/
lemma no_two_runs (hp : p.Prime) (hq : q.Prime) (hpq : p < q) {K : ℕ} (hK1 : 1 ≤ K)
    (hK : K + p + q + 1 ≤ p * q) (y : ZMod (p * q))
    (h1 : ∀ j < p, HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (K + 1)
      (y + (j : ZMod (p * q))) ≠ 0)
    (h2 : ∀ j < p, HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (K + 1)
      (y + (q : ZMod (p * q)) + (j : ZMod (p * q))) ≠ 0) : False := by
  have : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have hq2 : 2 * q ≤ p * q := Nat.mul_le_mul_right q hp.two_le
  have ha := run_start hp hq hpq hK1 hK y h1
  have hb := run_start hp hq hpq hK1 hK _ h2
  rw [val_add_nat y (by omega)] at hb
  rcases Nat.lt_or_ge (y.val + q) (p * q) with h | h
  · rw [Nat.mod_eq_of_lt h] at hb; omega
  · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by have := ZMod.val_lt y; omega)] at hb; omega

/-- **Row values, `r ≡ 1`**: `a_pqr(r K + c) = -F_{K+1}(K + c)` for `c < r`. -/
lemma row_pos (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q) (hqr : q < r)
    (hr1 : r % (p * q) = 1) (K : ℕ) {c : ℕ} (hc : c < r) :
    (cyclotomic (p * q * r) ℤ).coeff (r * K + c)
      = -HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (K + 1) ((K + c : ℕ) : ZMod (p * q)) := by
  have : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have hn2 : 2 ≤ p * q := two_le_mul2 hp hq
  have hdiv : ¬ r ∣ p * q := r_ndvd hp hq hpq hqr hr
  have hr1' : (r : ZMod (p * q)) = 1 := by rw [← ZMod.natCast_mod, hr1, Nat.cast_one]
  rw [class_formula hn2 hr hdiv K c hc]
  unfold HeightTwo.F
  congr 1
  refine sum_congr rfl fun j hj => ?_
  have hjK : j ≤ K := by have := mem_range.1 hj; omega
  congr 1
  unfold Ψ
  rw [← ZMod.val_natCast]
  congr 2
  push_cast [Nat.cast_sub hjK]
  rw [hr1']; ring

/-- **Row values, `r ≡ -1`**: `a_pqr(r K + c) = F_{K+1}(K + C - c)` for `c < r`, `C = p + q - 1`. -/
lemma row_neg (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q) (hqr : q < r)
    (hr1 : r % (p * q) = p * q - 1) (K : ℕ) {c : ℕ} (hc : c < r) :
    (cyclotomic (p * q * r) ℤ).coeff (r * K + c)
      = HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (K + 1)
          (((q + p - 1 + K : ℕ) : ZMod (p * q)) - (c : ZMod (p * q))) := by
  have : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have hn2 : 2 ≤ p * q := two_le_mul2 hp hq
  have hdiv : ¬ r ∣ p * q := r_ndvd hp hq hpq hqr hr
  have hr1' : (r : ZMod (p * q)) = -1 := by
    rw [← ZMod.natCast_mod, hr1, Nat.cast_sub (by omega), ZMod.natCast_self]; ring
  rw [class_formula hn2 hr hdiv K c hc]
  unfold HeightTwo.F
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun j hj => ?_
  have hjK : j ≤ K := by have := mem_range.1 hj; omega
  have h1 : (psi (p * q)).coeff ((r * (K - j) + c) % (p * q))
      = Ψ (p * q) (((r * (K - j) + c : ℕ) : ZMod (p * q))) := by
    unfold Ψ; rw [ZMod.val_natCast]
  rw [h1, Psi_antisymm hp hq hpq]
  have h2 : ((q + p - 1 : ℕ) : ZMod (p * q)) - ((r * (K - j) + c : ℕ) : ZMod (p * q))
      = ((q + p - 1 + K : ℕ) : ZMod (p * q)) - (c : ZMod (p * q)) - (j : ZMod (p * q)) := by
    push_cast [Nat.cast_sub hjK]
    rw [hr1']; ring
  rw [h2]; ring

/-- **The rows above `r`**: offsets `u ∈ b + ([0, p) ∪ [q, q + p))` whose translates by `e = |δ|`
lie in one row `1 ≤ K ≤ g - 2`, at `r K + c + j`, `r K + c + q + j`. -/
theorem not_flat_rows_core {t w' K c b : ℕ} {ℓ δ : ℤ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hs : s.Prime) (ht : t.Prime) (hp5 : 5 ≤ p) (hpq : p < q) (hqr : q < r)
    (hq1 : q % p = p - 1) (hr1 : r % (p * q) = 1 ∨ r % (p * q) = p * q - 1)
    (hw : 2 ≤ w) (hwn : w % (p * q) = 1) (hgw : (p * q).totient * w < r)
    (hw' : 2 ≤ w') (hwn' : w' % (p * q) = 1) (hgw' : (p * q).totient * w' < r)
    (hms : p * q * r < s) (hst : s < t)
    (h2 : 2 * (p * q * r).totient * (p * q * r - (p * q * r).totient) < s)
    (hsign : ((s * w) % (p * q * r) = 1 ∧ (t * w') % (p * q * r) = p * q * r - 1)
      ∨ ((s * w) % (p * q * r) = p * q * r - 1 ∧ (t * w') % (p * q * r) = 1))
    (hrel : ℓ * s - t = δ) (hδD : |δ| ≤ (p * q * r).totient)
    (hK1 : 1 ≤ K) (hKg : K + p + q + 1 ≤ p * q) (hcr : c + q + p ≤ r)
    (hb : b % (p * q) = 0) (hbe : b + q + p ≤ |δ|) (hbr : b + q + p ≤ r)
    (htr : |δ| + b = r * K + c) :
    ¬ ∀ x, |(cyclotomic (p * q * r * s * t) ℤ).coeff x| ≤ 1 := by
  intro hflat
  have : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have hm0 : 0 < p * q * r := Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos
  obtain ⟨e, he⟩ : ∃ e : ℕ, (e : ℤ) = |δ| := ⟨|δ|.toNat, by have := abs_nonneg δ; omega⟩
  have hpq5 : 5 * q ≤ p * q := Nat.mul_le_mul_right q hp5
  have hrD : r ≤ (p * q * r).totient := by
    rw [Nat.totient_mul ((Nat.coprime_mul_iff_left).2 ⟨(Nat.coprime_primes hp hr).2 (by omega),
      (Nat.coprime_primes hq hr).2 (by omega)⟩), Nat.totient_prime hr]
    have : 2 ≤ (p * q).totient := by
      rw [Nat.totient_mul ((Nat.coprime_primes hp hq).2 hpq.ne), Nat.totient_prime hp,
        Nat.totient_prime hq]
      have : 1 * 2 ≤ (p - 1) * (q - 1) := Nat.mul_le_mul (by omega) (by omega)
      omega
    have : 2 * (r - 1) ≤ (p * q).totient * (r - 1) := Nat.mul_le_mul_right _ this
    omega
  have hapqr : ∀ J, J < r → (cyclotomic (p * q * r) ℤ).coeff J
      = -((if q ≤ J % (p * q) ∧ J % (p * q) < q + p then 1 else 0)
          - (if J % (p * q) < p then 1 else 0)) := fun J hJ => by
    rw [apqr_lt_r hp hq hr hpq hqr hJ, psi_pq_coeff hp hq (by omega)]
  -- every translate is nonzero
  have hne : ∀ u, b ≤ u → u + q + p ≤ b + q + p + (q + p) → u < r → ((u % (p * q) < p)
      ∨ (q ≤ u % (p * q) ∧ u % (p * q) < q + p)) → u < e →
      (cyclotomic (p * q * r) ℤ).coeff (u + e) ≠ 0 := by
    intro u _ _ hur hus hue h0
    refine not_flat_short_core_any hp hq hr hs ht (by omega) hpq hqr hq1 hr1 hw hwn hgw hw' hwn'
      hgw' hms hst h2 hsign hrel he.symm (by omega) (by omega) ?_ h0
      (fun z hz hze => absurd (le_trans (Nat.le_mul_of_pos_left e hz) hze) (by omega)) hflat
    rw [hapqr u hur]
    rcases hus with h | h
    · left; rw [if_neg (by omega), if_pos h]; ring
    · right; rw [if_pos h, if_neg (by omega)]; ring
  have hmodb : ∀ j, j < p * q → (b + j) % (p * q) = j := fun j hj => by
    rw [Nat.add_mod, hb, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hj]
  have hA : ∀ j < p, (cyclotomic (p * q * r) ℤ).coeff (r * K + (c + j)) ≠ 0 := by
    intro j hj
    have := hne (b + j) (by omega) (by omega) (by omega) (Or.inl (by rw [hmodb j (by omega)]; exact hj))
      (by omega)
    rwa [show b + j + e = r * K + (c + j) by omega] at this
  have hB : ∀ j < p, (cyclotomic (p * q * r) ℤ).coeff (r * K + (c + q + j)) ≠ 0 := by
    intro j hj
    have := hne (b + (q + j)) (by omega) (by omega) (by omega)
      (Or.inr (by rw [hmodb (q + j) (by omega)]; omega)) (by omega)
    rwa [show b + (q + j) + e = r * K + (c + q + j) by omega] at this
  rcases hr1 with hr1 | hr1
  · refine no_two_runs hp hq hpq hK1 hKg ((K + c : ℕ) : ZMod (p * q)) (fun j hj => ?_)
      (fun j hj => ?_)
    · have := hA j hj
      rw [row_pos hp hq hr hpq hqr hr1 K (by omega)] at this
      have e1 : ((K + (c + j) : ℕ) : ZMod (p * q)) = ((K + c : ℕ) : ZMod (p * q)) + (j : ZMod (p * q)) := by
        push_cast; ring
      rw [e1] at this
      exact fun h => this (by rw [h, neg_zero])
    · have := hB j hj
      rw [row_pos hp hq hr hpq hqr hr1 K (by omega)] at this
      have e1 : ((K + (c + q + j) : ℕ) : ZMod (p * q))
          = ((K + c : ℕ) : ZMod (p * q)) + (q : ZMod (p * q)) + (j : ZMod (p * q)) := by
        push_cast; ring
      rw [e1] at this
      exact fun h => this (by rw [h, neg_zero])
  · -- reflected runs: start at `y₁ = K + C - c - (q + p - 1)`
    set y1 := ((q + p - 1 + K : ℕ) : ZMod (p * q)) - (c : ZMod (p * q))
      - ((q + p - 1 : ℕ) : ZMod (p * q)) with hy1
    refine no_two_runs hp hq hpq hK1 hKg y1 (fun j hj => ?_) (fun j hj => ?_)
    · have := hB (p - 1 - j) (by omega)
      rw [row_neg hp hq hr hpq hqr hr1 K (by omega)] at this
      have e1 : ((q + p - 1 + K : ℕ) : ZMod (p * q)) - ((c + q + (p - 1 - j) : ℕ) : ZMod (p * q))
          = y1 + (j : ZMod (p * q)) := by
        rw [hy1]; push_cast [Nat.cast_sub (show j ≤ p - 1 by omega), Nat.cast_sub (show 1 ≤ p by omega),
          Nat.cast_sub (show 1 ≤ q + p by omega)]; ring
      rwa [e1] at this
    · have := hA (p - 1 - j) (by omega)
      rw [row_neg hp hq hr hpq hqr hr1 K (by omega)] at this
      have e1 : ((q + p - 1 + K : ℕ) : ZMod (p * q)) - ((c + (p - 1 - j) : ℕ) : ZMod (p * q))
          = y1 + (q : ZMod (p * q)) + (j : ZMod (p * q)) := by
        rw [hy1]; push_cast [Nat.cast_sub (show j ≤ p - 1 by omega), Nat.cast_sub (show 1 ≤ p by omega),
          Nat.cast_sub (show 1 ≤ q + p by omega)]; ring
      rwa [e1] at this

/-- **Step one at and above `r`**. Setting of `not_flat_short_offset`. If `ℓ s - t = δ` with
`r < |δ| + p + q` and `|δ| ≤ D`, then `Φ_mst` is not flat. -/
theorem not_flat_step_one_rows {t w' : ℕ} {ℓ δ : ℤ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hs : s.Prime) (ht : t.Prime) (hp5 : 5 ≤ p) (hpq : p < q) (hqr : q < r)
    (hq1 : q % p = p - 1) (hr1 : r % (p * q) = 1 ∨ r % (p * q) = p * q - 1)
    (hw : 2 ≤ w) (hwn : w % (p * q) = 1) (hgw : (p * q).totient * w < r)
    (hw' : 2 ≤ w') (hwn' : w' % (p * q) = 1) (hgw' : (p * q).totient * w' < r)
    (hms : p * q * r < s) (hst : s < t)
    (h2 : 2 * (p * q * r).totient * (p * q * r - (p * q * r).totient) < s)
    (hsign : ((s * w) % (p * q * r) = 1 ∧ (t * w') % (p * q * r) = p * q * r - 1)
      ∨ ((s * w) % (p * q * r) = p * q * r - 1 ∧ (t * w') % (p * q * r) = 1))
    (hrel : ℓ * s - t = δ) (hδD : |δ| ≤ (p * q * r).totient) (hδr : r < |δ| + p + q) :
    ¬ ∀ x, |(cyclotomic (p * q * r * s * t) ℤ).coeff x| ≤ 1 := by
  have : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have hm0 : 0 < p * q * r := Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos
  obtain ⟨e, he⟩ : ∃ e : ℕ, (e : ℤ) = |δ| := ⟨|δ|.toNat, by have := abs_nonneg δ; omega⟩
  rw [← he] at hδD hδr
  have hδD' : e ≤ (p * q * r).totient := by exact_mod_cast hδD
  have hδr' : r < e + p + q := by exact_mod_cast hδr
  clear hδD hδr
  set g := (p * q).totient with hgdef
  have hg := totient_pq hp hq (by omega)
  rw [← hgdef] at hg
  have hpq5 : 5 * q ≤ p * q := Nat.mul_le_mul_right q hp5
  have hpqs : p + q ≤ p * q := by nlinarith
  have hg6 : 6 ≤ g := by
    rw [hgdef, Nat.totient_mul ((Nat.coprime_primes hp hq).2 hpq.ne), Nat.totient_prime hp,
      Nat.totient_prime hq]
    have : 4 * 2 ≤ (p - 1) * (q - 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hnw : p * q < w := by
    by_contra hc
    rcases Nat.lt_or_ge w (p * q) with h | h
    · rw [Nat.mod_eq_of_lt h] at hwn; omega
    · rw [show w = p * q by omega, Nat.mod_self] at hwn; omega
  have hgn : g * (p * q) + g ≤ g * w := by
    have := Nat.mul_le_mul_left g (show p * q + 1 ≤ w by omega)
    rw [mul_add, mul_one] at this; exact this
  have h3n : 3 * (p * q) ≤ g * (p * q) := Nat.mul_le_mul_right _ (by omega)
  have hD : (p * q * r).totient = g * (r - 1) := by
    rw [Nat.totient_mul ((Nat.coprime_mul_iff_left).2 ⟨(Nat.coprime_primes hp hr).2 (by omega),
      (Nat.coprime_primes hq hr).2 (by omega)⟩), Nat.totient_prime hr]
  have hDr : g * (r - 1) + g = g * r := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hr.one_lt.le]
  have hgr2 : (g - 2) * r + 2 * r = g * r := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  rcases Nat.lt_or_ge e ((g - 2) * r) with hA | hA
  · -- one row: `b = 0` or `b = pq`
    have hgpq : g + p + q = p * q + 1 := by
      rw [hgdef, Nat.totient_mul ((Nat.coprime_primes hp hq).2 hpq.ne), Nat.totient_prime hp,
        Nat.totient_prime hq]
      zify [hp.one_lt.le, hq.one_lt.le]; ring
    have hdm := Nat.div_add_mod e r
    have hml := Nat.mod_lt e hr.pos
    have hR0 : e / r < g - 2 := by
      by_contra hc
      have := Nat.mul_le_mul_right r (show g - 2 ≤ e / r by omega)
      rw [mul_comm (e / r) r] at this
      omega
    have hδZ : |δ| ≤ ((p * q * r).totient : ℤ) := by rw [← he]; exact_mod_cast hδD'
    generalize e / r = R0 at *
    generalize e % r = c0 at *
    by_cases hc : c0 + q + p ≤ r
    · have hR1 : 1 ≤ R0 := by
        by_contra h0
        have : R0 = 0 := by omega
        rw [this, mul_zero, zero_add] at hdm
        omega
      have htr : e + 0 = r * R0 + c0 := by omega
      exact not_flat_rows_core (K := R0) (c := c0) (b := 0) hp hq hr hs ht hp5 hpq hqr hq1 hr1
        hw hwn hgw hw' hwn' hgw' hms hst h2 hsign hrel hδZ
        hR1 (by omega) hc (by simp) (by rw [← he]; push_cast; omega) (by omega)
        (by rw [← he]; exact_mod_cast htr)
    · have hRs : r * (R0 + 1) = r * R0 + r := by ring
      have htr : e + p * q = r * (R0 + 1) + (c0 + p * q - r) := by rw [hRs]; omega
      have hbe : p * q + q + p ≤ e := by
        rcases Nat.eq_zero_or_pos R0 with h0 | h0
        · rw [h0, mul_zero, zero_add] at hdm; omega
        · have := Nat.mul_le_mul_left r h0; omega
      exact not_flat_rows_core (K := R0 + 1) (c := c0 + p * q - r) (b := p * q) hp hq hr hs
        ht hp5 hpq hqr hq1 hr1 hw hwn hgw hw' hwn' hgw' hms hst h2 hsign hrel
        hδZ (by omega) (by omega) (by omega) (Nat.mod_self _)
        (by rw [← he]; exact_mod_cast hbe) (by omega) (by rw [← he]; exact_mod_cast htr)
  · -- a single offset `u` in row `3` with `a_u = ±1` and `u + e > D`
    intro hflat
    have hF0 : HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (3 + 1)
        ((0 : ℕ) : ZMod (p * q)) = -1 := by
      rw [F_eq_Tz hp hq hpq (L := 3) (by omega) (by omega), Tz_zero hq.pos]
    obtain ⟨u, hu3, hu4, hau⟩ : ∃ u, 3 * r ≤ u ∧ u < 4 * r ∧ ((cyclotomic (p * q * r) ℤ).coeff u = 1
        ∨ (cyclotomic (p * q * r) ℤ).coeff u = -1) := by
      rcases hr1 with hr1 | hr1
      · refine ⟨r * 3 + (p * q - 3), by omega, by omega, Or.inl ?_⟩
        rw [row_pos hp hq hr hpq hqr hr1 3 (by omega), show 3 + (p * q - 3) = p * q by omega,
          ZMod.natCast_self, ← Nat.cast_zero, hF0]; ring
      · refine ⟨r * 3 + (q + p + 2), by omega, by omega, Or.inr ?_⟩
        rw [row_neg hp hq hr hpq hqr hr1 3 (by omega),
          show ((q + p - 1 + 3 : ℕ) : ZMod (p * q)) - ((q + p + 2 : ℕ) : ZMod (p * q))
            = ((0 : ℕ) : ZMod (p * q)) by
            push_cast [Nat.cast_sub (show 1 ≤ q + p by omega)]; ring, hF0]
    have h4r : 4 * r ≤ (g - 2) * r := Nat.mul_le_mul_right r (by omega)
    refine not_flat_short_core_any hp hq hr hs ht (by omega) hpq hqr hq1 hr1 hw hwn hgw hw' hwn'
      hgw' hms hst h2 hsign hrel he.symm (by omega) hδD' hau ?_
      (fun z hz hze => absurd (le_trans (Nat.le_mul_of_pos_left e hz) hze) (by omega)) hflat
    exact coeff_eq_zero_of_natDegree_lt (by rw [natDegree_cyclotomic, hD]; omega)

/-- **What step one leaves.** In the setting of `not_flat_short_offset`, if `Φ_mst` is flat and
`ℓ s - t = δ` with `1 ≤ |δ| ≤ D`, then `|δ| = 1`, or `pq ∣ |δ|` and `|δ| + p + q ≤ r`. -/
theorem step_one_remaining {t w' : ℕ} {ℓ δ : ℤ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hs : s.Prime) (ht : t.Prime) (hp5 : 5 ≤ p) (hpq : p < q) (hqr : q < r)
    (hq1 : q % p = p - 1) (hr1 : r % (p * q) = 1 ∨ r % (p * q) = p * q - 1)
    (hw : 2 ≤ w) (hwn : w % (p * q) = 1) (hgw : (p * q).totient * w < r)
    (hw' : 2 ≤ w') (hwn' : w' % (p * q) = 1) (hgw' : (p * q).totient * w' < r)
    (hms : p * q * r < s) (hst : s < t)
    (h2 : 2 * (p * q * r).totient * (p * q * r - (p * q * r).totient) < s)
    (hsign : ((s * w) % (p * q * r) = 1 ∧ (t * w') % (p * q * r) = p * q * r - 1)
      ∨ ((s * w) % (p * q * r) = p * q * r - 1 ∧ (t * w') % (p * q * r) = 1))
    (hflat : ∀ x, |(cyclotomic (p * q * r * s * t) ℤ).coeff x| ≤ 1)
    (hrel : ℓ * s - t = δ) (hδ1 : 1 ≤ |δ|) (hδD : |δ| ≤ (p * q * r).totient) :
    |δ| = 1 ∨ ((p * q : ℤ) ∣ |δ| ∧ |δ| + p + q ≤ r) := by
  by_contra hc
  push_neg at hc
  obtain ⟨h1, h2'⟩ := hc
  by_cases hrow : r < |δ| + p + q
  · exact not_flat_step_one_rows hp hq hr hs ht hp5 hpq hqr hq1 hr1 hw hwn hgw hw' hwn' hgw' hms
      hst h2 hsign hrel hδD hrow hflat
  · push_neg at hrow
    exact not_flat_step_one_below hp hq hr hs ht hp5 hpq hqr hq1 hr1 hw hwn hgw hw' hwn' hgw' hms
      hst h2 hsign hrel (by omega) hrow (fun hd => absurd hrow (by have := h2' hd; omega)) hflat

end Quinary.Window
