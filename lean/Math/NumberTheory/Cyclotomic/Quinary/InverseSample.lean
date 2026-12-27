import Math.NumberTheory.Cyclotomic.Quinary.Low

/-!
# Sampling at an inverse step: `d t ≡ ±1 (mod M)`

If `d t ≡ 1 (mod M)` and `d · deg ψ_M < M`, a coefficient of `Φ_{Mt}` in row `k` is a short
sum of products `a_M(i) ψ_M(e)` along the line `i + d e = y`
(`coeff_inv_one`); for `d t ≡ -1` the same sum appears, reflected, with the opposite sign
(`coeff_inv_neg`). Any `M ≥ 2`, any `d`, any prime `t ∤ M`.

This is formula (1) of `notes/quinary-inverses/variable.tex` and formula (11a) of
`notes/moments/width.tex` (`d = 2`), notes by a model of OpenAI.
-/

open Polynomial Finset

namespace Quinary

namespace InvSample

lemma eq_of_cast_eq {M a b : ℕ} (ha : a < M) (hb : b < M) (h : (a : ZMod M) = b) : a = b := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h

/-- The sampled `ψ` value at an inverse step, `d t ≡ 1`. -/
lemma psi_sample_one {M t d : ℕ} (hM : 2 ≤ M) (hd : (d * t) % M = 1)
    (hE : d * (psi M).natDegree < M) {a Y : ℕ} (hY : Y < M)
    (hcast : (d : ZMod M) * a = Y) :
    (psi M).coeff (a % M) = if d ∣ Y then (psi M).coeff (Y / d) else 0 := by
  have hM0 : 0 < M := by omega
  have hdt : (d : ZMod M) * t = 1 := by
    have : ((d * t : ℕ) : ZMod M) = ((1 : ℕ) : ZMod M) := by
      rw [ZMod.natCast_eq_natCast_iff', hd, Nat.mod_eq_of_lt (by omega)]
    push_cast at this
    exact this
  set x := a % M with hx
  have hxM : x < M := Nat.mod_lt _ hM0
  have hxc : (x : ZMod M) = a := by rw [hx, ZMod.natCast_mod]
  have hdx : (d : ZMod M) * x = Y := by rw [hxc, hcast]
  split_ifs with hdY
  · obtain ⟨e, he⟩ := hdY
    have hdpos : 0 < d := by
      rcases Nat.eq_zero_or_pos d with h | h
      · rw [h, zero_mul, Nat.zero_mod] at hd; omega
      · exact h
    have heY : e ≤ Y := by rw [he]; exact Nat.le_mul_of_pos_left e hdpos
    have hxe : (x : ZMod M) = e := by
      have h1 : (d : ZMod M) * x = d * e := by rw [hdx, he]; push_cast; ring
      linear_combination (t : ZMod M) * h1 - ((x : ZMod M) - e) * hdt
    rw [eq_of_cast_eq hxM (by omega) hxe, he, Nat.mul_div_cancel_left e hdpos]
  · apply coeff_eq_zero_of_natDegree_lt
    by_contra hle
    push Not at hle
    have h1 : d * x < M := lt_of_le_of_lt (Nat.mul_le_mul_left d hle) hE
    have h2 : d * x = Y := eq_of_cast_eq h1 hY (by push_cast; exact hdx)
    exact hdY ⟨x, h2.symm⟩

/-- **Inverse sampling, `d t ≡ 1 (mod M)`.** Row `k`, offset `z`, line `y = k + d z`. -/
theorem coeff_inv_one {M t d : ℕ} (hM : 2 ≤ M) (ht : t.Prime) (hdiv : ¬ t ∣ M)
    (hd : (d * t) % M = 1) (hE : d * (psi M).natDegree < M) (k z : ℕ) (hzt : z < t)
    (hy : k + d * z < M) :
    (cyclotomic (M * t) ℤ).coeff (t * k + z)
      = - ∑ i ∈ range (k + 1), (cyclotomic M ℤ).coeff i *
          (if d ∣ (k + d * z - i) then (psi M).coeff ((k + d * z - i) / d) else 0) := by
  rw [class_formula hM ht hdiv k z hzt]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  have hdt : (d : ZMod M) * t = 1 := by
    have : ((d * t : ℕ) : ZMod M) = ((1 : ℕ) : ZMod M) := by
      rw [ZMod.natCast_eq_natCast_iff', hd, Nat.mod_eq_of_lt (by omega)]
    push_cast at this
    exact this
  rw [psi_sample_one (Y := k + d * z - i) hM hd hE (by omega)]
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : i ≤ k),
    Nat.cast_sub (by omega : i ≤ k + d * z), Nat.cast_add, Nat.cast_mul]
  linear_combination ((k : ZMod M) - i) * hdt

/-- The sampled `ψ` value at an inverse step, `d t ≡ -1`: reflected, with a sign. -/
lemma psi_sample_neg {M t d : ℕ} (hM : 2 ≤ M) (hd : (d * t) % M = M - 1)
    (hE : d * (psi M).natDegree < M) {a Y : ℕ} (hY : Y < M) (hYE : Y ≤ d * (psi M).natDegree)
    (hcast : (d : ZMod M) * a = d * (psi M).natDegree - Y) :
    (psi M).coeff (a % M) = - if d ∣ Y then (psi M).coeff (Y / d) else 0 := by
  have hM0 : 0 < M := by omega
  set E := (psi M).natDegree with hEdef
  have hEM : E < M := psi_natDegree_lt hM0
  have hdt : (d : ZMod M) * t = -1 := by
    have : ((d * t : ℕ) : ZMod M) = ((M - 1 : ℕ) : ZMod M) := by
      rw [ZMod.natCast_eq_natCast_iff', hd, Nat.mod_eq_of_lt (by omega)]
    rw [Nat.cast_sub (by omega), ZMod.natCast_self] at this
    push_cast at this
    rw [this]; ring
  set x := a % M with hx
  have hxM : x < M := Nat.mod_lt _ hM0
  have hxc : (x : ZMod M) = a := by rw [hx, ZMod.natCast_mod]
  have hdx : (d : ZMod M) * x = d * E - Y := by rw [hxc, hcast]
  have hdpos : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · rw [h, zero_mul, Nat.zero_mod] at hd; omega
    · exact h
  split_ifs with hdY
  · obtain ⟨e, he⟩ := hdY
    have heE : e ≤ E := by
      have : d * e ≤ d * E := by rw [← he]; exact hYE
      exact Nat.le_of_mul_le_mul_left this hdpos
    have hxe : (x : ZMod M) + e = E := by
      have hY' : (Y : ZMod M) = d * e := by rw [he]; push_cast; ring
      have h1 : (d : ZMod M) * (x + e) = d * E := by
        linear_combination hdx - hY'
      linear_combination -(t : ZMod M) * h1 + ((x : ZMod M) + e - E) * hdt
    have hsum : x + e = E ∨ x + e = E + M := by
      have h2 : ((x + e : ℕ) : ZMod M) = (E : ZMod M) := by push_cast; exact hxe
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hEM] at h2
      have h3 : x + e < 2 * M := by omega
      rcases Nat.lt_or_ge (x + e) M with h4 | h4
      · left; rw [Nat.mod_eq_of_lt h4] at h2; exact h2
      · right
        rw [Nat.mod_eq_sub_mod h4, Nat.mod_eq_of_lt (by omega)] at h2
        omega
    rcases hsum with h | h
    · rw [he, Nat.mul_div_cancel_left e hdpos, show x = E - e by omega,
        psi_coeff_symm hM heE]
    · omega
  · rw [neg_zero]
    apply coeff_eq_zero_of_natDegree_lt
    by_contra hle
    push Not at hle
    have hw : (d : ZMod M) * ((E - x : ℕ) : ZMod M) = Y := by
      rw [Nat.cast_sub hle, mul_sub, hdx]; ring
    have h1 : d * (E - x) < M :=
      lt_of_le_of_lt (Nat.mul_le_mul_left d (Nat.sub_le E x)) hE
    have h2 : d * (E - x) = Y := eq_of_cast_eq h1 hY (by push_cast at hw ⊢; exact hw)
    exact hdY ⟨E - x, h2.symm⟩

/-- **Inverse sampling, `d t ≡ -1 (mod M)`.** Row `k`, offset `E - z`, line `y = k + d z`. -/
theorem coeff_inv_neg {M t d : ℕ} (hM : 2 ≤ M) (ht : t.Prime) (hdiv : ¬ t ∣ M)
    (hd : (d * t) % M = M - 1) (hE : d * (psi M).natDegree < M) (k z : ℕ)
    (hzE : z ≤ (psi M).natDegree) (hzt : (psi M).natDegree - z < t)
    (hy : k + d * z < M) (hyE : k + d * z ≤ d * (psi M).natDegree) :
    (cyclotomic (M * t) ℤ).coeff (t * k + ((psi M).natDegree - z))
      = ∑ i ∈ range (k + 1), (cyclotomic M ℤ).coeff i *
          (if d ∣ (k + d * z - i) then (psi M).coeff ((k + d * z - i) / d) else 0) := by
  rw [class_formula hM ht hdiv k _ hzt, ← sum_neg_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  have hdt : (d : ZMod M) * t = -1 := by
    have : ((d * t : ℕ) : ZMod M) = ((M - 1 : ℕ) : ZMod M) := by
      rw [ZMod.natCast_eq_natCast_iff', hd, Nat.mod_eq_of_lt (by omega)]
    rw [Nat.cast_sub (by omega), ZMod.natCast_self] at this
    push_cast at this
    rw [this]; ring
  rw [psi_sample_neg (Y := k + d * z - i) hM hd hE (by omega) (by omega)]
  · ring
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : i ≤ k), Nat.cast_sub hzE,
    Nat.cast_sub (by omega : i ≤ k + d * z), Nat.cast_add, Nat.cast_mul]
  linear_combination ((k : ZMod M) - i) * hdt


/-! ### Reading the line `i + d u = y` by `u` -/

/-- The sampled sum of `coeff_inv_one` / `coeff_inv_neg`, indexed by `u = (y - i)/d`. -/
lemma sum_line {d k z : ℕ} (hd : 0 < d) (f g : ℕ → ℤ) :
    ∑ i ∈ range (k + 1), f i * (if d ∣ (k + d * z - i) then g ((k + d * z - i) / d) else 0)
      = ∑ u ∈ Ico z ((k + d * z) / d + 1), f (k + d * z - d * u) * g u := by
  set y := k + d * z with hy
  have h1 : ∑ i ∈ range (k + 1), f i * (if d ∣ (y - i) then g ((y - i) / d) else 0)
      = ∑ i ∈ (range (k + 1)).filter (fun i => d ∣ (y - i)), f i * g ((y - i) / d) := by
    rw [sum_filter]
    refine sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  rw [h1]
  apply sum_nbij' (fun i => (y - i) / d) (fun u => y - d * u)
  · intro i hi
    simp only [mem_filter, mem_range] at hi
    obtain ⟨hik, c, hc⟩ := hi
    simp only [mem_Ico]
    rw [hc, Nat.mul_div_cancel_left c hd]
    constructor
    · by_contra h
      push Not at h
      have : d * c < d * z := Nat.mul_lt_mul_of_pos_left h hd
      omega
    · rw [Nat.lt_succ_iff]
      apply Nat.le_div_iff_mul_le hd |>.2
      rw [mul_comm]; omega
  · intro u hu
    simp only [mem_Ico] at hu
    simp only [mem_filter, mem_range]
    have hdu : d * u ≤ y := by
      have := (Nat.le_div_iff_mul_le hd).1 (Nat.lt_succ_iff.1 hu.2)
      rw [mul_comm]; exact this
    have hdz : d * z ≤ d * u := Nat.mul_le_mul_left d hu.1
    refine ⟨by omega, u, by omega⟩
  · intro i hi
    simp only [mem_filter, mem_range] at hi
    obtain ⟨hik, c, hc⟩ := hi
    rw [hc, Nat.mul_div_cancel_left c hd]
    omega
  · intro u hu
    simp only [mem_Ico] at hu
    have hdu : d * u ≤ y := by
      have := (Nat.le_div_iff_mul_le hd).1 (Nat.lt_succ_iff.1 hu.2)
      rw [mul_comm]; exact this
    show (y - (y - d * u)) / d = u
    rw [show y - (y - d * u) = d * u by omega, Nat.mul_div_cancel_left u hd]
  · intro i hi
    simp only [mem_filter, mem_range] at hi
    obtain ⟨hik, c, hc⟩ := hi
    rw [hc, Nat.mul_div_cancel_left c hd, show y - d * c = i by omega]

/-! ### Windows of `e` read in steps of two -/

/-- The even representative of `ρ` modulo `p` in `[0, 2p)`. -/
def δ0 (p ρ : ℕ) : ℕ := if ρ % 2 = 0 then ρ else ρ + p

/-- The even representative of `ρ - 1` modulo `p` in `[0, 2p)` (for `ρ < p`). -/
def δ1 (p ρ : ℕ) : ℕ := if ρ % 2 = 1 then ρ - 1 else ρ + p - 1

lemma two_mul_mod {p u : ℕ} (hu : u < p) :
    (2 * u) % p = if 2 * u < p then 2 * u else 2 * u - p := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

lemma two_mul_add_one_mod {p u : ℕ} (hu : u < p) :
    (2 * u + 1) % p = if 2 * u + 1 < p then 2 * u + 1 else 2 * u + 1 - p := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

lemma char0 {p z u : ℕ} (hpo : p % 2 = 1) (hu : u < p) (hz : 2 * u ≤ z) :
    (z - 2 * u) % p = 0 ↔ 2 * u = δ0 p (z % p) := by
  have hp : 0 < p := by omega
  have hρ : z % p < p := Nat.mod_lt _ hp
  rw [← Nat.dvd_iff_mod_eq_zero, ← Nat.modEq_iff_dvd' hz, Nat.ModEq, two_mul_mod hu, δ0]
  split_ifs <;> omega

lemma mod_succ_eq_one {p w : ℕ} (hp : 3 ≤ p) : (w + 1) % p = 1 ↔ w % p = 0 := by
  have hρ : w % p < p := Nat.mod_lt _ (by omega)
  rw [Nat.add_mod, Nat.one_mod_eq_one.2 (by omega)]
  rcases Nat.lt_or_ge (w % p + 1) p with h | h
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [show w % p + 1 = p by omega, Nat.mod_self]; omega

lemma char1 {p z u : ℕ} (hp : 3 ≤ p) (hpo : p % 2 = 1) (hu : u < p) (hz : 2 * u ≤ z) :
    (z - 2 * u) % p = 1 ↔ 2 * u = δ1 p (z % p) ∧ 2 * u + 1 ≤ z := by
  have hp0 : 0 < p := by omega
  have hρ : z % p < p := Nat.mod_lt _ hp0
  rcases Nat.eq_or_lt_of_le hz with h | h
  · rw [← h, Nat.sub_self, Nat.zero_mod]; omega
  · rw [show z - 2 * u = (z - (2 * u + 1)) + 1 by omega, mod_succ_eq_one hp,
      ← Nat.dvd_iff_mod_eq_zero, ← Nat.modEq_iff_dvd' (by omega), Nat.ModEq,
      two_mul_add_one_mod hu, δ1]
    split_ifs <;> omega

/-- **Window lemma.** For odd `p`, the sum of `e(z - 2u)` over `L ≤ u < p` (terms with
`2u ≤ z`) is decided by the two even representatives. -/
lemma window {p : ℕ} (hp : 3 ≤ p) (hpo : p % 2 = 1) (z L : ℕ) :
    ∑ u ∈ Ico L p, (if 2 * u ≤ z then e p (z - 2 * u) else 0)
      = (if 2 * L ≤ δ0 p (z % p) ∧ δ0 p (z % p) ≤ z then 1 else 0)
        - (if 2 * L ≤ δ1 p (z % p) ∧ δ1 p (z % p) + 1 ≤ z then 1 else 0) := by
  have hp0 : 0 < p := by omega
  have hρ : z % p < p := Nat.mod_lt _ hp0
  have hterm : ∀ u ∈ Ico L p, (if 2 * u ≤ z then e p (z - 2 * u) else 0)
      = (if δ0 p (z % p) / 2 = u then (if δ0 p (z % p) ≤ z then 1 else 0) else 0)
        - (if δ1 p (z % p) / 2 = u then (if δ1 p (z % p) + 1 ≤ z then 1 else 0) else 0) := by
    intro u hu
    rw [mem_Ico] at hu
    by_cases hz : 2 * u ≤ z
    · rw [if_pos hz, e]
      have c0 := char0 hpo hu.2 hz
      have c1 := char1 hp hpo hu.2 hz
      congr 1
      · by_cases h0 : (z - 2 * u) % p = 0
        · have := c0.1 h0
          rw [if_pos h0, if_pos (by unfold δ0 at this ⊢; split_ifs at this ⊢ <;> omega),
            if_pos (by omega)]
        · rw [if_neg h0]
          by_cases h2 : δ0 p (z % p) / 2 = u
          · exfalso; apply h0; apply c0.2; unfold δ0 at h2 ⊢; split_ifs at h2 ⊢ <;> omega
          · rw [if_neg h2]
      · by_cases h1 : (z - 2 * u) % p = 1
        · have := c1.1 h1
          rw [if_pos h1, if_pos (by unfold δ1 at this ⊢; split_ifs at this ⊢ <;> omega),
            if_pos (by omega)]
        · rw [if_neg h1]
          by_cases h2 : δ1 p (z % p) / 2 = u
          · rw [if_pos h2]
            rw [if_neg]
            intro h3
            apply h1; apply c1.2
            unfold δ1 at h2 h3 ⊢; split_ifs at h2 h3 ⊢ <;> omega
          · rw [if_neg h2]
    · rw [if_neg hz]
      have a0 : ¬ (δ0 p (z % p) / 2 = u ∧ δ0 p (z % p) ≤ z) := by
        unfold δ0; split_ifs <;> omega
      have a1 : ¬ (δ1 p (z % p) / 2 = u ∧ δ1 p (z % p) + 1 ≤ z) := by
        unfold δ1; split_ifs <;> omega
      split_ifs <;> simp_all
  rw [sum_congr rfl hterm, sum_sub_distrib, sum_ite_eq, sum_ite_eq]
  congr 1
  · by_cases hm : δ0 p (z % p) / 2 ∈ Ico L p
    · rw [if_pos hm]
      rw [mem_Ico] at hm
      congr 1
      apply propext
      constructor
      · intro h; exact ⟨by unfold δ0 at hm ⊢; split_ifs at hm ⊢ <;> omega, h⟩
      · exact fun h => h.2
    · rw [if_neg hm, if_neg]
      rw [mem_Ico] at hm
      unfold δ0 at hm ⊢; split_ifs at hm ⊢ <;> omega
  · by_cases hm : δ1 p (z % p) / 2 ∈ Ico L p
    · rw [if_pos hm]
      rw [mem_Ico] at hm
      congr 1
      apply propext
      constructor
      · intro h; exact ⟨by unfold δ1 at hm ⊢; split_ifs at hm ⊢ <;> omega, h⟩
      · exact fun h => h.2
    · rw [if_neg hm, if_neg]
      rw [mem_Ico] at hm
      unfold δ1 at hm ⊢; split_ifs at hm ⊢ <;> omega

/-! ### Low coefficients of `Φ_pqrs` and `ψ_pqrs` -/

section Low

variable {p q r s : ℕ}

lemma not_dvd_pq_of_lt (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q) (hqr : q < r) :
    ¬ r ∣ p * q := by
  intro h
  rcases (Nat.Prime.dvd_mul hr).1 h with h | h
  · exact absurd (Nat.le_of_dvd hp.pos h) (by omega)
  · exact absurd (Nat.le_of_dvd hq.pos h) (by omega)

lemma not_dvd_pqr_of_lt (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (hpq : p < q)
    (hqr : q < r) (hrs : r < s) : ¬ s ∣ p * q * r := by
  intro h
  rcases (Nat.Prime.dvd_mul hs).1 h with h | h
  · exact not_dvd_pq_of_lt hp hq hs hpq (by omega) h
  · exact absurd (Nat.le_of_dvd hr.pos h) (by omega)

lemma psi_pq_zero (hp : p.Prime) (hq : q.Prime) (hpq : p < q) : (psi (p * q)).coeff 0 = -1 := by
  rw [psi_pq_coeff hp hq hpq.ne, if_neg (by omega), if_pos hp.pos]; norm_num

lemma psi_pq_one (hp : p.Prime) (hq : q.Prime) (hpq : p < q) : (psi (p * q)).coeff 1 = -1 := by
  have := hp.two_le
  rw [psi_pq_coeff hp hq hpq.ne, if_neg (by omega), if_pos (by omega)]; norm_num

lemma e_one {p : ℕ} (hp : 2 ≤ p) : e p 1 = -1 := by
  rw [e, Nat.mod_eq_of_lt (by omega)]; simp

/-- `Φ_pq` below `2q`, in one formula. -/
lemma apq_low (hp : p.Prime) (hq : q.Prime) (hpq : p < q) {i : ℕ} (hi : i < 2 * q) :
    (cyclotomic (p * q) ℤ).coeff i = e p i + (if q ≤ i then e p (i - q) else 0) := by
  by_cases h : q ≤ i
  · rw [apq_lt_two_q hp hq hpq.ne h hi, if_pos h]
  · rw [apq_lt_q hp hq hpq.ne (by omega), if_neg h, add_zero]

/-- `ψ_pqr` below `2r`. -/
lemma psi_pqr_low (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q) (hqr : q < r)
    {i : ℕ} (hi : i < 2 * r) :
    (psi (p * q * r)).coeff i = - (cyclotomic (p * q) ℤ).coeff i
      - (if r ≤ i then (cyclotomic (p * q) ℤ).coeff (i - r) else 0) := by
  have hdiv := not_dvd_pq_of_lt hp hq hr hpq hqr
  rw [psi_mul_prime (Nat.mul_pos hp.pos hq.pos) hr hdiv, mul_comm,
    coeff_expand_mul hr.pos _ _ (le_refl i)]
  by_cases hri : r ≤ i
  · rw [sum_eq_add 0 1 (by norm_num)]
    · rw [if_pos (by omega), if_pos (by omega), if_pos hri, psi_pq_zero hp hq hpq,
        psi_pq_one hp hq hpq, mul_zero, Nat.sub_zero, mul_one]
      ring
    · intro j _ hj
      rw [if_neg]
      intro h
      have : r * 2 ≤ r * j := Nat.mul_le_mul_left r (by omega)
      omega
    · intro h; exact absurd (mem_range.2 (by omega)) h
    · intro h; exact absurd (mem_range.2 (by have := hr.pos; omega)) h
  · rw [sum_eq_single 0]
    · rw [if_pos (by omega), psi_pq_zero hp hq hpq, mul_zero, Nat.sub_zero, if_neg hri]
      ring
    · intro j _ hj
      rw [if_neg]
      intro h
      have : r * 1 ≤ r * j := Nat.mul_le_mul_left r (by omega)
      omega
    · intro h; exact absurd (mem_range.2 (by omega)) h

/-- **`Φ_pqrs` below `min(s, 2q)`**: three progressions, starting at `0`, `q`, `r`. -/
lemma a_low (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (hpq : p < q)
    (hqr : q < r) (hrs : r < s) {i : ℕ} (his : i < s) (hiq : i < 2 * q) :
    (cyclotomic (p * q * r * s) ℤ).coeff i
      = e p i + (if q ≤ i then e p (i - q) else 0) + (if r ≤ i then e p (i - r) else 0) := by
  have hdiv := not_dvd_pqr_of_lt hp hq hr hs hpq hqr hrs
  have hm := two_le_mul3 hp hq hr
  have hipqr : i < p * q * r := by
    have h1 : 2 * q ≤ p * q := Nat.mul_le_mul_right q hp.two_le
    have h2 : p * q ≤ p * q * r := Nat.le_mul_of_pos_right _ hr.pos
    omega
  have h := class_formula hm hs hdiv 0 i his
  rw [mul_zero, zero_add] at h
  rw [h, sum_range_one, cyclotomic_coeff_zero ℤ hm, one_mul, Nat.sub_zero, mul_zero, zero_add,
    Nat.mod_eq_of_lt hipqr, psi_pqr_low hp hq hr hpq hqr (by omega), apq_low hp hq hpq hiq]
  by_cases hri : r ≤ i
  · rw [if_pos hri, if_pos hri, apq_low (i := i - r) hp hq hpq (by omega),
      if_neg (show ¬ q ≤ i - r by omega)]
    ring
  · rw [if_neg hri, if_neg hri]; ring

/-- `ψ_pqrs` below `min(r, s)` is `ψ_pq` repeated. -/
lemma psi_M_low (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (hpq : p < q)
    (hqr : q < r) (hrs : r < s) {j : ℕ} (hj : j < r) :
    (psi (p * q * r * s)).coeff j = (psi (p * q)).coeff (j % (p * q)) := by
  rw [psi_pqrs_lt_s hp hq hr hs (not_dvd_pqr_of_lt hp hq hr hs hpq hqr hrs) (by omega),
    apqr_lt_r hp hq hr hpq hqr hj, neg_neg]

/-- `Φ_pqr` on `[r, 2r)` below `pq`. -/
lemma apqr_mid (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q) (hqr : q < r)
    {j : ℕ} (hrj : r ≤ j) (hj : j < 2 * r) (hjpq : j < p * q) :
    (cyclotomic (p * q * r) ℤ).coeff j = - (psi (p * q)).coeff j + (psi (p * q)).coeff (j - r) := by
  have hdiv := not_dvd_pq_of_lt hp hq hr hpq hqr
  have := hp.two_le
  have h := class_formula (M := p * q) (two_le_mul2 hp hq) hr hdiv 1 (j - r) (by omega)
  rw [show r * 1 + (j - r) = j by omega] at h
  rw [h, sum_range_succ, sum_range_one, cyclotomic_coeff_zero ℤ (two_le_mul2 hp hq),
    apq_low (i := 1) hp hq hpq (by omega), if_neg (show ¬ q ≤ 1 by omega), e_one hp.two_le,
    show r * (1 - 0) + (j - r) = j by omega, show r * (1 - 1) + (j - r) = j - r by simp,
    Nat.mod_eq_of_lt hjpq, Nat.mod_eq_of_lt (by omega)]
  ring

/-- `ψ_pqrs(r)` when `r < pq`. -/
lemma psi_M_r (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (hpq : p < q)
    (hqr : q < r) (hrs : r < s) (hrpq : r < p * q) :
    (psi (p * q * r * s)).coeff r = (psi (p * q)).coeff r + 1 := by
  rw [psi_pqrs_lt_s hp hq hr hs (not_dvd_pqr_of_lt hp hq hr hs hpq hqr hrs) hrs,
    apqr_mid hp hq hr hpq hqr le_rfl (by have := hr.pos; omega) hrpq, Nat.sub_self,
    psi_pq_zero hp hq hpq]
  ring

/-- `ψ_pqrs(s)` when `s < 2r` and `s < pq`. -/
lemma psi_M_s (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (hpq : p < q)
    (hqr : q < r) (hrs : r < s) (hs2 : s < 2 * r) (hspq : s < p * q) :
    (psi (p * q * r * s)).coeff s
      = (psi (p * q)).coeff s - (psi (p * q)).coeff (s - r) + 1 := by
  have hdiv := not_dvd_pqr_of_lt hp hq hr hs hpq hqr hrs
  have hm := two_le_mul3 hp hq hr
  have := hp.two_le
  rw [psi_mul_prime (by omega) hs hdiv, mul_comm, coeff_expand_mul hs.pos _ _ (le_refl s)]
  rw [sum_eq_add 0 1 (by norm_num)]
  · rw [if_pos (by omega), if_pos (by omega), mul_zero, Nat.sub_zero, mul_one, Nat.sub_self,
      cyclotomic_coeff_zero ℤ hm, psi_pqr_low (i := 0) hp hq hr hpq hqr (by omega),
      psi_pqr_low (i := 1) hp hq hr hpq hqr (by omega), if_neg (show ¬ r ≤ 0 by omega),
      if_neg (show ¬ r ≤ 1 by omega),
      cyclotomic_coeff_zero ℤ (two_le_mul2 hp hq), apq_low (i := 1) hp hq hpq (by omega),
      if_neg (show ¬ q ≤ 1 by omega), e_one hp.two_le, apqr_mid hp hq hr hpq hqr hrs.le hs2 hspq]
    ring
  · intro j _ hj
    rw [if_neg]
    intro h
    have : s * 2 ≤ s * j := Nat.mul_le_mul_left s (by omega)
    have := hs.two_le
    omega
  · intro h; exact absurd (mem_range.2 (by omega)) h
  · intro h; exact absurd (mem_range.2 (by have := hs.pos; omega)) h

end Low

/-! ### The inverse of two: setting -/

section Two

variable {p q r s : ℕ}

/-- The sampled sum at row `k`, offset `z`, step two. -/
noncomputable def S (p q r s k z : ℕ) : ℤ :=
  ∑ i ∈ range (k + 1), (cyclotomic (p * q * r * s) ℤ).coeff i *
    (if 2 ∣ (k + 2 * z - i) then (psi (p * q * r * s)).coeff ((k + 2 * z - i) / 2) else 0)

lemma totient_pqrs (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (hpq : p < q)
    (hqr : q < r) (hrs : r < s) :
    (p * q * r * s).totient = (p - 1) * (q - 1) * (r - 1) * (s - 1) := by
  have c1 : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 hpq.ne
  have c2 : Nat.Coprime (p * q) r :=
    ((Nat.Prime.coprime_iff_not_dvd hr).2 (not_dvd_pq_of_lt hp hq hr hpq hqr)).symm
  have c3 : Nat.Coprime (p * q * r) s :=
    ((Nat.Prime.coprime_iff_not_dvd hs).2 (not_dvd_pqr_of_lt hp hq hr hs hpq hqr hrs)).symm
  rw [Nat.totient_mul c3, Nat.totient_mul c2, Nat.totient_mul c1, Nat.totient_prime hp,
    Nat.totient_prime hq, Nat.totient_prime hr, Nat.totient_prime hs]

/-- Size of `E = deg ψ_pqrs` for `5 ≤ p`: `qrs ≤ E` and `2E + 2 < M`. -/
lemma E_bounds (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (hp5 : 5 ≤ p)
    (hpq : p < q) (hqr : q < r) (hrs : r < s) :
    q * r * s ≤ (psi (p * q * r * s)).natDegree
      ∧ 2 * (psi (p * q * r * s)).natDegree + 2 < p * q * r * s := by
  have hM0 : 0 < p * q * r * s :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos) hs.pos
  have hdeg := psi_natDegree hM0
  rw [totient_pqrs hp hq hr hs hpq hqr hrs] at hdeg
  have oq := (Nat.Prime.eq_two_or_odd hq).resolve_left (by omega)
  have or' := (Nat.Prime.eq_two_or_odd hr).resolve_left (by omega)
  have os := (Nat.Prime.eq_two_or_odd hs).resolve_left (by omega)
  have hq7 : 7 ≤ q := by omega
  have hr9 : 9 ≤ r := by omega
  have hs11 : 11 ≤ s := by omega
  set φ := (p - 1) * (q - 1) * (r - 1) * (s - 1) with hφ
  set M := p * q * r * s with hMdef
  have hprod : 1920 * M ≤ 3465 * φ := by
    have h1 : 4 * p ≤ 5 * (p - 1) := by omega
    have h2 : 6 * q ≤ 7 * (q - 1) := by omega
    have h3 : 8 * r ≤ 9 * (r - 1) := by omega
    have h4 : 10 * s ≤ 11 * (s - 1) := by omega
    calc 1920 * M = 4 * p * (6 * q) * (8 * r) * (10 * s) := by rw [hMdef]; ring
      _ ≤ 5 * (p - 1) * (7 * (q - 1)) * (9 * (r - 1)) * (11 * (s - 1)) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4
      _ = 3465 * φ := by rw [hφ]; ring
  have hMbig : 3465 ≤ M := by
    calc 3465 = 5 * 7 * 9 * 11 := by norm_num
      _ ≤ M := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp5 hq7) hr9) hs11
  have hφle : φ ≤ (p - 1) * (q * r * s) := by
    calc φ = (p - 1) * ((q - 1) * (r - 1) * (s - 1)) := by rw [hφ]; ring
      _ ≤ (p - 1) * (q * r * s) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.sub_le q 1)
            (Nat.sub_le r 1)) (Nat.sub_le s 1))
  have hsplit : (p - 1) * (q * r * s) + q * r * s = M := by
    rw [← add_one_mul, Nat.sub_add_cancel (by omega), hMdef]; ring
  constructor <;> omega

lemma two_t_ge (hM : 2 ≤ M) {t : ℕ} (ht : t.Prime)
    (h2t : (2 * t) % M = 1 ∨ (2 * t) % M = M - 1) : M - 1 ≤ 2 * t := by
  rcases h2t with h | h
  · by_contra hlt
    push Not at hlt
    rw [Nat.mod_eq_of_lt (by omega)] at h
    have := ht.two_le
    omega
  · rw [← h]; exact Nat.mod_le _ _

lemma t_not_dvd (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (hp5 : 5 ≤ p)
    (hpq : p < q) (hqr : q < r) (hrs : r < s) {t : ℕ} (ht : t.Prime)
    (h2t : (2 * t) % (p * q * r * s) = 1 ∨ (2 * t) % (p * q * r * s) = p * q * r * s - 1) :
    ¬ t ∣ p * q * r * s := by
  intro hdvd
  have hts : t ≤ s := by
    rcases (Nat.Prime.dvd_mul ht).1 hdvd with h | h
    · rcases (Nat.Prime.dvd_mul ht).1 h with h | h
      · rcases (Nat.Prime.dvd_mul ht).1 h with h | h
        · rw [(Nat.prime_dvd_prime_iff_eq ht hp).1 h]; omega
        · rw [(Nat.prime_dvd_prime_iff_eq ht hq).1 h]; omega
      · rw [(Nat.prime_dvd_prime_iff_eq ht hr).1 h]; omega
    · rw [(Nat.prime_dvd_prime_iff_eq ht hs).1 h]
  have hbig : 4 * s ≤ p * q * r * s := by
    apply Nat.mul_le_mul_right
    have h1 : 5 ≤ p * q := le_trans hp5 (Nat.le_mul_of_pos_right _ hq.pos)
    have h2 : p * q ≤ p * q * r := Nat.le_mul_of_pos_right _ hr.pos
    omega
  have hs2 := hs.two_le
  have ht2 := ht.two_le
  rw [Nat.mod_eq_of_lt (by omega)] at h2t
  omega

/-- **A sampled sum `±2` gives a coefficient `±2`.** For `5 ≤ p < q < r < s` primes and a prime
`t` with `2t ≡ ±1 (mod pqrs)`, if `S(k, z) = ±2` with `k + 2z ≤ 4s`, then `Φ_pqrst` is not flat. -/
theorem not_flat_of_S (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (hp5 : 5 ≤ p)
    (hpq : p < q) (hqr : q < r) (hrs : r < s) {t : ℕ} (ht : t.Prime)
    (h2t : (2 * t) % (p * q * r * s) = 1 ∨ (2 * t) % (p * q * r * s) = p * q * r * s - 1)
    {k z : ℕ} (hy : k + 2 * z ≤ 4 * s) (hS : S p q r s k z = 2 ∨ S p q r s k z = -2) :
    ¬ ∀ x, |(cyclotomic (p * q * r * s * t) ℤ).coeff x| ≤ 1 := by
  intro hflat
  have hM : 2 ≤ p * q * r * s :=
    le_trans (two_le_mul3 hp hq hr) (Nat.le_mul_of_pos_right _ hs.pos)
  obtain ⟨hEq, hE2⟩ := E_bounds hp hq hr hs hp5 hpq hqr hrs
  have htM := two_t_ge hM ht h2t
  have hdiv := t_not_dvd hp hq hr hs hp5 hpq hqr hrs ht h2t
  have hsE : 4 * s ≤ (psi (p * q * r * s)).natDegree := by
    have : 4 * s ≤ q * r * s := by
      apply Nat.mul_le_mul_right
      have h1 : 6 ≤ q := by omega
      have h2 : q ≤ q * r := Nat.le_mul_of_pos_right _ (by omega)
      omega
    omega
  have hSabs : |S p q r s k z| = 2 := by rcases hS with h | h <;> rw [h] <;> norm_num
  rcases h2t with h1 | h1
  · have hc := coeff_inv_one hM ht hdiv h1 (by omega) k z (by omega) (by omega)
    have := hflat (t * k + z)
    rw [hc, abs_neg] at this
    unfold S at hSabs
    rw [hSabs] at this
    norm_num at this
  · have hc := coeff_inv_neg hM ht hdiv h1 (by omega) k z (by omega) (by omega) (by omega)
      (by omega)
    have := hflat (t * k + ((psi (p * q * r * s)).natDegree - z))
    rw [hc] at this
    unfold S at hSabs
    rw [hSabs] at this
    norm_num at this

end Two

/-! ### Evaluating the sampled sum below `2q` -/

section Eval

variable {p q r s : ℕ}

/-- The value of a window (`window`), as a function of the start `L` and the end `w`. -/
def V (p L w : ℕ) : ℤ :=
  (if 2 * L ≤ δ0 p (w % p) ∧ δ0 p (w % p) ≤ w then 1 else 0)
    - (if 2 * L ≤ δ1 p (w % p) ∧ δ1 p (w % p) + 1 ≤ w then 1 else 0)

lemma S_eq_line (k z : ℕ) :
    S p q r s k z = ∑ u ∈ Ico z ((k + 2 * z) / 2 + 1),
      (cyclotomic (p * q * r * s) ℤ).coeff (k + 2 * z - 2 * u) * (psi (p * q * r * s)).coeff u :=
  sum_line (d := 2) (by norm_num) _ _

/-- `ψ_pqrs(u)` below `q`. -/
lemma psi_M_lt_q (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (hpq : p < q)
    (hqr : q < r) (hrs : r < s) {u : ℕ} (hu : u < q) :
    (psi (p * q * r * s)).coeff u = if u < p then -1 else 0 := by
  have hupq : u < p * q := lt_of_lt_of_le hu (Nat.le_mul_of_pos_left q hp.pos)
  rw [psi_M_low hp hq hr hs hpq hqr hrs (by omega), Nat.mod_eq_of_lt hupq,
    psi_pq_coeff hp hq hpq.ne, if_neg (by omega)]
  split_ifs <;> simp

/-- A window sum guarded by a start `j`. -/
lemma window_shift {p : ℕ} (hp : 3 ≤ p) (hpo : p % 2 = 1) (y j L : ℕ) :
    ∑ u ∈ Ico L p, (if 2 * u ≤ y ∧ j ≤ y - 2 * u then e p (y - 2 * u - j) else 0)
      = if j ≤ y then V p L (y - j) else 0 := by
  split_ifs with hj
  · rw [V, ← window hp hpo (y - j) L]
    refine sum_congr rfl fun u _ => ?_
    by_cases h : 2 * u ≤ y - j
    · rw [if_pos ⟨by omega, by omega⟩, if_pos h, show y - 2 * u - j = y - j - 2 * u by omega]
    · rw [if_neg (by omega), if_neg h]
  · refine sum_eq_zero fun u _ => ?_
    rw [if_neg (by omega)]

/-- `ψ_pqrs(q) = 1`. -/
lemma psi_M_q (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (hpq : p < q)
    (hqr : q < r) (hrs : r < s) : (psi (p * q * r * s)).coeff q = 1 := by
  have hqpq : q < p * q := by
    have := Nat.mul_le_mul_right q hp.two_le; omega
  rw [psi_M_low hp hq hr hs hpq hqr hrs hqr, Nat.mod_eq_of_lt hqpq, psi_pq_coeff hp hq hpq.ne,
    if_pos ⟨le_rfl, by have := hp.pos; omega⟩, if_neg (by omega)]
  norm_num

/-- **The sampled sum up to `2q + 1`.** For `y = k + 2z < 2q + 2` with `k < s`, `k < 2q`:
three windows, plus the term `u = q` when `2q ≤ y`. -/
lemma S_low (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (hp3 : 3 ≤ p)
    (hpq : p < q) (hqr : q < r) (hrs : r < s) {k z : ℕ} (hks : k < s) (hk2 : k < 2 * q)
    (hy : k + 2 * z < 2 * q + 2) :
    S p q r s k z = - (V p z (k + 2 * z) + (if q ≤ k + 2 * z then V p z (k + 2 * z - q) else 0)
      + (if r ≤ k + 2 * z then V p z (k + 2 * z - r) else 0))
      + (if 2 * q ≤ k + 2 * z ∧ z ≤ q then
          (cyclotomic (p * q * r * s) ℤ).coeff (k + 2 * z - 2 * q) else 0) := by
  have hpo := (Nat.Prime.eq_two_or_odd hp).resolve_left (by omega)
  set y := k + 2 * z with hydef
  rw [S_eq_line]
  set a := fun i => (cyclotomic (p * q * r * s) ℤ).coeff i with ha
  have hL : ∑ u ∈ Ico z (y / 2 + 1), (cyclotomic (p * q * r * s) ℤ).coeff (y - 2 * u)
        * (psi (p * q * r * s)).coeff u
      = ∑ u ∈ Ico z (p + y + 1), ((if 2 * u ≤ y ∧ u < p then - a (y - 2 * u) else 0)
          + (if q = u then (if 2 * q ≤ y then a (y - 2 * u) else 0) else 0)) := by
    rw [← sum_subset (Ico_subset_Ico_right (show y / 2 + 1 ≤ p + y + 1 by omega))]
    · refine sum_congr rfl fun u hu => ?_
      rw [mem_Ico] at hu
      rcases Nat.lt_or_ge u q with huq | huq
      · rw [psi_M_lt_q hp hq hr hs hpq hqr hrs huq, if_neg (show ¬ q = u by omega), add_zero]
        by_cases hup : u < p
        · rw [if_pos hup, if_pos (show 2 * u ≤ y ∧ u < p from ⟨by omega, hup⟩)]; ring
        · rw [if_neg hup, if_neg (show ¬ (2 * u ≤ y ∧ u < p) by omega)]; ring
      · have hu' : u = q := by omega
        rw [hu', psi_M_q hp hq hr hs hpq hqr hrs, if_neg (show ¬ (2 * q ≤ y ∧ q < p) by omega),
          if_pos rfl, if_pos (show 2 * q ≤ y by omega)]
        simp [ha]
    · intro u hu hu'
      rw [mem_Ico] at hu hu'
      rw [if_neg (show ¬ (2 * u ≤ y ∧ u < p) by omega)]
      by_cases h : q = u
      · rw [if_pos h, if_neg (by omega)]; simp
      · rw [if_neg h]; simp
  have hR : ∑ u ∈ Ico z p, -((if 2 * u ≤ y ∧ 0 ≤ y - 2 * u then e p (y - 2 * u - 0) else 0)
        + (if 2 * u ≤ y ∧ q ≤ y - 2 * u then e p (y - 2 * u - q) else 0)
        + (if 2 * u ≤ y ∧ r ≤ y - 2 * u then e p (y - 2 * u - r) else 0))
      = ∑ u ∈ Ico z (p + y + 1), if 2 * u ≤ y ∧ u < p then - a (y - 2 * u) else 0 := by
    rw [← sum_subset (Ico_subset_Ico_right (show p ≤ p + y + 1 by omega))]
    · refine sum_congr rfl fun u hu => ?_
      rw [mem_Ico] at hu
      by_cases h2 : 2 * u ≤ y
      · rw [if_pos (show 2 * u ≤ y ∧ u < p from ⟨h2, hu.2⟩), ha]
        simp only
        rw [a_low hp hq hr hs hpq hqr hrs (by omega) (by omega),
          if_pos (show 2 * u ≤ y ∧ 0 ≤ y - 2 * u from ⟨h2, Nat.zero_le _⟩), Nat.sub_zero]
        by_cases hq' : q ≤ y - 2 * u
        · rw [if_pos (show 2 * u ≤ y ∧ q ≤ y - 2 * u from ⟨h2, hq'⟩), if_pos hq']
          by_cases hr' : r ≤ y - 2 * u
          · rw [if_pos (show 2 * u ≤ y ∧ r ≤ y - 2 * u from ⟨h2, hr'⟩), if_pos hr']
          · rw [if_neg (show ¬ (2 * u ≤ y ∧ r ≤ y - 2 * u) from fun h => hr' h.2), if_neg hr']
        · rw [if_neg (show ¬ (2 * u ≤ y ∧ q ≤ y - 2 * u) from fun h => hq' h.2), if_neg hq',
            if_neg (show ¬ (2 * u ≤ y ∧ r ≤ y - 2 * u) from fun h => hq' (by omega)),
            if_neg (show ¬ r ≤ y - 2 * u by omega)]
      · rw [if_neg (show ¬ (2 * u ≤ y ∧ u < p) from fun h => h2 h.1),
          if_neg (show ¬ (2 * u ≤ y ∧ 0 ≤ y - 2 * u) from fun h => h2 h.1),
          if_neg (show ¬ (2 * u ≤ y ∧ q ≤ y - 2 * u) from fun h => h2 h.1),
          if_neg (show ¬ (2 * u ≤ y ∧ r ≤ y - 2 * u) from fun h => h2 h.1)]
        simp
    · intro u hu hu'
      rw [mem_Ico] at hu hu'
      rw [if_neg (by omega)]
  rw [hL, sum_add_distrib, ← hR, sum_neg_distrib, sum_add_distrib, sum_add_distrib,
    window_shift hp3 hpo y 0 z, window_shift hp3 hpo y q z, window_shift hp3 hpo y r z,
    if_pos (Nat.zero_le y), Nat.sub_zero, sum_ite_eq]
  congr 1
  by_cases h1 : 2 * q ≤ y ∧ z ≤ q
  · rw [if_pos (show q ∈ Ico z (p + y + 1) from mem_Ico.2 ⟨h1.2, by omega⟩), if_pos h1.1,
      if_pos h1]
  · by_cases hm : q ∈ Ico z (p + y + 1)
    · rw [if_pos hm, if_neg h1, if_neg]
      rw [mem_Ico] at hm
      omega
    · rw [if_neg hm, if_neg h1]

end Eval

/-! ### The table of witnesses (`notes/moments/width.tex`, pages 7–9) -/

section Table

variable {p q r s : ℕ}

lemma mod_of_dvd_sub {p x c : ℕ} (h : p ∣ x - c) (hcx : c ≤ x) (hcp : c < p) : x % p = c := by
  obtain ⟨m, hm⟩ := h
  rw [show x = p * m + c by omega, Nat.mul_add_mod, Nat.mod_eq_of_lt hcp]

lemma mod_of_dvd_add {p x c : ℕ} (h : p ∣ x + c) (hc0 : 0 < c) (hcp : c ≤ p) :
    x % p = p - c := by
  have hp : 0 < p := by omega
  have h0 : (x + c) % p = 0 := Nat.mod_eq_zero_of_dvd h
  have hx : x % p < p := Nat.mod_lt _ hp
  rw [Nat.add_mod] at h0
  rcases Nat.eq_or_lt_of_le hcp with hc | hc
  · subst hc
    rw [Nat.mod_self, add_zero, Nat.mod_mod] at h0
    omega
  · rw [Nat.mod_eq_of_lt hc] at h0
    rcases Nat.lt_or_ge (x % p + c) p with h1 | h1
    · rw [Nat.mod_eq_of_lt h1] at h0; omega
    · rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)] at h0; omega

lemma V_small {p L w : ℕ} (h : w < 2 * L) : V p L w = 0 := by
  unfold V; rw [if_neg (by omega), if_neg (by omega)]; norm_num

lemma mod_pos_of_prime (hp : p.Prime) (hq : q.Prime) (hpq : p < q) : 0 < q % p := by
  rcases Nat.eq_zero_or_pos (q % p) with h | h
  · exfalso
    have := (Nat.prime_dvd_prime_iff_eq hp hq).1 (Nat.dvd_of_mod_eq_zero h)
    omega
  · exact h

/-- The `r`-window vanishes when the row stays below `r`. -/
lemma r_term_zero {p r L k : ℕ} (hkr : k < r) :
    (if r ≤ k + 2 * L then V p L (k + 2 * L - r) else 0) = 0 := by
  split_ifs
  · exact V_small (by omega)
  · rfl

/-- **Row A**: `q mod p` even, below `p - 1`. -/
lemma S_rowA (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (hp5 : 5 ≤ p)
    (hpq : p < q) (hqr : q < r) (hrs : r < s) (hc : q % p % 2 = 0) (hc1 : q % p < p - 1)
    (hrpq : p + q < r) :
    S p q r s (q + 1) ((p - q % p - 1) / 2) = 2 := by
  have hpo := (Nat.Prime.eq_two_or_odd hp).resolve_left (by omega)
  have hc0 := mod_pos_of_prime hp hq hpq
  have hcp : q % p < p := Nat.mod_lt _ hp.pos
  set c := q % p with hcdef
  set z := (p - c - 1) / 2 with hz
  have hdq : p ∣ q - c := Nat.dvd_sub_mod q
  rewrite [S_low hp hq hr hs (by omega) hpq hqr hrs (by omega) (by omega) (by omega),
    r_term_zero (r := r) (p := p) (L := z) (k := q + 1) (by omega), if_pos (show q ≤ q + 1 + 2 * z by omega),
    if_neg (show ¬ (2 * q ≤ q + 1 + 2 * z ∧ z ≤ q) by omega)]
  have e0 : q + 1 + 2 * z = (q - c) + p * 1 := by omega
  have h0 : (q + 1 + 2 * z) % p = 0 := by
    rw [e0]; exact Nat.mod_eq_zero_of_dvd (dvd_add hdq (dvd_mul_right p 1))
  have h1 : (q + 1 + 2 * z - q) % p = p - c := by
    rw [show q + 1 + 2 * z - q = p - c by omega, Nat.mod_eq_of_lt (by omega)]
  unfold V δ0 δ1
  rw [h0, h1]
  split_ifs <;> first | omega | (exfalso; assumption)

/-- **Row B**: `q ≡ -1 (mod p)`. -/
lemma S_rowB (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (hp5 : 5 ≤ p)
    (hpq : p < q) (hqr : q < r) (hrs : r < s) (hc : q % p = p - 1) (hrpq : p + q < r) :
    S p q r s q 1 = -2 := by
  have hpo := (Nat.Prime.eq_two_or_odd hp).resolve_left (by omega)
  have hdq : p ∣ q - (p - 1) := by
    have := Nat.dvd_sub_mod (n := p) q
    rwa [hc] at this
  rewrite [S_low (k := q) (z := 1) hp hq hr hs (by omega) hpq hqr hrs (by omega) (by omega) (by omega),
    r_term_zero (r := r) (p := p) (L := 1) (k := q) (by omega), if_pos (show q ≤ q + 2 * 1 by omega),
    if_neg (show ¬ (2 * q ≤ q + 2 * 1 ∧ 1 ≤ q) by omega)]
  simp only [Nat.mul_one]
  have e0 : q + 2 - 1 = (q - (p - 1)) + p * 1 := by omega
  have h0 : (q + 2) % p = 1 := by
    apply mod_of_dvd_sub _ (by omega) (by omega)
    rw [e0]; exact dvd_add hdq (dvd_mul_right p 1)
  have h1 : (q + 2 - q) % p = 2 := by
    rw [show q + 2 - q = 2 by omega, Nat.mod_eq_of_lt (by omega)]
  unfold V δ0 δ1
  rw [h0, h1]
  split_ifs <;> first | omega | (exfalso; assumption)

set_option maxHeartbeats 1000000 in
/-- **Row C**: `q mod p` odd, above `1`. -/
lemma S_rowC (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (hp5 : 5 ≤ p)
    (hpq : p < q) (hqr : q < r) (hrs : r < s) (hc : q % p % 2 = 1) (hc1 : 1 < q % p)
    (hrpq : p + q < r) :
    S p q r s (q + p + 1 - q % p) ((p - 1) / 2) = 2 := by
  have hpo := (Nat.Prime.eq_two_or_odd hp).resolve_left (by omega)
  have hqo := (Nat.Prime.eq_two_or_odd hq).resolve_left (by omega)
  have hcp : q % p < p := Nat.mod_lt _ hp.pos
  set c := q % p with hcdef
  set z := (p - 1) / 2 with hz
  have hdq : p ∣ q - c := Nat.dvd_sub_mod q
  -- `q - c` is an even multiple of `p`, so `q ≥ 2p + c`
  have hq2 : 2 * p + c ≤ q := by
    obtain ⟨m, hm⟩ := hdq
    rcases Nat.lt_or_ge m 2 with h | h
    · rcases (show m = 0 ∨ m = 1 by omega) with h | h
      · rw [h, mul_zero] at hm; omega
      · rw [h, mul_one] at hm; omega
    · have := Nat.mul_le_mul_left p h; omega
  rewrite [S_low hp hq hr hs (by omega) hpq hqr hrs (by omega) (by omega) (by omega),
    r_term_zero (r := r) (p := p) (L := z) (k := q + p + 1 - c) (by omega),
    if_pos (show q ≤ q + p + 1 - c + 2 * z by omega),
    if_neg (show ¬ (2 * q ≤ q + p + 1 - c + 2 * z ∧ z ≤ q) by omega)]
  have e0 : q + p + 1 - c + 2 * z = (q - c) + p * 2 := by omega
  have h0 : (q + p + 1 - c + 2 * z) % p = 0 := by
    rw [e0]; exact Nat.mod_eq_zero_of_dvd (dvd_add hdq (dvd_mul_right p 2))
  have e1 : q + p + 1 - c + 2 * z - q - (p - c) = p * 1 := by omega
  have h1 : (q + p + 1 - c + 2 * z - q) % p = p - c := by
    apply mod_of_dvd_sub _ (by omega) (by omega)
    rw [e1]; exact dvd_mul_right p 1
  unfold V δ0 δ1
  rw [h0, h1]
  split_ifs <;> first | omega | (exfalso; assumption)

lemma q_ge_of_mod_one (hp : p.Prime) (hq : q.Prime) (hp5 : 5 ≤ p) (hpq : p < q)
    (hc : q % p = 1) : 2 * p + 1 ≤ q := by
  have hpo := (Nat.Prime.eq_two_or_odd hp).resolve_left (by omega)
  have hqo := (Nat.Prime.eq_two_or_odd hq).resolve_left (by omega)
  have hdq : p ∣ q - 1 := by
    have := Nat.dvd_sub_mod (n := p) q
    rwa [hc] at this
  obtain ⟨m, hm⟩ := hdq
  rcases Nat.lt_or_ge m 2 with h | h
  · rcases (show m = 0 ∨ m = 1 by omega) with h | h
    · rw [h, mul_zero] at hm; omega
    · rw [h, mul_one] at hm; omega
  · have := Nat.mul_le_mul_left p h; omega

set_option maxHeartbeats 1000000 in
/-- **Row D**: `q ≡ 1 (mod p)` and `r > 2q - p - 2`. -/
lemma S_rowD (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (hp5 : 5 ≤ p)
    (hpq : p < q) (hqr : q < r) (hrs : r < s) (hc : q % p = 1) (hrK : 2 * q - p - 2 < r) :
    S p q r s (2 * q - p - 2) ((p + 3) / 2) = -2 := by
  have hpo := (Nat.Prime.eq_two_or_odd hp).resolve_left (by omega)
  have hq2 := q_ge_of_mod_one hp hq hp5 hpq hc
  have hdq : p ∣ q - 1 := by
    have := Nat.dvd_sub_mod (n := p) q
    rwa [hc] at this
  set z := (p + 3) / 2 with hz
  set k := 2 * q - p - 2 with hk
  rewrite [S_low (k := k) (z := z) hp hq hr hs (by omega) hpq hqr hrs (by omega) (by omega)
    (by omega), r_term_zero (r := r) (p := p) (L := z) (k := k) (by omega),
    if_pos (show q ≤ k + 2 * z by omega), if_pos (show 2 * q ≤ k + 2 * z ∧ z ≤ q by omega),
    show k + 2 * z - 2 * q = 1 by omega,
    a_low (i := 1) hp hq hr hs hpq hqr hrs (by omega) (by omega),
    if_neg (show ¬ q ≤ 1 by omega), if_neg (show ¬ r ≤ 1 by omega), e_one hp.two_le]
  have e0 : k + 2 * z - 3 = (q - 1) * 2 := by omega
  have h0 : (k + 2 * z) % p = 3 := by
    apply mod_of_dvd_sub _ (by omega) (by omega)
    rw [e0]; exact Dvd.dvd.mul_right hdq 2
  have e1 : k + 2 * z - q - 2 = q - 1 := by omega
  have h1 : (k + 2 * z - q) % p = 2 := by
    apply mod_of_dvd_sub _ (by omega) (by omega)
    rw [e1]; exact hdq
  unfold V δ0 δ1
  rw [h0, h1]
  split_ifs <;> first | omega | (exfalso; assumption)

/-- In rows E–G (`q ≡ 1`, `p + q < r`): the multiples `r - b` and `q - 1` are `p` apart. -/
lemma gap_rq (hp : p.Prime) (hr : r.Prime) (hpq : p < q) (hqr : q < r)
    (hc : q % p = 1) (hrpq : p + q < r) :
    p ≤ (r - r % p) - (q - 1) := by
  have hdq : p ∣ q - 1 := by
    have := Nat.dvd_sub_mod (n := p) q
    rwa [hc] at this
  have hdr : p ∣ r - r % p := Nat.dvd_sub_mod r
  have hb : r % p < p := Nat.mod_lt _ hp.pos
  exact Nat.le_of_dvd (by omega) (Nat.dvd_sub hdr hdq)

set_option maxHeartbeats 1000000 in
/-- **Row E**: `q ≡ 1`, `p + q < r ≤ 2q - p - 2`, `r mod p` even below `p - 1`. -/
lemma S_rowE (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (hp5 : 5 ≤ p)
    (hpq : p < q) (hqr : q < r) (hrs : r < s) (hc : q % p = 1) (hrK : r ≤ 2 * q - p - 2)
    (hrpq : p + q < r) (hb : r % p % 2 = 0) (hb1 : r % p < p - 1) :
    S p q r s (r + 1) ((p - r % p - 1) / 2) = 2 := by
  have hpo := (Nat.Prime.eq_two_or_odd hp).resolve_left (by omega)
  have hro := (Nat.Prime.eq_two_or_odd hr).resolve_left (by omega)
  have hso := (Nat.Prime.eq_two_or_odd hs).resolve_left (by omega)
  have hb0 := mod_pos_of_prime hp hr (by omega)
  have hgap := gap_rq hp hr hpq hqr hc hrpq
  have hdq : p ∣ q - 1 := by
    have := Nat.dvd_sub_mod (n := p) q
    rwa [hc] at this
  have hdr : p ∣ r - r % p := Nat.dvd_sub_mod r
  set b := r % p with hbdef
  set z := (p - b - 1) / 2 with hz
  rewrite [S_low (k := r + 1) (z := z) hp hq hr hs (by omega) hpq hqr hrs (by omega) (by omega)
    (by omega), if_pos (show q ≤ r + 1 + 2 * z by omega), if_pos (show r ≤ r + 1 + 2 * z by omega),
    if_neg (show ¬ (2 * q ≤ r + 1 + 2 * z ∧ z ≤ q) by omega)]
  have e0 : r + 1 + 2 * z = (r - b) + p * 1 := by omega
  have h0 : (r + 1 + 2 * z) % p = 0 := by
    rw [e0]; exact Nat.mod_eq_zero_of_dvd (dvd_add hdr (dvd_mul_right p 1))
  have e1 : r + 1 + 2 * z - q + 1 = ((r - b) - (q - 1)) + p * 1 := by omega
  have h1 : (r + 1 + 2 * z - q) % p = p - 1 := by
    apply mod_of_dvd_add _ (by omega) (by omega)
    rw [e1]; exact dvd_add (Nat.dvd_sub hdr hdq) (dvd_mul_right p 1)
  have h2 : (r + 1 + 2 * z - r) % p = p - b := by
    rw [show r + 1 + 2 * z - r = p - b by omega, Nat.mod_eq_of_lt (by omega)]
  have v0 : V p z (r + 1 + 2 * z) = -1 := by
    unfold V δ0 δ1; rw [h0]; split_ifs <;> first | omega | (exfalso; assumption)
  have v1 : V p z (r + 1 + 2 * z - q) = 0 := by
    unfold V δ0 δ1; rw [h1]; split_ifs <;> first | omega | (exfalso; assumption)
  have v2 : V p z (r + 1 + 2 * z - r) = -1 := by
    unfold V δ0 δ1; rw [h2]; split_ifs <;> first | omega | (exfalso; assumption)
  rw [v0, v1, v2]; norm_num

set_option maxHeartbeats 1000000 in
/-- **Row F**: `q ≡ 1`, `p + q < r ≤ 2q - p - 2`, `r mod p` odd, `s` beyond the row. -/
lemma S_rowF (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (hp5 : 5 ≤ p)
    (hpq : p < q) (hqr : q < r) (hrs : r < s) (hc : q % p = 1) (hrK : r ≤ 2 * q - p - 2)
    (hrpq : p + q < r) (hb : r % p % 2 = 1) (hsk : r + p - r % p < s) :
    S p q r s (r + p - r % p) 1 = -2 := by
  have hpo := (Nat.Prime.eq_two_or_odd hp).resolve_left (by omega)
  have hgap := gap_rq hp hr hpq hqr hc hrpq
  have hdq : p ∣ q - 1 := by
    have := Nat.dvd_sub_mod (n := p) q
    rwa [hc] at this
  have hdr : p ∣ r - r % p := Nat.dvd_sub_mod r
  have hbp : r % p < p := Nat.mod_lt _ hp.pos
  set b := r % p with hbdef
  rewrite [S_low (k := r + p - b) (z := 1) hp hq hr hs (by omega) hpq hqr hrs hsk (by omega)
    (by omega), if_pos (show q ≤ r + p - b + 2 * 1 by omega),
    if_pos (show r ≤ r + p - b + 2 * 1 by omega),
    if_neg (show ¬ (2 * q ≤ r + p - b + 2 * 1 ∧ 1 ≤ q) by omega)]
  have e0 : r + p - b + 2 * 1 - 2 = (r - b) + p * 1 := by omega
  have h0 : (r + p - b + 2 * 1) % p = 2 := by
    apply mod_of_dvd_sub _ (by omega) (by omega)
    rw [e0]; exact dvd_add hdr (dvd_mul_right p 1)
  have e1 : r + p - b + 2 * 1 - q - 1 = ((r - b) - (q - 1)) + p * 1 := by omega
  have h1 : (r + p - b + 2 * 1 - q) % p = 1 := by
    apply mod_of_dvd_sub _ (by omega) (by omega)
    rw [e1]; exact dvd_add (Nat.dvd_sub hdr hdq) (dvd_mul_right p 1)
  have h2 : (r + p - b + 2 * 1 - r) % p = if b = 1 then 1 else p + 2 - b := by
    split_ifs with hb1
    · apply mod_of_dvd_sub _ (by omega) (by omega)
      rw [show r + p - b + 2 * 1 - r - 1 = p * 1 by omega]; exact dvd_mul_right p 1
    · rw [show r + p - b + 2 * 1 - r = p + 2 - b by omega, Nat.mod_eq_of_lt (by omega)]
  have v0 : V p 1 (r + p - b + 2 * 1) = 0 := by
    unfold V δ0 δ1; rw [h0]; split_ifs <;> first | omega | (exfalso; assumption)
  have v1 : V p 1 (r + p - b + 2 * 1 - q) = 1 := by
    unfold V δ0 δ1; rw [h1]; split_ifs <;> first | omega | (exfalso; assumption)
  have v2 : V p 1 (r + p - b + 2 * 1 - r) = 1 := by
    unfold V δ0 δ1; rw [h2]; split_ifs <;> first | omega | (exfalso; assumption)
  rw [v0, v1, v2]; norm_num

lemma e_of_mod {p x : ℕ} (h0 : x % p ≠ 0) (h1 : x % p ≠ 1) : e p x = 0 := by
  rw [e, if_neg h0, if_neg h1]; norm_num

set_option maxHeartbeats 1000000 in
/-- **Row G**: `q ≡ 1`, `r ≡ -1 (mod p)`, `p + q < r ≤ 2q - p - 2`: line `y = 2r`. -/
lemma S_rowG (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (hp5 : 5 ≤ p)
    (hpq : p < q) (hqr : q < r) (hrs : r < s) (hc : q % p = 1) (hb : r % p = p - 1)
    (hrK : r ≤ 2 * q - p - 2) (hrpq : p + q < r) :
    S p q r s (2 * (r - q - p + 2)) (q + p - 2) = 2 := by
  have hdq : p ∣ q - 1 := by
    have := Nat.dvd_sub_mod (n := p) q
    rwa [hc] at this
  have hdr1 : p ∣ r + 1 := by
    have h := Nat.dvd_sub_mod (n := p) r
    rw [hb] at h
    rw [show r + 1 = (r - (p - 1)) + p * 1 by have := Nat.mod_lt r hp.pos; omega]
    exact dvd_add h (dvd_mul_right p 1)
  set k := 2 * (r - q - p + 2) with hk
  have hdk : p ∣ k := by
    rw [hk, show r - q - p + 2 = (r + 1) - (q - 1) - p by omega]
    exact Dvd.dvd.mul_left (Nat.dvd_sub (Nat.dvd_sub hdr1 hdq) (dvd_refl p)) 2
  have hpq2 : 2 * q ≤ p * q := Nat.mul_le_mul_right q hp.two_le
  have hrpq' : r < p * q := by omega
  have hψ : ∀ u, u < r → (psi (p * q * r * s)).coeff u
      = (if q ≤ u ∧ u < q + p then 1 else 0) - (if u < p then 1 else 0) := by
    intro u hu
    rw [psi_M_low hp hq hr hs hpq hqr hrs hu, Nat.mod_eq_of_lt (by omega),
      psi_pq_coeff hp hq hpq.ne]
  rw [S_eq_line, show k + 2 * (q + p - 2) = 2 * r by omega, Nat.mul_div_cancel_left r two_pos,
    sum_Ico_succ_top (by omega), sum_eq_sum_Ico_succ_bot (by omega),
    sum_eq_sum_Ico_succ_bot (by omega)]
  have hrest : ∑ u ∈ Ico (q + p - 2 + 1 + 1) r, (cyclotomic (p * q * r * s) ℤ).coeff (2 * r - 2 * u)
      * (psi (p * q * r * s)).coeff u = 0 := by
    refine sum_eq_zero fun u hu => ?_
    rw [mem_Ico] at hu
    rw [hψ u hu.2, if_neg (by omega), if_neg (by omega)]; ring
  rw [hrest, hψ _ (by omega), hψ _ (by omega), if_pos ⟨by omega, by omega⟩, if_neg (by omega),
    if_pos ⟨by omega, by omega⟩, if_neg (by omega), Nat.sub_self,
    cyclotomic_coeff_zero ℤ (le_trans (two_le_mul3 hp hq hr) (Nat.le_mul_of_pos_right _ hs.pos)),
    psi_M_r hp hq hr hs hpq hqr hrs hrpq', psi_pq_coeff hp hq hpq.ne, if_neg (by omega),
    if_neg (by omega), show 2 * r - 2 * (q + p - 2) = k by omega,
    show 2 * r - 2 * (q + p - 2 + 1) = k - 2 by omega,
    a_low (i := k) hp hq hr hs hpq hqr hrs (by omega) (by omega),
    a_low (i := k - 2) hp hq hr hs hpq hqr hrs (by omega) (by omega),
    if_neg (show ¬ r ≤ k by omega), if_neg (show ¬ r ≤ k - 2 by omega)]
  have ek : e p k = 1 := by
    rw [e, Nat.mod_eq_zero_of_dvd hdk]; simp
  have ek2 : e p (k - 2) = 0 := by
    have : (k - 2) % p = p - 2 := by
      apply mod_of_dvd_add _ (by omega) (by omega)
      rw [show k - 2 + 2 = k by omega]; exact hdk
    exact e_of_mod (by omega) (by omega)
  have ekq : q ≤ k → e p (k - q) = 0 := by
    intro hqk
    have : (k - q) % p = p - 1 := by
      apply mod_of_dvd_add _ (by omega) (by omega)
      rw [show k - q + 1 = k - (q - 1) by omega]; exact Nat.dvd_sub hdk hdq
    exact e_of_mod (by omega) (by omega)
  have ekq2 : q ≤ k - 2 → e p (k - 2 - q) = 0 := by
    intro hqk
    have : (k - 2 - q) % p = p - 3 := by
      apply mod_of_dvd_add _ (by omega) (by omega)
      rw [show k - 2 - q + 3 = k - (q - 1) by omega]; exact Nat.dvd_sub hdk hdq
    exact e_of_mod (by omega) (by omega)
  rw [ek, ek2]
  by_cases h1 : q ≤ k
  · rw [if_pos h1, ekq h1]
    by_cases h2 : q ≤ k - 2
    · rw [if_pos h2, ekq2 h2]; ring
    · rw [if_neg h2]; ring
  · rw [if_neg h1, if_neg (show ¬ q ≤ k - 2 by omega)]; ring

lemma S_zero (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (z : ℕ) :
    S p q r s 0 z = (psi (p * q * r * s)).coeff z := by
  unfold S
  rw [sum_range_one, cyclotomic_coeff_zero ℤ
    (le_trans (two_le_mul3 hp hq hr) (Nat.le_mul_of_pos_right _ hs.pos)), one_mul,
    if_pos (by simp), show 0 + 2 * z - 0 = 2 * z by omega, Nat.mul_div_cancel_left z two_pos]

/-- **Row zero**: `r < p + q` gives `ψ_pqrs(r) = 2`. -/
lemma S_row0 (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : p < q) (hqr : q < r) (hrs : r < s) (hrpq : r < p + q) : S p q r s 0 r = 2 := by
  have hpq2 : 2 * q ≤ p * q := Nat.mul_le_mul_right q hp.two_le
  rw [S_zero hp hq hr hs, psi_M_r hp hq hr hs hpq hqr hrs (by omega), psi_pq_coeff hp hq hpq.ne,
    if_pos ⟨by omega, by omega⟩, if_neg (by omega)]
  norm_num

/-- **The fallback of row F**: `q + p ≤ s < r + p` gives `ψ_pqrs(s) = 2`. -/
lemma S_rowS (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : p < q) (hqr : q < r) (hrs : r < s) (hqps : q + p ≤ s) (hsr : s < r + p)
    (hspq : s < p * q) : S p q r s 0 s = 2 := by
  rw [S_zero hp hq hr hs, psi_M_s hp hq hr hs hpq hqr hrs (by omega) hspq,
    psi_pq_coeff hp hq hpq.ne, psi_pq_coeff hp hq hpq.ne, if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_pos (by omega)]
  norm_num

/-! ### Theorem 1 of `notes/moments/width.tex` -/

/-- **The inverse of two is never flat.** Let `5 ≤ p < q < r < s` be primes and `t` a prime with
`2t ≡ ±1 (mod pqrs)`. Then `Φ_pqrst` has a coefficient `±2`; no other condition on `q, r, s, t`
(Theorem 1 of `notes/moments/width.tex`, a note by a model of OpenAI). -/
theorem not_flat_inv_two {p q r s t : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (ht : t.Prime) (hp5 : 5 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (h2t : (2 * t) % (p * q * r * s) = 1 ∨ (2 * t) % (p * q * r * s) = p * q * r * s - 1) :
    ¬ ∀ x, |(cyclotomic (p * q * r * s * t) ℤ).coeff x| ≤ 1 := by
  have hpo := (Nat.Prime.eq_two_or_odd hp).resolve_left (by omega)
  have hqo := (Nat.Prime.eq_two_or_odd hq).resolve_left (by omega)
  have hro := (Nat.Prime.eq_two_or_odd hr).resolve_left (by omega)
  have hso := (Nat.Prime.eq_two_or_odd hs).resolve_left (by omega)
  have hpq2 : 2 * q ≤ p * q := Nat.mul_le_mul_right q hp.two_le
  have go := fun {k z : ℕ} (hy : k + 2 * z ≤ 4 * s)
      (hS : S p q r s k z = 2 ∨ S p q r s k z = -2) =>
    not_flat_of_S hp hq hr hs hp5 hpq hqr hrs ht h2t hy hS
  -- row zero
  rcases Nat.lt_or_ge r (p + q) with hrpq | hrpq
  · exact go (by omega) (Or.inl (S_row0 hp hq hr hs hpq hqr hrs hrpq))
  replace hrpq : p + q < r := by omega
  have hc0 := mod_pos_of_prime hp hq hpq
  have hcp : q % p < p := Nat.mod_lt _ hp.pos
  have hbp : r % p < p := Nat.mod_lt _ hp.pos
  by_cases hc1 : q % p = 1
  · -- rows D–G and the fallback
    rcases Nat.lt_or_ge (2 * q - p - 2) r with hrK | hrK
    · exact go (by omega) (Or.inr (S_rowD hp hq hr hs hp5 hpq hqr hrs hc1 hrK))
    have hb0 := mod_pos_of_prime hp hr (by omega)
    by_cases hbe : r % p = p - 1
    · exact go (by omega) (Or.inl (S_rowG hp hq hr hs hp5 hpq hqr hrs hc1 hbe hrK hrpq))
    rcases Nat.mod_two_eq_zero_or_one (r % p) with hb2 | hb2
    · exact go (by omega) (Or.inl (S_rowE hp hq hr hs hp5 hpq hqr hrs hc1 hrK hrpq hb2 (by omega)))
    · rcases Nat.lt_or_ge (r + p - r % p) s with hsk | hsk
      · exact go (by omega) (Or.inr (S_rowF hp hq hr hs hp5 hpq hqr hrs hc1 hrK hrpq hb2 hsk))
      · exact go (by omega) (Or.inl (S_rowS hp hq hr hs hpq hqr hrs (by omega) (by omega)
          (by omega)))
  · -- rows A–C
    by_cases hce : q % p = p - 1
    · exact go (by omega) (Or.inr (S_rowB hp hq hr hs hp5 hpq hqr hrs hce hrpq))
    rcases Nat.mod_two_eq_zero_or_one (q % p) with hc2 | hc2
    · exact go (by omega) (Or.inl (S_rowA hp hq hr hs hp5 hpq hqr hrs hc2 (by omega) hrpq))
    · exact go (by omega) (Or.inl (S_rowC hp hq hr hs hp5 hpq hqr hrs hc2 (by omega) hrpq))

end Table

end InvSample

end Quinary
