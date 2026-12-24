import Math.NumberTheory.Cyclotomic.Quinary.PairsShift
import Math.NumberTheory.Cyclotomic.Quinary.ShortRel

/-!
# The row `k₀` of the step-one proof at column one

Setting of `FamilyPairs.lean`: `3 ≤ p < q < r` primes, `q ≡ -1 (mod p)`, `r ≡ ε = ±1 (mod pq)`,
`m = pqr`, a class `s ≡ 1/w (mod m)` with `w ≡ 1 (mod pq)`, `φ(pq) w < r`. Put
`K₀ = q - p + 1` and `k₀ = K₀ r - (pq - q)`.

* `Base.col_one_k0`: for both signs of `r`, `ψ_m(1) [X^{s k₀ + 1}] Φ_{ms} = a_m(k₀) = 1`
  (step-one proof, after (4): `P_1 = Q_1 = c`, `c = 1` in row `k₀`).

The column value is formula (1) (`Base.coeff_eq_V`, `HeightTwo.V_formula`) at `J = K₀`,
`I = L = 0`: the `F` part vanishes and the `G` part is `B(K₀) - B(K₀ - p + 1) = 1` (`ε = 1`)
or `B(K₀) - B(K₀ - 2) = 1` (`ε = -1`). The row value is the class formula of `Φ_{pq·r}`.

Notes: notes/coordinated-proof/step-one.md (rows `k₀`, `k₁`).
-/

open Polynomial Finset

namespace Quinary.Window

variable {p q r s w : ℕ}

/-- `sum_step` with the step `+1`. -/
lemma sum_step_pos (hp : p.Prime) (hq : q.Prime) (hpq : p < q) {N0 N : ℕ} (h0 : 1 ≤ N0)
    (h1 : N0 ≤ N) (h2 : N ≤ p * q) (f : ℕ → ℤ) (hf0 : ∀ d, d < N0 → f d = 0)
    (hf1 : ∀ d, N0 ≤ d → d < N → f d = 1) :
    ∑ d ∈ range N, (cyclotomic (p * q) ℤ).coeff d * f d = Bv p q (N - 1) - Bv p q (N0 - 1) := by
  have h := sum_step hp hq hpq h0 h1 h2 (fun d => -f d) (fun d hd => by rw [hf0 d hd]; ring)
    (fun d hd1 hd2 => by rw [hf1 d hd1 hd2])
  simp only [mul_neg, sum_neg_distrib] at h
  linarith

/-- `p ∣ q + 1` from `q ≡ -1 (mod p)`, and `2p ≤ q + 1`. -/
lemma k0_aux (hp : p.Prime) (hpq : p < q) (hq1 : q % p = p - 1) :
    p ∣ q + 1 ∧ 2 * p ≤ q + 1 := by
  have hq1p : p ∣ q + 1 := Dvd.intro (q / p + 1) (by
    have := Nat.div_add_mod q p; rw [hq1] at this; rw [mul_add]; have := hp.two_le; omega)
  refine ⟨hq1p, ?_⟩
  obtain ⟨a, ha⟩ := hq1p
  have ha2 : 2 ≤ a := by
    rcases Nat.lt_or_ge a 2 with h | h
    · interval_cases a <;> simp at ha; omega
    · exact h
  have := Nat.mul_le_mul_left p ha2
  omega

/-- The binary sums used in row `k₀`: `B(K₀) = B(K₀ - p) = 1` and `B(K₀ - a) = 0` for
`1 ≤ a < p`. -/
lemma k0_B (hp : p.Prime) (hp3 : 3 ≤ p) (hpq : p < q) (hq1 : q % p = p - 1) :
    Bv p q (q - p + 1) = 1 ∧ Bv p q (q - p + 1 - p) = 1
      ∧ ∀ a, 1 ≤ a → a < p → Bv p q (q - p + 1 - a) = 0 := by
  obtain ⟨hq1p, h2p⟩ := k0_aux hp hpq hq1
  have hK : p ∣ q - p + 1 := by
    have := Nat.dvd_sub hq1p (dvd_refl p); rwa [show q + 1 - p = q - p + 1 by omega] at this
  have hK' : p ∣ q - p + 1 - p := Nat.dvd_sub hK (dvd_refl p)
  refine ⟨?_, ?_, fun a ha1 ha2 => ?_⟩
  · rw [B_lt_q hp (by omega), if_pos hK]
  · rw [B_lt_q hp (by omega), if_pos hK']
  · rw [B_lt_q hp (by omega), if_neg]
    intro h
    have h' := Nat.dvd_sub hK h
    rw [show q - p + 1 - (q - p + 1 - a) = a by omega] at h'
    exact absurd (Nat.le_of_dvd (by omega) h') (by omega)

/-- `F_{K₀+1}(K₀) = 0`. -/
lemma F_k0 (hp : p.Prime) (hq : q.Prime) (hp3 : 3 ≤ p) (hpq : p < q) (hq1 : q % p = p - 1) :
    HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (q - p + 1 + 1)
      ((q - p + 1 : ℕ) : ZMod (p * q)) = 0 := by
  have hpq5 : 3 * q ≤ p * q := Nat.mul_le_mul_right q hp3
  obtain ⟨-, h2p⟩ := k0_aux hp hpq hq1
  obtain ⟨hB0, hB1, -⟩ := k0_B hp hp3 hpq hq1
  unfold HeightTwo.F
  rw [sum_step hp hq hpq (N0 := q - p + 1 - p + 1) (N := q - p + 1 + 1) (by omega) (by omega)
    (by omega)]
  · rw [Nat.add_sub_cancel, Nat.add_sub_cancel, hB0, hB1]; ring
  · intro d hd
    have : ((q - p + 1 : ℕ) : ZMod (p * q)) - (d : ZMod (p * q)) = ((q - p + 1 - d : ℕ) : ZMod (p * q)) := by
      rw [Nat.cast_sub (by omega)]
    rw [this, Psi_nat hp hq hpq (by omega), if_neg (by omega), if_neg (by omega)]; ring
  · intro d hd1 hd2
    have : ((q - p + 1 : ℕ) : ZMod (p * q)) - (d : ZMod (p * q)) = ((q - p + 1 - d : ℕ) : ZMod (p * q)) := by
      rw [Nat.cast_sub (by omega)]
    rw [this, Psi_nat hp hq hpq (by omega), if_neg (by omega), if_pos (by omega)]; ring

/-- `G_{K₀+1,1}(q + j) = 1` for `1 ≤ j ≤ p - 2` and both signs of `r`. -/
lemma G_k0 (hp : p.Prime) (hq : q.Prime) (hp3 : 3 ≤ p) (hpq : p < q) (hq1 : q % p = p - 1)
    {r B j : ℕ} (hj1 : 1 ≤ j) (hjp : j ≤ p - 2)
    (hr1' : (r : ZMod (p * q)) = 1 ∨ (r : ZMod (p * q)) = -1)
    (hBcast : ((B : ℕ) : ZMod (p * q)) = ((q + j : ℕ) : ZMod (p * q))) :
    HeightTwo.G (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (r : ZMod (p * q)) (q - p + 1 + 1) 1
      ((B : ℕ) : ZMod (p * q)) = 1 := by
  have hpq5 : 3 * q ≤ p * q := Nat.mul_le_mul_right q hp3
  obtain ⟨-, h2p⟩ := k0_aux hp hpq hq1
  obtain ⟨hB0, -, hBa⟩ := k0_B hp hp3 hpq hq1
  unfold HeightTwo.G
  simp only [F_one hp hq]
  rcases hr1' with hr1' | hr1'
  · -- `ε = 1`: the argument is `2q + 1 + j - p - d`
    have harg : ∀ d, d ≤ q - p + 1 → ((B : ℕ) : ZMod (p * q))
        + (r : ZMod (p * q)) * ((q - p + 1 + 1 - 1 - d : ℕ) : ZMod (p * q))
        = ((2 * q + 1 + j - p - d : ℕ) : ZMod (p * q)) := by
      intro d hd
      rw [hBcast, hr1', show q - p + 1 + 1 - 1 - d = q - p + 1 - d by omega]
      have h1 : d ≤ q - p + 1 := hd
      have h2 : p ≤ q := hpq.le
      have h3 : p + d ≤ 2 * q + 1 + j := by omega
      rw [show 2 * q + 1 + j - p - d = (2 * q + 1 + j) - (p + d) by omega, Nat.cast_sub h3]
      push_cast [Nat.cast_sub h1, Nat.cast_sub h2]
      ring
    rw [sum_step_pos hp hq hpq (N0 := q - p + 1 - (p - j) + 1) (N := q - p + 1 + 1) (by omega)
      (by omega) (by omega)]
    · rw [Nat.add_sub_cancel, Nat.add_sub_cancel, hB0, hBa (p - j) (by omega) (by omega)]
      ring
    · intro d hd
      rw [harg d (by omega), Psi_nat hp hq hpq (by omega), if_neg (by omega), if_neg (by omega)]
      ring
    · intro d hd1 hd2
      rw [harg d (by omega), Psi_nat hp hq hpq (by omega), if_pos (by omega), if_neg (by omega)]
      ring
  · -- `ε = -1`: the argument is `p - 1 + j + d`
    have harg : ∀ d, d ≤ q - p + 1 → ((B : ℕ) : ZMod (p * q))
        + (r : ZMod (p * q)) * ((q - p + 1 + 1 - 1 - d : ℕ) : ZMod (p * q))
        = ((p - 1 + j + d : ℕ) : ZMod (p * q)) := by
      intro d hd
      rw [hBcast, hr1', show q - p + 1 + 1 - 1 - d = q - p + 1 - d by omega]
      have h1 : d ≤ q - p + 1 := hd
      have h2 : p ≤ q := hpq.le
      have h3 : 1 ≤ p := by omega
      push_cast [Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_sub h3]
      ring
    rw [sum_step_pos hp hq hpq (N0 := q - p + 1 - j) (N := q - p + 1 + 1) (by omega) (by omega)
      (by omega)]
    · rw [Nat.add_sub_cancel, show q - p + 1 - j - 1 = q - p + 1 - (j + 1) by omega, hB0,
        hBa (j + 1) (by omega) (by omega)]
      ring
    · intro d hd
      rw [harg d (by omega), Psi_nat hp hq hpq (by omega), if_neg (by omega), if_neg (by omega)]
      ring
    · intro d hd1 hd2
      rw [harg d (by omega), Psi_nat hp hq hpq (by omega), if_pos (by omega), if_neg (by omega)]
      ring

/-- The row value: `a_pqr(k₀) = 1` for both signs of `r` (class formula of `Φ_{pq·r}`). -/
lemma row_k0 (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hp3 : 3 ≤ p) (hpq : p < q)
    (hqr : q < r) (hq1 : q % p = p - 1) (hr1 : r % (p * q) = 1 ∨ r % (p * q) = p * q - 1)
    (hnr : p * q < r) :
    (cyclotomic (p * q * r) ℤ).coeff ((q - p + 1) * r - (p * q - q)) = 1 := by
  have hpq5 : 3 * q ≤ p * q := Nat.mul_le_mul_right q hp3
  have : NeZero (p * q) := ⟨by omega⟩
  have hn2 : 2 ≤ p * q := by omega
  obtain ⟨-, h2p⟩ := k0_aux hp hpq hq1
  obtain ⟨hB0, hB1, hBa⟩ := k0_B hp hp3 hpq hq1
  have hB2 := hBa 1 le_rfl (by omega)
  have hdiv : ¬ r ∣ p * q := by
    intro h
    rcases (Nat.Prime.dvd_mul hr).1 h with h | h
    · exact absurd (Nat.le_of_dvd hp.pos h) (by omega)
    · exact absurd (Nat.le_of_dvd hq.pos h) (by omega)
  obtain ⟨K, hK⟩ : ∃ K, K = q - p + 1 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = p * q - q := ⟨_, rfl⟩
  rw [← hK, ← hv]
  have hK3 : 3 ≤ K := by omega
  have hvr : v < r := by omega
  have hcf := class_formula hn2 hr hdiv (K - 1) (r - v) (by omega)
  have hrK : r * (K - 1) + r = K * r := by
    rw [mul_comm K r, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  have hKr : r ≤ r * (K - 1) := by
    have := Nat.mul_le_mul_left r (show 1 ≤ K - 1 by omega); rwa [mul_one] at this
  rw [show r * (K - 1) + (r - v) = K * r - v by omega] at hcf
  rw [hcf, Nat.sub_add_cancel (by omega)]
  have hterm : ∀ j, (psi (p * q)).coeff ((r * (K - 1 - j) + (r - v)) % (p * q))
      = Ψ (p * q) (((r * (K - 1 - j) + (r - v) : ℕ) : ZMod (p * q))) := by
    intro j; unfold Ψ; rw [ZMod.val_natCast]
  simp only [hterm]
  have hv' : (((r - v : ℕ)) : ZMod (p * q)) = (r : ZMod (p * q)) + ((q : ℕ) : ZMod (p * q)) := by
    rw [Nat.cast_sub hvr.le, hv, Nat.cast_sub (by nlinarith)]; push_cast
    linear_combination (-1 : ZMod (p * q)) * pq_zero_aux
  rcases hr1 with hr1 | hr1
  · have hr1' : (r : ZMod (p * q)) = 1 := by rw [← ZMod.natCast_mod, hr1, Nat.cast_one]
    have harg : ∀ j, j < K → ((r * (K - 1 - j) + (r - v) : ℕ) : ZMod (p * q))
        = ((q + K - j : ℕ) : ZMod (p * q)) := by
      intro j hj
      have h1 : j ≤ K - 1 := by omega
      have h2 : 1 ≤ K := by omega
      have h3 : j ≤ q + K := by omega
      push_cast [Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_sub h3]
      rw [hv', hr1']; ring
    rw [show -∑ j ∈ range K, (cyclotomic (p * q) ℤ).coeff j
        * Ψ (p * q) (((r * (K - 1 - j) + (r - v) : ℕ) : ZMod (p * q)))
        = ∑ j ∈ range K, (cyclotomic (p * q) ℤ).coeff j
          * -Ψ (p * q) (((r * (K - 1 - j) + (r - v) : ℕ) : ZMod (p * q))) by
      simp only [mul_neg, sum_neg_distrib]]
    rw [sum_step hp hq hpq (N0 := K - p + 1) (N := K) (by omega) (by omega) (by omega)]
    · rw [Nat.add_sub_cancel, hK, hB1, hB2]; ring
    · intro j hj
      rw [harg j (by omega), Psi_nat hp hq hpq (by omega), if_neg (by omega), if_neg (by omega)]
      ring
    · intro j hj1 hj2
      rw [harg j (by omega), Psi_nat hp hq hpq (by omega), if_pos (by omega), if_neg (by omega)]
      ring
  · have hr1' : (r : ZMod (p * q)) = -1 := by
      rw [← ZMod.natCast_mod, hr1, Nat.cast_sub (by omega), ZMod.natCast_self]; ring
    have harg : ∀ j, j < K → ((r * (K - 1 - j) + (r - v) : ℕ) : ZMod (p * q))
        = ((p - 1 + j : ℕ) : ZMod (p * q)) := by
      intro j hj
      have h1 : j ≤ K - 1 := by omega
      have h2 : 1 ≤ K := by omega
      have h3 : 1 ≤ p := by omega
      have h4 : p ≤ q := hpq.le
      push_cast [Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_sub h3]
      rw [hv', hr1', hK]; push_cast [Nat.cast_sub h4]; ring
    rw [sum_eq_single_of_mem 0 (mem_range.2 (by omega))]
    · rw [harg 0 (by omega), Psi_nat hp hq hpq (by omega), if_neg (by omega), if_pos (by omega),
        cyclotomic_coeff_zero ℤ hn2]
      ring
    · intro j hj hj0
      rw [harg j (mem_range.1 hj), Psi_nat hp hq hpq (by have := mem_range.1 hj; omega),
        if_neg (by have := mem_range.1 hj; omega), if_neg (by omega)]
      ring

/-- `K₀ + 1 ≤ g` and `p q - p + 2 < 2 g`. -/
lemma k0_le_totient (hp : p.Prime) (hq : q.Prime) (hp3 : 3 ≤ p) (hpq : p < q) :
    q - p + 1 + 1 ≤ (p * q).totient ∧ p * q - p + 2 < 2 * (p * q).totient := by
  rw [Nat.totient_mul ((Nat.coprime_primes hp hq).2 hpq.ne), Nat.totient_prime hp,
    Nat.totient_prime hq]
  obtain ⟨a, rfl⟩ : ∃ a, p = a + 3 := ⟨p - 3, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, q = a + 4 + c := ⟨q - (a + 4), by omega⟩
  have e1 : (a + 3) * (a + 4 + c) - (a + 3) + 2 = (a + 3) * (a + 3 + c) + 2 := by
    have : (a + 3) * (a + 4 + c) = (a + 3) * (a + 3 + c) + (a + 3) := by ring
    omega
  rw [e1, show a + 3 - 1 = a + 2 by omega, show a + 4 + c - 1 = a + 3 + c by omega,
    show a + 4 + c - (a + 3) + 1 + 1 = c + 3 by omega]
  constructor <;> nlinarith

/-- `G_{M,i}(x) = G_{M,1}(x) - G_{M,1}(x - 1)` for `2 ≤ i ≤ p` (the prefix of `Φ_pq` below `p`
is `1 - X`). -/
lemma G_split (hp : p.Prime) (hq : q.Prime) (hp3 : 3 ≤ p) (hpq : p < q) {M i : ℕ} (hi2 : 2 ≤ i)
    (hip : i ≤ p) (ρ x : ZMod (p * q)) :
    HeightTwo.G (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) ρ M i x
      = HeightTwo.G (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) ρ M 1 x
        - HeightTwo.G (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) ρ M 1 (x - 1) := by
  have hn2 : 2 ≤ p * q := two_le_mul2 hp hq
  have hb1 : (cyclotomic (p * q) ℤ).coeff 1 = -1 := by
    rw [coeff_lt_q hp hq hpq le_rfl (by omega), if_neg (Nat.not_dvd_of_pos_of_lt one_pos (by omega)),
      if_pos (by simp)]; ring
  have hF : ∀ y, HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) i y
      = Ψ (p * q) y - Ψ (p * q) (y - 1) := by
    intro y
    unfold HeightTwo.F
    rw [← sum_range_add_sum_Ico _ hi2]
    have hz : ∑ d ∈ Ico 2 i, (cyclotomic (p * q) ℤ).coeff d * Ψ (p * q) (y - d) = 0 := by
      refine sum_eq_zero fun d hd => ?_
      have hd' := mem_Ico.1 hd
      rw [coeff_lt_q hp hq hpq (by omega) (by omega),
        if_neg (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)),
        if_neg (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))]
      ring
    rw [hz, add_zero, sum_range_succ, sum_range_one, cyclotomic_coeff_zero ℤ hn2, hb1]
    push_cast; ring
  unfold HeightTwo.G
  simp only [hF, F_one hp hq, ← sum_sub_distrib, mul_sub]
  refine sum_congr rfl fun d _ => ?_
  ring_nf

/-- **Row `k₀`, low columns** (formula (1) at `J = K₀`, `I = L = i - 1`). For `1 ≤ i ≤ p - 2`,
`[X^{s k₀ + i}] Φ_{ms} = G_{K₀+1,i}(q + i)`. -/
theorem Base.coeff_k0 (H : Base p q r s w) (hq1 : q % p = p - 1) {i : ℕ} (hi1 : 1 ≤ i)
    (hip : i ≤ p - 2) :
    (cyclotomic (p * q * r * s) ℤ).coeff (s * ((q - p + 1) * r - (p * q - q)) + i)
      = HeightTwo.G (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (r : ZMod (p * q)) (q - p + 1 + 1) i
          ((q + i : ℕ) : ZMod (p * q)) := by
  have hp := H.hp; have hq := H.hq; have hr := H.hr; have hs := H.hs; have hp3 := H.hp3
  have hpq := H.hpq; have hqr := H.hqr; have hnw := H.n_lt_w; have hgw := H.hgw
  have hw := H.hw; have hms := H.hms
  have hg := totient_pq hp hq (by omega)
  have hpq5 : 3 * q ≤ p * q := Nat.mul_le_mul_right q hp3
  have : NeZero (p * q) := ⟨by omega⟩
  obtain ⟨-, h2p⟩ := k0_aux hp hpq hq1
  obtain ⟨hKg, -⟩ := k0_le_totient hp hq hp3 hpq
  have hpg : p ≤ (p * q).totient := by omega
  have hwn1 : (w : ZMod (p * q)) = 1 := by rw [← ZMod.natCast_mod, H.hwn, Nat.cast_one]
  -- sizes
  obtain ⟨K, hK⟩ : ∃ K, K = q - p + 1 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = p * q - q := ⟨_, rfl⟩
  rw [← hK, ← hv]
  obtain ⟨R, hR⟩ : ∃ R, R = K * r := ⟨_, rfl⟩
  rw [← hR]
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  have hK3 : 3 ≤ K := by omega
  have hRM : R + r ≤ p * q * r := by
    have : (K + 1) * r ≤ p * q * r := Nat.mul_le_mul_right r (by omega)
    rw [hR]; rw [add_mul, one_mul] at this; omega
  have hRr : 3 * r ≤ R := by rw [hR]; exact Nat.mul_le_mul_right r hK3
  have hv1 : 1 ≤ v := by omega
  have hvw : v < w := by omega
  have hwi : w * (i' + 1) = w * i' + w := by ring
  have hwig : w * i' + w + w ≤ (p * q).totient * w := by
    have : (i' + 2) * w ≤ (p * q).totient * w := Nat.mul_le_mul_right w (by omega)
    have e : (i' + 2) * w = w * i' + w + w := by ring
    omega
  have hGw : (p * q).totient * w = ((p * q).totient - (i' + 1)) * w + w * (i' + 1) := by
    rw [mul_comm w (i' + 1), ← add_mul, Nat.sub_add_cancel (by omega)]
  set k := R - v with hk
  -- formula (1)
  have hNs : (s * k + (i' + 1)) / s = k := by
    rw [Nat.mul_add_div hs.pos, Nat.div_eq_of_lt (by omega), add_zero]
  have hcV := H.coeff_eq_V (s * k + (i' + 1)) (by rw [hNs]; omega)
  have hws : (w : ZMod (p * q * r)) * s = 1 := by
    have h := congrArg (fun x : ℕ => (x : ZMod (p * q * r))) H.hsw
    simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_one] at h
    linear_combination h
  obtain ⟨B, hB⟩ : ∃ B, B = w * (i' + 1) - v := ⟨_, rfl⟩
  have hwN : w * (s * k + (i' + 1)) % (p * q * r) = R + B := by
    have : ((w * (s * k + (i' + 1)) : ℕ) : ZMod (p * q * r)) = ((R + B : ℕ) : ZMod (p * q * r)) := by
      rw [show R + B = k + w * (i' + 1) by omega]
      push_cast
      linear_combination (k : ZMod (p * q * r)) * hws
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega : R + B < p * q * r)] at this
    exact this
  have hBmod : (R + B) % r = B := by
    rw [hR, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hTdiv : (R + B) / r = K := by
    rw [hR, Nat.add_comm, Nat.add_mul_div_right _ _ hr.pos, Nat.div_eq_of_lt (by omega), zero_add]
  rw [hNs, hwN, hBmod, hTdiv] at hcV
  have hBk : B ≤ k + (p * q).totient * w := by omega
  rw [HeightTwo.V_formula _ _ _ _ (by omega) hgw (by
      have : (K + 1) * r ≤ p * q * r := Nat.mul_le_mul_right r (by omega)
      rw [add_mul, one_mul] at this; omega) (F_cyclic hp hq) hBk] at hcV
  have hJ : (k + (p * q).totient * w - B) / r = K := by
    rw [show k + (p * q).totient * w - B = ((p * q).totient - (i' + 1)) * w + K * r by omega,
      Nat.add_mul_div_right _ _ hr.pos, Nat.div_eq_of_lt (by
        have : ((p * q).totient - (i' + 1)) * w ≤ (p * q).totient * w :=
          Nat.mul_le_mul_right w (Nat.sub_le _ _)
        omega), zero_add]
  have hIc : min ((p * q).totient + 1) (B / w + 1) = i' + 1 := by
    rw [show B = (w - v) + i' * w by rw [mul_comm i' w]; omega,
      Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega)]
    omega
  have hLc : (K * r + B - k + w - 1) / w = i' + 1 := by
    rw [show K * r + B - k + w - 1 = (w - 1) + (i' + 1) * w by rw [mul_comm (i' + 1) w]; omega,
      Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
  rw [hJ, hLc, hIc, if_pos le_rfl] at hcV
  -- the pieces
  have hΨ0 : Ψ (p * q) (((K : ℕ) : ZMod (p * q)) - ((K : ℕ) : ZMod (p * q))) = -1 := by
    rw [sub_self, ← Nat.cast_zero (R := ZMod (p * q)), Psi_nat hp hq hpq (by omega),
      if_neg (by omega), if_pos (by omega)]; ring
  have hBcast : ((B : ℕ) : ZMod (p * q)) = ((q + (i' + 1) : ℕ) : ZMod (p * q)) := by
    rw [hB, Nat.cast_sub (by omega), hv, Nat.cast_sub (by omega)]
    push_cast; rw [hwn1]
    linear_combination (-1 : ZMod (p * q)) * pq_zero_aux
  have hF := F_k0 hp hq hp3 hpq hq1
  rw [← hK] at hF
  rw [hF, hΨ0, hBcast] at hcV
  rw [hcV]; ring

/-- **Row `k₀` at column one** (step-one proof, after (4)). For `q ≡ -1 (mod p)`, both signs of
`r ≡ ±1 (mod pq)` and a class `s ≡ 1/w`, in row `k₀ = (q - p + 1) r - (pq - q)`:
`ψ_m(1) [X^{s k₀ + 1}] Φ_{ms} = a_m(k₀) = 1`. -/
theorem Base.col_one_k0 (H : Base p q r s w) (hq1 : q % p = p - 1)
    (hr1 : r % (p * q) = 1 ∨ r % (p * q) = p * q - 1) :
    (psi (p * q * r)).coeff 1
        * (cyclotomic (p * q * r * s) ℤ).coeff (s * ((q - p + 1) * r - (p * q - q)) + 1)
      = (cyclotomic (p * q * r) ℤ).coeff ((q - p + 1) * r - (p * q - q))
    ∧ (cyclotomic (p * q * r) ℤ).coeff ((q - p + 1) * r - (p * q - q)) = 1 := by
  have hp := H.hp; have hq := H.hq; have hr := H.hr; have hp3 := H.hp3
  have hpq := H.hpq; have hqr := H.hqr
  have hpq5 : 3 * q ≤ p * q := Nat.mul_le_mul_right q hp3
  have : NeZero (p * q) := ⟨by omega⟩
  have hnr : p * q < r := by
    have : 1 * w ≤ (p * q).totient * w := Nat.mul_le_mul_right w (by
      have := totient_pq hp hq (by omega)
      have : 1 * 1 ≤ (p - 1) * (q - 1) := Nat.mul_le_mul (by omega) (by omega)
      omega)
    have := H.n_lt_w; have := H.hgw; omega
  have hr1' : (r : ZMod (p * q)) = 1 ∨ (r : ZMod (p * q)) = -1 := by
    rcases hr1 with h | h
    · left; rw [← ZMod.natCast_mod, h, Nat.cast_one]
    · right; rw [← ZMod.natCast_mod, h, Nat.cast_sub (by omega), ZMod.natCast_self]; ring
  have ha := row_k0 hp hq hr hp3 hpq hqr hq1 hr1 hnr
  refine ⟨?_, ha⟩
  rw [psi_pqr_one hp hq hr hp3 hpq hqr, ha, H.coeff_k0 hq1 le_rfl (by omega),
    G_k0 hp hq hp3 hpq hq1 le_rfl (by omega) hr1' rfl]
  ring

/-- **Row `k₀`, columns `2 ≤ i ≤ p - 2`:** `[X^{s k₀ + i}] Φ_{ms} = 0` (step-one proof, after (4)). -/
theorem Base.coeff_k0_zero (H : Base p q r s w) (hq1 : q % p = p - 1)
    (hr1 : r % (p * q) = 1 ∨ r % (p * q) = p * q - 1) {i : ℕ} (hi2 : 2 ≤ i) (hip : i ≤ p - 2) :
    (cyclotomic (p * q * r * s) ℤ).coeff (s * ((q - p + 1) * r - (p * q - q)) + i) = 0 := by
  have hp := H.hp; have hq := H.hq; have hp3 := H.hp3; have hpq := H.hpq
  have hpq5 : 3 * q ≤ p * q := Nat.mul_le_mul_right q hp3
  have : NeZero (p * q) := ⟨by omega⟩
  have hr1' : (r : ZMod (p * q)) = 1 ∨ (r : ZMod (p * q)) = -1 := by
    rcases hr1 with h | h
    · left; rw [← ZMod.natCast_mod, h, Nat.cast_one]
    · right; rw [← ZMod.natCast_mod, h, Nat.cast_sub (by omega), ZMod.natCast_self]; ring
  have e : ((q + i : ℕ) : ZMod (p * q)) - 1 = ((q + (i - 1) : ℕ) : ZMod (p * q)) := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ i)]; ring
  rw [H.coeff_k0 hq1 (by omega) hip, G_split hp hq hp3 hpq hi2 (by omega), e,
    G_k0 hp hq hp3 hpq hq1 (j := i) (by omega) hip hr1' rfl,
    G_k0 hp hq hp3 hpq hq1 (j := i - 1) (by omega) (by omega) hr1' rfl]
  ring

/-! ## Equal signs with short relations from rows `k₀` and `k₁` (Proposition 4A.6k) -/

/-- The corner `(1, 1)` of a row `k` with `α = β = a_m(k) = c = ±1` and a good offset
contradicts flatness. -/
lemma flat_false_of_row {t k b : ℕ} {c : ℤ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (ht : t.Prime) (hp3 : 3 ≤ p) (hpq : p < q) (hqr : q < r)
    (hms : p * q * r < s) (hst : s < t)
    (h2 : 2 * (p * q * r).totient * (p * q * r - (p * q * r).totient) < s)
    (hflat : ∀ x, |(cyclotomic (p * q * r * s * t) ℤ).coeff x| ≤ 1) (hc : c = 1 ∨ c = -1)
    (hα : (psi (p * q * r)).coeff 1 * (cyclotomic (p * q * r * s) ℤ).coeff (s * k + 1)
      = (cyclotomic (p * q * r) ℤ).coeff k)
    (hβ : (psi (p * q * r)).coeff 1 * (cyclotomic (p * q * r * t) ℤ).coeff (t * k + 1)
      = (cyclotomic (p * q * r) ℤ).coeff k)
    (hK : (cyclotomic (p * q * r) ℤ).coeff k = c) (hb : b = 0 ∨ b = (p * q * r).totient)
    (hG : CornerShift.GoodZP (p * q * r) (p * q * r).totient (p * q * r - (p * q * r).totient)
      s t k 1 1 b) : False := by
  have hm0 : 0 < p * q * r := Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos
  have hm2 : 2 ≤ p * q * r := two_le_mul3 hp hq hr
  have hdiv : ∀ {x : ℕ}, p * q * r < x → ¬ x ∣ p * q * r := fun hxm h =>
    absurd (Nat.le_of_dvd hm0 h) (Nat.not_le.2 hxm)
  have hmt : p * q * r < t := by omega
  have hE := le_psi_natDegree hp hq hr hp3 hpq hqr
  have hD := psi_natDegree hm0
  rw [hK] at hα hβ
  have h := (CornerShift.corner_flat_goodP hm2 hs ht (hdiv hms) (hdiv hmt) hst h2 hflat k 1 1
    (by omega) (by omega) hb hG).2
  exact not_corner_equal hc hα hβ hK
    (by rw [psi_pqr_one hp hq hr hp3 hpq hqr]; norm_num) h

/-- **Proposition 4A.6k (b) from row `k₀`, both signs of `r`.** Let `2DE < s < t` be primes in
positive classes `w⁻¹, w'⁻¹` of the family (`q ≡ -1 (mod p)`, `r ≡ ±1 (mod pq)`), with no relation
of step `1`. If every relation `x s - y t = e` with `1 ≤ y ≤ E`, `|e| ≤ D` has
`w (y - 1) + g (w - 1) < k₀ = (q - p + 1) r - (pq - q)`, then `Φ_mst` is not flat. For `r ≡ -1`
the row `k₀` is `k_min`. -/
theorem not_flat_family_short_k0 {t w' : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (ht : t.Prime) (hp3 : 3 ≤ p) (hpq : p < q) (hqr : q < r)
    (hq1 : q % p = p - 1) (hr1 : r % (p * q) = 1 ∨ r % (p * q) = p * q - 1)
    (hw : 2 ≤ w) (hwn : w % (p * q) = 1) (hgw : (p * q).totient * w < r)
    (hw' : 2 ≤ w') (hwn' : w' % (p * q) = 1) (hgw' : (p * q).totient * w' < r)
    (hms : p * q * r < s) (hst : s < t)
    (h2 : 2 * (p * q * r).totient * (p * q * r - (p * q * r).totient) < s)
    (hsign : (s * w) % (p * q * r) = 1 ∧ (t * w') % (p * q * r) = 1)
    (hsp : Corner.Spacing (p * q * r).totient 1 s t)
    (hshort : ∀ x y e : ℤ, x * s - y * t = e → 1 ≤ y → y ≤ (p * q * r - (p * q * r).totient : ℕ) →
      |e| ≤ (p * q * r).totient →
        w * (y - 1) + (p * q).totient * (w - 1) < ((q - p + 1) * r - (p * q - q) : ℕ)) :
    ¬ ∀ x, |(cyclotomic (p * q * r * s * t) ℤ).coeff x| ≤ 1 := by
  intro hflat
  have hmt : p * q * r < t := by omega
  obtain ⟨h1, h1'⟩ := hsign
  have Hs := Base.mk hp hq hr hs hp3 hpq hqr hms (by omega) hwn hgw h1
  have Ht := Base.mk hp hq hr ht hp3 hpq hqr hmt (by omega) hwn' hgw' h1'
  obtain ⟨hα, hK⟩ := Hs.col_one_k0 hq1 hr1
  obtain ⟨hβ, -⟩ := Ht.col_one_k0 hq1 hr1
  obtain ⟨hKg, -⟩ := k0_le_totient hp hq hp3 hpq
  obtain ⟨-, h2p⟩ := k0_aux hp hpq hq1
  have hpq5 : 3 * q ≤ p * q := Nat.mul_le_mul_right q hp3
  set k := (q - p + 1) * r - (p * q - q) with hk
  have hnw := Hs.n_lt_w
  have hwg : w ≤ (p * q).totient * w := Nat.le_mul_of_pos_left w (Nat.totient_pos.2 (by omega))
  have hgr : (p * q).totient < r := by
    have : (p * q).totient * 1 ≤ (p * q).totient * w := Nat.mul_le_mul_left _ (by omega)
    omega
  have h3r : 3 * r ≤ (q - p + 1) * r := Nat.mul_le_mul_right r (by omega)
  have hKr : (q - p + 1 + 1) * r ≤ (p * q).totient * r := Nat.mul_le_mul_right r hKg
  rw [add_mul, one_mul] at hKr
  have hk1 : 1 ≤ k := by omega
  have hkg : k + (p * q).totient < (p * q).totient * r := by omega
  obtain ⟨b, hb, hG⟩ := good_one_short hp hq hr hs ht hpq hqr hms hst (by omega) hwn hgw h1
    hk1 hkg h2 hsp hshort
  exact flat_false_of_row hp hq hr hs ht hp3 hpq hqr hms hst h2 hflat (Or.inl rfl) hα hβ hK hb hG

/-- **Proposition 4A.6k (a) in relation form, both signs of `r`.** Setting of
`not_flat_family_short_k0`. If every relation `x s - y t = e` with `1 ≤ y ≤ E`, `|e| ≤ D` has
the same step `y = d`, and `w (d - 1) + w g < g r` (that is `w (d - 1) < g (r - w)`), then
`Φ_mst` is not flat: the interval `[k - g (w - 1), k]` that would keep the `U` part alive cannot
hold `w (d - 1)` for both rows `k₀`, `k₁`, which lie more than `r` apart. -/
theorem not_flat_family_one_rel {t w' d : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (ht : t.Prime) (hp3 : 3 ≤ p) (hpq : p < q) (hqr : q < r)
    (hq1 : q % p = p - 1) (hr1 : r % (p * q) = 1 ∨ r % (p * q) = p * q - 1)
    (hw : 2 ≤ w) (hwn : w % (p * q) = 1) (hgw : (p * q).totient * w < r)
    (hw' : 2 ≤ w') (hwn' : w' % (p * q) = 1) (hgw' : (p * q).totient * w' < r)
    (hms : p * q * r < s) (hst : s < t)
    (h2 : 2 * (p * q * r).totient * (p * q * r - (p * q * r).totient) < s)
    (hsign : (s * w) % (p * q * r) = 1 ∧ (t * w') % (p * q * r) = 1)
    (hsp : Corner.Spacing (p * q * r).totient 1 s t)
    (hone : ∀ x y e : ℤ, x * s - y * t = e → 1 ≤ y → y ≤ (p * q * r - (p * q * r).totient : ℕ) →
      |e| ≤ (p * q * r).totient → y = d)
    (hd : w * (d - 1) + w * (p * q).totient < (p * q).totient * r) :
    ¬ ∀ x, |(cyclotomic (p * q * r * s * t) ℤ).coeff x| ≤ 1 := by
  intro hflat
  have hmt : p * q * r < t := by omega
  obtain ⟨h1, h1'⟩ := hsign
  have Hs := Base.mk hp hq hr hs hp3 hpq hqr hms (by omega) hwn hgw h1
  have Ht := Base.mk hp hq hr ht hp3 hpq hqr hmt (by omega) hwn' hgw' h1'
  obtain ⟨-, hgq⟩ := k0_le_totient hp hq hp3 hpq
  obtain ⟨-, h2p⟩ := k0_aux hp hpq hq1
  have hpq5 : 3 * q ≤ p * q := Nat.mul_le_mul_right q hp3
  have hgr : (p * q).totient * 2 ≤ (p * q).totient * w := Nat.mul_le_mul_left _ hw
  have hnw := Hs.n_lt_w
  have hwg : w ≤ (p * q).totient * w := Nat.le_mul_of_pos_left w (Nat.totient_pos.2 (by omega))
  have hgw1 : (p * q).totient * (w - 1) + (p * q).totient = (p * q).totient * w := by
    obtain ⟨w₁, rfl⟩ : ∃ w₁, w = w₁ + 1 := ⟨w - 1, by omega⟩
    rw [Nat.add_sub_cancel]; ring
  have hqrm : q * r + r ≤ p * q * r := by
    have : (q + 1) * r ≤ p * q * r := Nat.mul_le_mul_right r (by nlinarith)
    rw [add_mul, one_mul] at this; exact this
  have h3r : 3 * r ≤ (q - p + 1) * r := Nat.mul_le_mul_right r (by omega)
  have hK0m : (q - p + 1) * r + r ≤ p * q * r := by
    have : (q - p + 1 + 1) * r ≤ p * q * r := Nat.mul_le_mul_right r
      (by have : q ≤ p * q := Nat.le_mul_of_pos_left q hp.pos; omega)
    rw [add_mul, one_mul] at this; exact this
  -- the relations through the step `d`
  have hX : ∀ k : ℕ, (k < w * (d - 1) ∨ w * (d - 1) + (p * q).totient * (w - 1) < k) →
      ∀ x y e : ℤ, x * s - y * t = e → 1 ≤ y → y ≤ (p * q * r - (p * q * r).totient : ℕ) →
      |e| ≤ (p * q * r).totient →
        w * (y - 1) + w * (p * q).totient < (p * q).totient * r
        ∧ (k < w * (y - 1) ∨ w * (y - 1) + (p * q).totient * (w - 1) < k) := by
    intro k hk x y e hrel hy1 hyE he
    have hyd := hone x y e hrel hy1 hyE he
    subst hyd
    have hd1 : 1 ≤ d := by exact_mod_cast hy1
    have hc : (w : ℤ) * ((d : ℤ) - 1) = ((w * (d - 1) : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hd1]; ring
    have hc' : ((p * q).totient : ℤ) * ((w : ℤ) - 1) = (((p * q).totient * (w - 1) : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ w)]; ring
    rw [hc, hc']
    refine ⟨by exact_mod_cast hd, ?_⟩
    rcases hk with hk | hk
    · left; exact_mod_cast hk
    · right; exact_mod_cast hk
  by_cases hout0 : (q - p + 1) * r - (p * q - q) < w * (d - 1)
      ∨ w * (d - 1) + (p * q).totient * (w - 1) < (q - p + 1) * r - (p * q - q)
  · -- row `k₀`
    obtain ⟨hα, hK⟩ := Hs.col_one_k0 hq1 hr1
    obtain ⟨hβ, -⟩ := Ht.col_one_k0 hq1 hr1
    obtain ⟨b, hb, hG⟩ := good_one_out hp hq hr hs ht hpq hqr hms hst (by omega) hwn hgw h1
      (by omega) (by omega) h2 hsp (hX _ hout0)
    exact flat_false_of_row hp hq hr hs ht hp3 hpq hqr hms hst h2 hflat (Or.inl rfl) hα hβ hK
      hb hG
  · -- row `k₁`, which lies more than `r` from `k₀`
    rcases hr1 with hr1 | hr1
    · obtain ⟨hα, hK⟩ := Hs.col_one_pos hr1
      obtain ⟨hβ, -⟩ := Ht.col_one_pos hr1
      have hk1 : 1 ≤ r - (p * q - p + 2) := by omega
      have hkm : r - (p * q - p + 2) < p * q * r := by omega
      have hlt : r - (p * q - p + 2) < w * (d - 1) := by omega
      obtain ⟨b, hb, hG⟩ := good_one_out hp hq hr hs ht hpq hqr hms hst (by omega) hwn hgw h1
        hk1 hkm h2 hsp (hX _ (Or.inl hlt))
      exact flat_false_of_row hp hq hr hs ht hp3 hpq hqr hms hst h2 hflat (Or.inl rfl) hα hβ hK
        hb hG
    · have hqK : (q - p + 1) * r + 2 * r ≤ q * r := by
        have : (q - p + 1 + 2) * r ≤ q * r := Nat.mul_le_mul_right r (by omega)
        rw [add_mul] at this; exact this
      obtain ⟨hα, hK⟩ := Hs.col_one_neg hq1 hr1
      obtain ⟨hβ, -⟩ := Ht.col_one_neg hq1 hr1
      have hk1 : 1 ≤ q * r - (p * q - p + 2) := by omega
      have hkm : q * r - (p * q - p + 2) < p * q * r := by omega
      have hlt : w * (d - 1) + (p * q).totient * (w - 1) < q * r - (p * q - p + 2) := by omega
      obtain ⟨b, hb, hG⟩ := good_one_out hp hq hr hs ht hpq hqr hms hst (by omega) hwn hgw h1
        hk1 hkm h2 hsp (hX _ (Or.inr hlt))
      exact flat_false_of_row hp hq hr hs ht hp3 hpq hqr hms hst h2 hflat (Or.inr rfl) hα hβ hK
        hb hG

end Quinary.Window
