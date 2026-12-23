import Math.NumberTheory.Cyclotomic.Quinary.HeightThree

/-!
# Height at least three on the end-interval residues (Theorem 4A.4k)

Notes: `notes/coordinated-proof/README.md`, §4A.4 (Theorem 4A.4k, paper proof by the four-prime
workstream). Formula (1) at `J = 2`, `T = q + p` reads, since `b_2 = 0`,
`V₂ = -F_{I+1}(x) - F_{L+1}(x + 2ρ) + F_{L+1}(x + ρ)` (`ρ = r mod pq`, prefix sums of length
`L + 1`, `I + 1`), and every such value is a coefficient of `Φ_pqrs` (`Base.exists_coeff_V2`).

* `V2_neg`: the mirror `(ρ; L, I, x) ↦ (-ρ; g-1-L, g-1-I, -x)` keeps `V₂`, so each family
  works for `r ≡ ρ` and for `r ≡ -ρ (mod pq)` alike.
* Rules for the semigroup `S = pℕ + qℕ`: `Bv_zero_of_cls`, `Bv_one_of_cls` (M1: on
  `[kq, (k+1)q)`, `y ∈ S` iff `y ≡ iq (mod p)` for some `i ≤ k`) and `exists_gap` (M3: if
  `y - p ∈ S` and `y - p < g`, then `(y - p, y)` holds a non-member; `Bv_frob`: `g - 1 ∉ S`).
* `V2_X`, `V2_Y`, `V2_Z`: the three pq-level witnesses (`V₂ = -3, 3, 3`).
* `Base.three_le_end`, `three_le_height_end`: **Theorem 4A.4k in Lean** (`5 ≤ p`, primes free):
  `Φ_pqrs` has a coefficient `±3` when `r ≡ ±ρ (mod pq)` with `ρ` in (X) `q < ρ < g`,
  (Y) `2 ≤ ρ < q`, `ρ ≢ 0, ±q (mod p)`, `q mod p < ρ` if `ρ < p`, or (Z) `2 ≤ ρ < q`,
  `ρ ≡ -q (mod p)`.
-/

open Polynomial Finset

namespace Quinary.Window

variable {p q r s w : ℕ}


/-- **Formula (1) at `J = 2`, `T = q + p`.** As `b_2 = 0`, both branches give
`V = -F_{I+1}(x) - F_{L+1}(x + 2ρ) + F_{L+1}(x + ρ)` (prefix sums `Σ_{e ≤ L}`, `ρ = r mod pq`). -/
theorem Base.exists_coeff_J2 (H : Base p q r s w) {L I : ℕ} (hL : L + 1 ≤ (p * q).totient)
    (hI : I + 1 ≤ (p * q).totient) (x : ZMod (p * q)) :
    ∃ N, (cyclotomic (p * q * r * s) ℤ).coeff N =
      -HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (I + 1) x - HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (L + 1) (x + 2 * (r : ZMod (p * q))) + HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (L + 1) (x + (r : ZMod (p * q))) := by
  have hp := H.hp; have hq := H.hq; have hpq := H.hpq; have hp3 := H.hp3
  have hn2 : 2 ≤ p * q := by nlinarith [hp.two_le, hq.two_le]
  have : NeZero (p * q) := ⟨by omega⟩
  have hpq3 : 3 * q ≤ p * q := Nat.mul_le_mul_right q hp3
  have hg := H.totient_eq
  have hg2 : 2 ≤ (p * q).totient := by
    rw [hg]; have : 2 * 1 ≤ (p - 1) * (q - 1) := Nat.mul_le_mul (by omega) (by omega); omega
  obtain ⟨N, hN⟩ := H.exists_coeff_eq (J := 2) (Lc := L + 1) (I := I + 1) hg2 (by omega) hI hL
    (Or.inr (by omega)) x (((q + p : ℕ) : ZMod (p * q)))
  refine ⟨N, ?_⟩
  -- `b_0 = 1`, `b_1 = -1`, `b_2 = 0`
  have hb : ∀ d, d < p → (cyclotomic (p * q) ℤ).coeff d
      = (if d = 0 then 1 else 0) - (if d = 1 then 1 else 0) := by
    intro d hd
    rw [coeff_pq_B hp hq (by omega) (by omega), B_lt_q hp (by omega)]
    rcases Nat.eq_zero_or_pos d with rfl | hd0
    · simp
    · rw [if_pos (show 1 ≤ d by omega), B_lt_q hp (by omega), if_neg (Nat.not_dvd_of_pos_of_lt hd0 hd)]
      by_cases h1 : d = 1
      · subst h1
        simp
      · rw [if_neg (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)), if_neg (by omega),
          if_neg h1]
  have hb0 : (cyclotomic (p * q) ℤ).coeff 0 = 1 := by rw [hb 0 (by omega)]; simp
  have hb1 : (cyclotomic (p * q) ℤ).coeff 1 = -1 := by rw [hb 1 (by omega)]; simp
  have hb2 : (cyclotomic (p * q) ℤ).coeff 2 = 0 := by rw [hb 2 (by omega)]; simp
  have hΨ : ∀ k : ℕ, k < p * q → Ψ (p * q) ((k : ℕ) : ZMod (p * q))
      = (if q ≤ k ∧ k < q + p then 1 else 0) - (if k < p then 1 else 0) := by
    intro k hk
    unfold Ψ
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk, psi_pq_coeff hp hq (by omega)]
  have hT : ∀ j : ℕ, j ≤ 2 → ((q + p : ℕ) : ZMod (p * q)) - (j : ZMod (p * q))
      = ((q + p - j : ℕ) : ZMod (p * q)) := fun j hj => by
    rw [Nat.cast_sub (by omega)]
  have hF3 : ∀ K, K = 2 ∨ K = 3 → HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) K (((q + p : ℕ) : ZMod (p * q))) = -1 := by
    intro K hK
    rcases hK with rfl | rfl
    · simp only [HeightTwo.F, sum_range_succ, sum_range_zero, hb0, hb1]
      rw [hT 0 (by omega), hT 1 (by omega), hΨ _ (by omega), hΨ _ (by omega)]
      try simp only [Nat.cast_zero]
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega)]
      norm_num
    · simp only [HeightTwo.F, sum_range_succ, sum_range_zero, hb0, hb1, hb2]
      rw [hT 0 (by omega), hT 1 (by omega), hΨ _ (by omega), hΨ _ (by omega)]
      try simp only [Nat.cast_zero, Nat.cast_one]
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega)]
      norm_num
  have hχ : Ψ (p * q) (((q + p : ℕ) : ZMod (p * q)) - ((2 : ℕ) : ZMod (p * q))) = 1 := by
    rw [hT 2 le_rfl, hΨ _ (by omega), if_pos (by omega), if_neg (by omega)]
    norm_num
  have hG : ∀ M y, M = 2 ∨ M = 3 →
      HeightTwo.G (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (r : ZMod (p * q)) M (L + 1) y
        = HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (L + 1) (y + (r : ZMod (p * q)) * ((M - 1 : ℕ) : ZMod (p * q)))
          - HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (L + 1) (y + (r : ZMod (p * q)) * ((M - 2 : ℕ) : ZMod (p * q))) := by
    intro M y hM
    rcases hM with rfl | rfl
    · simp only [HeightTwo.G, sum_range_succ, sum_range_zero, hb0, hb1]
      simp only [show (2 - 1 - 0 : ℕ) = 1 from rfl, show (2 - 1 - 1 : ℕ) = 0 from rfl,
        show (2 - 1 : ℕ) = 1 from rfl, show (2 - 2 : ℕ) = 0 from rfl]
      ring
    · simp only [HeightTwo.G, sum_range_succ, sum_range_zero, hb0, hb1, hb2]
      simp only [show (3 - 1 - 0 : ℕ) = 2 from rfl, show (3 - 1 - 1 : ℕ) = 1 from rfl,
        show (3 - 1 - 2 : ℕ) = 0 from rfl, show (3 - 1 : ℕ) = 2 from rfl,
        show (3 - 2 : ℕ) = 1 from rfl]
      ring
  rw [hN]
  split_ifs with h
  · rw [hF3 3 (Or.inr rfl), hχ, hG 3 x (Or.inr rfl)]
    simp only [show (3 - 1 : ℕ) = 2 from rfl, show (3 - 2 : ℕ) = 1 from rfl, Nat.cast_ofNat,
      Nat.cast_one, mul_one]
    ring_nf
  · rw [hF3 2 (Or.inl rfl), hχ, hG 2 _ (Or.inl rfl)]
    simp only [show (2 - 1 : ℕ) = 1 from rfl, show (2 - 2 : ℕ) = 0 from rfl, Nat.cast_one,
      Nat.cast_zero, mul_one, mul_zero, add_zero]
    ring_nf


/-- The value of formula (1) at `J = 2`, `T = q + p`, read on the pq level:
`V₂ = -F_{I+1}(x) - F_{L+1}(x + 2ρ) + F_{L+1}(x + ρ)`. -/
noncomputable def V2 (p q L I : ℕ) (ρ x : ZMod (p * q)) : ℤ :=
  -HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (I + 1) x
    - HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (L + 1) (x + 2 * ρ)
    + HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (L + 1) (x + ρ)

/-- **Mirror.** `V₂` at `(-ρ; g-1-L, g-1-I, -x)` equals `V₂` at `(ρ; L, I, x)`
(from `F_{I+1}(c) = F_{g-I}(-c)`, `prefix_symm`). -/
lemma V2_neg (hp : p.Prime) (hq : q.Prime) (hpq : p < q) {L I : ℕ}
    (hL : L + 1 ≤ (p * q).totient) (hI : I + 1 ≤ (p * q).totient) (ρ x : ZMod (p * q)) :
    V2 p q ((p * q).totient - 1 - L) ((p * q).totient - 1 - I) (-ρ) (-x) = V2 p q L I ρ x := by
  have hs : ∀ K, K + 1 ≤ (p * q).totient → ∀ y : ZMod (p * q),
      HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) ((p * q).totient - 1 - K + 1) y
        = HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (K + 1) (-y) := by
    intro K hK y
    have h := prefix_symm hp hq hpq (I := (p * q).totient - 1 - K) (by omega) y
    rw [show (p * q).totient - ((p * q).totient - 1 - K) = K + 1 by omega] at h
    exact h
  unfold V2
  rw [hs L hL, hs L hL, hs I hI]
  rw [neg_neg, show -(-x + 2 * -ρ) = x + 2 * ρ by ring, show -(-x + -ρ) = x + ρ by ring]

/-- Every `V₂` with `L, I ≤ g - 1` is a coefficient of `Φ_pqrs` when `r ≡ ±ρ (mod pq)`. -/
theorem Base.exists_coeff_V2 (H : Base p q r s w) {L I : ℕ} (hL : L + 1 ≤ (p * q).totient)
    (hI : I + 1 ≤ (p * q).totient) {ρ : ZMod (p * q)}
    (hρ : (r : ZMod (p * q)) = ρ ∨ (r : ZMod (p * q)) = -ρ) (x : ZMod (p * q)) :
    ∃ N, (cyclotomic (p * q * r * s) ℤ).coeff N = V2 p q L I ρ x := by
  rcases hρ with h | h
  · obtain ⟨N, hN⟩ := H.exists_coeff_J2 hL hI x
    exact ⟨N, by rw [hN, h]; rfl⟩
  · obtain ⟨N, hN⟩ := H.exists_coeff_J2 (L := (p * q).totient - 1 - L)
      (I := (p * q).totient - 1 - I) (by omega) (by omega) (-x)
    refine ⟨N, ?_⟩
    rw [hN, h, ← V2_neg H.hp H.hq H.hpq hL hI ρ x]
    rfl

lemma Base.cast_pm (H : Base p q r s w) {ρ : ℕ} (hρ : ρ ≤ p * q) (hr : r % (p * q) = ρ ∨ r % (p * q) = p * q - ρ) :
    (r : ZMod (p * q)) = (ρ : ZMod (p * q)) ∨ (r : ZMod (p * q)) = -(ρ : ZMod (p * q)) := by
  rcases hr with h | h
  · left; rw [← ZMod.natCast_mod, h]
  · right
    rw [← ZMod.natCast_mod, h, Nat.cast_sub hρ, ZMod.natCast_self, zero_sub]

/-- `p ∤ X` when `p ∣ X + d` with `0 < d < p`. -/
lemma ndvd_of_dvd_add {X d : ℕ} (h : p ∣ X + d) (h0 : 0 < d) (hd : d < p) : ¬ p ∣ X := by
  intro hX
  have := Nat.le_of_dvd h0 ((Nat.dvd_add_right hX).1 h)
  omega

/-- `p ∤ k q` for primes `p ≠ q` and `0 < k < p`. -/
lemma ndvd_mul_q (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {k : ℕ} (h0 : 0 < k) (hk : k < p) :
    ¬ p ∣ k * q := by
  intro h
  rcases (Nat.Prime.dvd_mul hp).1 h with h | h
  · exact absurd (Nat.le_of_dvd h0 h) (by omega)
  · exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).1 h)

lemma Ez_in {L a : ℕ} (h1 : L < a) (h2 : a ≤ L + p) (hpa : p ≤ a) :
    Ez p q L (a : ℤ) = Bv p q L - Bv p q (a - p) := by
  unfold Ez Bz
  rw [if_pos ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩, if_neg (by omega),
    show ((a : ℤ) - p).toNat = a - p by omega]

lemma Ez_out {L a : ℕ} (h : a ≤ L ∨ L + p < a) : Ez p q L (a : ℤ) = 0 := by
  unfold Ez
  rw [if_neg (by omega)]

lemma Tz_nat {L y : ℕ} (hy : q ≤ y) :
    Tz p q L (y : ℤ) = -(if y = 0 then 1 else 0) + (if y = (L / q + 1) * q then 1 else 0)
      + Ez p q L ((y - q : ℕ) : ℤ) - Ez p q L (y : ℤ) := by
  unfold Tz
  rw [Nat.cast_sub hy]
  simp only [Nat.cast_inj, Nat.cast_eq_zero]

/-- The prefix values used by the witnesses at `J = 2`, for `q ≤ L < 2q`. -/
lemma Tz_mid {L y : ℕ} (hL1 : q ≤ L) (hL2 : L < 2 * q) (hy : q ≤ y) (hy0 : y ≠ 2 * q) :
    Tz p q L (y : ℤ) = Ez p q L ((y - q : ℕ) : ℤ) - Ez p q L (y : ℤ) := by
  rw [Tz_nat hy, show L / q = 1 from Nat.div_eq_of_lt_le (by omega) (by omega), if_neg (by omega),
    if_neg (by omega)]
  ring

/-- **Theorem 4A.4k, family (Z), in Lean.** Setting `Base`, `5 ≤ p`, `ρ = r mod pq` with
`2 ≤ ρ < q` and `ρ ≡ -q (mod p)`: `Φ_pqrs` has the coefficient `3`: the pq-level witness. -/
lemma V2_Z (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hp5 : 5 ≤ p) {ρ : ℕ} (hρ2 : 2 ≤ ρ)
    (hρq : ρ < q) (hρm : p ∣ ρ + q) :
    ∃ L I x, L + 1 ≤ (p * q).totient ∧ I + 1 ≤ (p * q).totient ∧ V2 p q L I (ρ : ZMod (p * q)) x = 3 := by
  have hpq' : p ≠ q := by omega
  have hn2 : 2 ≤ p * q := by nlinarith [hp.two_le, hq.two_le]
  have : NeZero (p * q) := ⟨by omega⟩
  have hpq5 : 5 * q ≤ p * q := Nat.mul_le_mul_right q hp5
  have hg := totient_pq hp hq hpq'
  have hg4 : 2 * q + 1 ≤ (p * q).totient := by omega
  obtain ⟨m, hm⟩ := hρm
  -- membership facts
  have hBqp : Bv p q (q + ρ - p) = 1 :=
    Bv_eq_one_iff.2 ⟨0, by omega, by omega, ⟨m - 1, by rw [Nat.mul_sub_one]; omega⟩⟩
  have hB2q : Bv p q (2 * q - p) = 0 :=
    Bv_zero_of_eq hp hq hpq' (k0 := 2) (K := 1) (M := 0) (by omega) (by omega) (by omega)
  -- the column `L = q + j`
  obtain ⟨L, hL1, hL2, hLρ, hLρ', hBL⟩ : ∃ L, q < L ∧ L < 2 * q ∧ L < q + ρ ∧ q + ρ ≤ L + p
      ∧ Bv p q L = 0 := by
    have key : ∀ j, 1 ≤ j → j < ρ → ¬ p ∣ j → ¬ p ∣ q + j → Bv p q (q + j) = 0 := by
      intro j hj1 hjρ hj hqj
      rcases Bv_cases (p := p) (q := q) (q + j) with h | h
      · exact h
      exfalso
      obtain ⟨i, hi, hiq, hd⟩ := Bv_eq_one_iff.1 h
      rcases Nat.lt_or_ge i 2 with hi2 | hi2
      · interval_cases i
        · rw [zero_mul, Nat.sub_zero] at hd; exact hqj hd
        · rw [one_mul, show q + j - q = j by omega] at hd; exact hj hd
      · have : 2 * q ≤ i * q := Nat.mul_le_mul_right q hi2
        omega
    by_cases h1 : p ∣ ρ - 1
    · refine ⟨q + (ρ - 2), by
        have : p ≤ ρ - 1 := Nat.le_of_dvd (by omega) h1
        omega, by omega, by omega, by omega, key _ ?_ (by omega) ?_ ?_⟩
      · have : p ≤ ρ - 1 := Nat.le_of_dvd (by omega) h1
        omega
      · exact ndvd_of_dvd_add (d := 1) (by rw [show ρ - 2 + 1 = ρ - 1 by omega]; exact h1)
          one_pos (by omega)
      · exact ndvd_of_dvd_add (d := 2) ⟨m, by omega⟩ (by omega) (by omega)
    · exact ⟨q + (ρ - 1), by omega, by omega, by omega, by omega,
        key _ (by omega) (by omega) h1 (ndvd_of_dvd_add (d := 1) ⟨m, by omega⟩ one_pos (by omega))⟩
  -- the row `I`
  have hBc : Bv p q (2 * q - ρ - p) = 0 := by
    rcases Bv_cases (p := p) (q := q) (2 * q - ρ - p) with h | h
    · exact h
    exfalso
    obtain ⟨i, hi, hiq, hd⟩ := Bv_eq_one_iff.1 h
    rcases Nat.lt_or_ge i 2 with hi2 | hi2
    · interval_cases i
      · rw [zero_mul, Nat.sub_zero] at hd
        exact ndvd_mul_q hp hq hpq' (k := 3) (by omega) (by omega)
          (by have := dvd_add (dvd_add hd ⟨m, hm⟩) (dvd_refl p)
              rwa [show 2 * q - ρ - p + (ρ + q) + p = 3 * q by omega] at this)
      · rw [one_mul] at hd
        exact ndvd_mul_q hp hq hpq' (k := 2) (by omega) (by omega)
          (by have := dvd_add (dvd_add hd ⟨m, hm⟩) (dvd_refl p)
              rwa [show 2 * q - ρ - p - q + (ρ + q) + p = 2 * q by omega] at this)
    · have : 2 * q ≤ i * q := Nat.mul_le_mul_right q hi2
      omega
  obtain ⟨I, hI1, hI2, hIc, hIc', hBI⟩ : ∃ I, q ≤ I ∧ I < 2 * q ∧ I < 2 * q - ρ
      ∧ 2 * q - ρ ≤ I + p ∧ Bv p q I = 1 := by
    by_cases hc : 2 * q - ρ ≤ q + p
    · exact ⟨q, le_rfl, by omega, by omega, by omega,
        Bv_eq_one_iff.2 ⟨1, by omega, by omega, ⟨0, by omega⟩⟩⟩
    · have := Nat.div_add_mod (2 * q - ρ - 1) p
      have := Nat.mod_lt (2 * q - ρ - 1) (show 0 < p by omega)
      exact ⟨p * ((2 * q - ρ - 1) / p), by omega, by omega, by omega, by omega,
        Bv_eq_one_iff.2 ⟨0, by omega, by omega, ⟨(2 * q - ρ - 1) / p, by omega⟩⟩⟩
  -- the three prefix values
  have hT1 : Tz p q L ((2 * q : ℕ) : ℤ) = 1 := by
    rw [Tz_nat (by omega), show L / q = 1 from Nat.div_eq_of_lt_le (by omega) (by omega),
      if_neg (by omega), if_pos (by omega), Ez_out (Or.inl (by omega))]
    rcases Nat.lt_or_ge (L + p) (2 * q) with h | h
    · rw [Ez_out (Or.inr h)]; ring
    · rw [Ez_in (by omega) h (by omega), hBL, hB2q]; ring
  have hT2 : Tz p q L ((2 * q + ρ : ℕ) : ℤ) = -1 := by
    rw [Tz_mid (by omega) hL2 (by omega) (by omega), show 2 * q + ρ - q = q + ρ by omega,
      Ez_in hLρ hLρ' (by omega), hBL, hBqp, Ez_out (Or.inr (by omega))]; ring
  have hT3 : Tz p q I ((2 * q - ρ : ℕ) : ℤ) = -1 := by
    rw [Tz_mid hI1 hI2 (by omega) (by omega), Ez_out (Or.inl (by omega)),
      Ez_in hIc hIc' (by omega), hBI, hBc]; ring
  refine ⟨L, I, ((2 * q - ρ : ℕ) : ZMod (p * q)), by omega, by omega, ?_⟩
  unfold V2
  have e1 : ((2 * q - ρ : ℕ) : ZMod (p * q)) + 2 * ((ρ : ℕ) : ZMod (p * q))
      = ((2 * q + ρ : ℕ) : ZMod (p * q)) := by
    push_cast [Nat.cast_sub (show ρ ≤ 2 * q by omega)]; ring
  have e2 : ((2 * q - ρ : ℕ) : ZMod (p * q)) + ((ρ : ℕ) : ZMod (p * q))
      = ((2 * q : ℕ) : ZMod (p * q)) := by
    push_cast [Nat.cast_sub (show ρ ≤ 2 * q by omega)]; ring
  rw [e1, e2, F_eq_Tz hp hq hpq (by omega) (by omega), F_eq_Tz hp hq hpq (by omega) (by omega),
    F_eq_Tz hp hq hpq (by omega) (by omega), hT1, hT2, hT3]
  norm_num

/-- **Theorem 4A.4k, family (Z), in Lean.** Setting `Base`, `5 ≤ p`, `r ≡ ±ρ (mod pq)` with
`2 ≤ ρ < q` and `ρ ≡ -q (mod p)`: `Φ_pqrs` has the coefficient `3`. -/
theorem Base.three_le_Z (H : Base p q r s w) (hp5 : 5 ≤ p) {ρ : ℕ} (hρ2 : 2 ≤ ρ) (hρq : ρ < q)
    (hρm : p ∣ ρ + q) (hr : r % (p * q) = ρ ∨ r % (p * q) = p * q - ρ) :
    ∃ N, (cyclotomic (p * q * r * s) ℤ).coeff N = 3 := by
  obtain ⟨L, I, x, hL, hI, hV⟩ := V2_Z H.hp H.hq H.hpq hp5 hρ2 hρq hρm
  obtain ⟨N, hN⟩ := H.exists_coeff_V2 hL hI (H.cast_pm (by have := Nat.mul_le_mul_right q (show 1 ≤ p by omega); omega) hr) x
  exact ⟨N, hN.trans hV⟩

/-- `F_{g-1-K+1}(y) = F_{K+1}(-y)` (`prefix_symm`). -/
lemma F_symm (hp : p.Prime) (hq : q.Prime) (hpq : p < q) {K : ℕ} (hK : K + 1 ≤ (p * q).totient)
    (y : ZMod (p * q)) :
    HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) ((p * q).totient - 1 - K + 1) y
      = HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (K + 1) (-y) := by
  have h := prefix_symm hp hq hpq (I := (p * q).totient - 1 - K) (by omega) y
  rw [show (p * q).totient - ((p * q).totient - 1 - K) = K + 1 by omega] at h
  exact h

/-! ### The semigroup `pℕ + qℕ` by classes mod `p` (rule M1) -/

lemma cls_inj (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {i j : ℕ} (hi : i < p) (hj : j < p)
    (h : (i : ZMod p) * q = j * q) : i = j := by
  have := Fact.mk hp
  have hq0 : (q : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd; exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).1 hd)
  have := mul_right_cancel₀ hq0 h
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this
  exact this

lemma cast_of_dvd_sub {y z : ℕ} (hz : z ≤ y) (h : p ∣ y - z) : (y : ZMod p) = z := by
  have := (ZMod.natCast_eq_zero_iff (y - z) p).2 h
  rw [Nat.cast_sub hz, sub_eq_zero] at this
  exact this

/-- **M1, outside.** If `y < (k+1) q` and `y` is in none of the classes `i q`, `i ≤ k`, then
`y ∉ pℕ + qℕ`. -/
lemma Bv_zero_of_cls {y k : ℕ} (hy : y < (k + 1) * q)
    (h : ∀ i ≤ k, (y : ZMod p) ≠ i * q) : Bv p q y = 0 := by
  rcases Bv_cases (p := p) (q := q) y with h0 | h1
  · exact h0
  exfalso
  obtain ⟨i, hi, hiq, hd⟩ := Bv_eq_one_iff.1 h1
  have hik : i ≤ k := by
    by_contra hc
    have : (k + 1) * q ≤ i * q := Nat.mul_le_mul_right q (by omega)
    omega
  exact h i hik (by rw [cast_of_dvd_sub hiq hd]; push_cast; ring)

/-- **M1, inside.** If `k q ≤ y` (`k < p`) and `y` is in none of the classes `j q`, `k < j < p`,
then `y ∈ pℕ + qℕ`. -/
lemma Bv_one_of_cls (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {y k : ℕ} (hk : k < p)
    (hky : k * q ≤ y) (h : ∀ j, k < j → j < p → (y : ZMod p) ≠ j * q) : Bv p q y = 1 := by
  have := Fact.mk hp
  have hq0 : (q : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd; exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).1 hd)
  set i := ((y : ZMod p) * (q : ZMod p)⁻¹).val with hi
  have hip : i < p := ZMod.val_lt _
  have hiy : (i : ZMod p) * q = y := by
    rw [hi, ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hq0, mul_one]
  have hik : i ≤ k := by
    by_contra hc
    exact h i (by omega) hip hiy.symm
  have hiq : i * q ≤ y := le_trans (Nat.mul_le_mul_right q hik) hky
  refine Bv_eq_one_iff.2 ⟨i, hip, hiq, ?_⟩
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hiq]
  push_cast
  rw [hiy, sub_self]

/-- **Theorem 4A.4k, family (Y): the pq-level witness.** For `5 ≤ p`, `2 ≤ ρ < q`,
`ρ ≢ 0, q, -q (mod p)`, and `q mod p < ρ` when `ρ < p`: with `P = (p-2) q`, the column
`L = P + t` (`t ≡ q`, `ρ - p ≤ t < ρ`), the row `I = g - 1 - I'` (`I' = q` or a multiple of `p`
in `[q + ρ - p, q + ρ)`) and `x = P + q - ρ` give `V₂ = 3`. -/
lemma V2_Y (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hp5 : 5 ≤ p) {ρ : ℕ} (hρ2 : 2 ≤ ρ)
    (hρq : ρ < q) (hρ0 : ¬ p ∣ ρ) (hρm : ¬ p ∣ ρ + q) (hρτ : ρ % p ≠ q % p)
    (hτ : ρ < p → q % p < ρ) :
    ∃ L I x, L + 1 ≤ (p * q).totient ∧ I + 1 ≤ (p * q).totient ∧ V2 p q L I (ρ : ZMod (p * q)) x = 3 := by
  have hpq' : p ≠ q := by omega
  have hg := totient_pq hp hq hpq'
  have : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have hp0 : 0 < p := hp.pos
  -- `P = (p - 2) q`, `Q₃ = (p - 3) q`
  obtain ⟨P, hP⟩ : ∃ P, P = (p - 2) * q := ⟨_, rfl⟩
  obtain ⟨Q3, hQ3⟩ : ∃ Q, Q = (p - 3) * q := ⟨_, rfl⟩
  have hP1 : (p - 1) * q = P + q := by
    rw [hP, show p - 1 = (p - 2) + 1 by omega, add_mul, one_mul]
  have hP2 : p * q = P + 2 * q := by
    rw [hP, show p = (p - 2) + 2 by omega, add_mul, Nat.add_sub_cancel]
  have hQP : P = Q3 + q := by
    rw [hP, hQ3, show p - 2 = (p - 3) + 1 by omega, add_mul, one_mul]
  have hP3 : 3 * q ≤ P := by rw [hP]; exact Nat.mul_le_mul_right q (by omega)
  -- residues mod `p`
  have cρ0 : (ρ : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  have cρm : (ρ : ZMod p) + q ≠ 0 := by
    rw [Ne, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]; exact hρm
  have cρq : (ρ : ZMod p) ≠ q := by
    rw [Ne, ZMod.natCast_eq_natCast_iff']; exact hρτ
  have cP : ((P : ℕ) : ZMod p) = -2 * q := by
    rw [hP]; push_cast [Nat.cast_sub (show 2 ≤ p by omega)]; rw [ZMod.natCast_self]; ring
  -- the column `L = P + t`
  obtain ⟨d, hd⟩ : ∃ d, d = (ρ - 1 + (p - q % p)) % p := ⟨_, rfl⟩
  have hdp : d < p := hd ▸ Nat.mod_lt _ hp0
  have hτp : q % p < p := Nat.mod_lt _ hp0
  have hdρ : d ≤ ρ - 1 := by
    rcases Nat.lt_or_ge ρ p with h | h
    · have := hτ h
      rw [hd, show ρ - 1 + (p - q % p) = (ρ - 1 - q % p) + p by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
      omega
    · omega
  obtain ⟨t, ht⟩ : ∃ t, t = ρ - 1 - d := ⟨_, rfl⟩
  have htq : (t : ZMod p) = q := by
    have h1 : ((d : ℕ) : ZMod p) = ((ρ - 1 + (p - q % p) : ℕ) : ZMod p) := by
      rw [hd, ZMod.natCast_mod]
    have h2 : ((q % p : ℕ) : ZMod p) = q := ZMod.natCast_mod q p
    rw [ht, Nat.cast_sub hdρ, h1]
    push_cast [Nat.cast_sub (show 1 ≤ ρ by omega), Nat.cast_sub (le_of_lt hτp)]
    rw [h2, ZMod.natCast_self]; ring
  have htq' : t + p ≤ q := by
    have h := (ZMod.natCast_eq_natCast_iff' t q p).1 htq
    have hdv : p ∣ q - t := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq h.symm)
    have := Nat.le_of_dvd (by omega) hdv
    omega
  obtain ⟨k, hk⟩ : ∃ k, q - t = p * k := by
    have h := (ZMod.natCast_eq_natCast_iff' t q p).1 htq
    exact Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq h.symm)
  have hBL : Bv p q (P + t) = 0 :=
    Bv_zero_of_eq hp hq hpq' (k0 := p - 1) (K := k) (M := 0) (by omega) (by omega) (by omega)
  have hBρ : Bv p q (P + ρ - p) = 1 := by
    refine Bv_one_of_cls hp hq hpq' (k := p - 3) (by omega) (by rw [← hQ3]; omega) ?_
    intro j hj1 hj2
    rw [Nat.cast_sub (by omega)]
    push_cast
    rw [cP, ZMod.natCast_self]
    rcases (show j = p - 2 ∨ j = p - 1 by omega) with rfl | rfl
    · push_cast [Nat.cast_sub (show 2 ≤ p by omega)]
      rw [ZMod.natCast_self]
      intro h; exact cρ0 (by linear_combination h)
    · push_cast [Nat.cast_sub (show 1 ≤ p by omega)]
      rw [ZMod.natCast_self]
      intro h; exact cρq (by linear_combination h)
  have hBq : Bv p q (q + ρ - p) = 0 := by
    refine Bv_zero_of_cls (k := 1) (by omega) ?_
    intro i hi
    rw [Nat.cast_sub (by omega)]
    push_cast
    rw [ZMod.natCast_self]
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · intro h; exact cρm (by linear_combination h)
    · intro h; exact cρ0 (by linear_combination h)
  -- the row `I'`
  obtain ⟨I', hI1, hI2, hIc, hIc', hBI⟩ : ∃ I', q ≤ I' ∧ I' < 2 * q ∧ I' < q + ρ
      ∧ q + ρ ≤ I' + p ∧ Bv p q I' = 1 := by
    by_cases hc : ρ ≤ p
    · exact ⟨q, le_rfl, by omega, by omega, by omega,
        Bv_eq_one_iff.2 ⟨1, by omega, by omega, ⟨0, by omega⟩⟩⟩
    · have := Nat.div_add_mod (q + ρ - 1) p
      have := Nat.mod_lt (q + ρ - 1) hp0
      exact ⟨p * ((q + ρ - 1) / p), by omega, by omega, by omega, by omega,
        Bv_eq_one_iff.2 ⟨0, by omega, by omega, ⟨(q + ρ - 1) / p, by omega⟩⟩⟩
  -- the three prefix values
  have hLq : (P + t) / q = p - 2 := by
    rw [hP, add_comm, Nat.add_mul_div_right _ _ hq.pos, Nat.div_eq_of_lt (by omega), zero_add]
  have hT1 : Tz p q (P + t) ((P + q : ℕ) : ℤ) = 1 := by
    rw [Tz_nat (by omega), hLq, if_neg (by omega),
      if_pos (by rw [show p - 2 + 1 = p - 1 by omega, hP1]), show P + q - q = P by omega,
      Ez_out (Or.inl (by omega))]
    rcases Nat.lt_or_ge (P + t + p) (P + q) with h | h
    · rw [Ez_out (Or.inr h)]; ring
    · rw [Ez_in (by omega) h (by omega), show P + q - p = P + t by omega]; ring
  have hT2 : Tz p q (P + t) ((P + q + ρ : ℕ) : ℤ) = -1 := by
    rw [Tz_nat (by omega), hLq, if_neg (by omega),
      if_neg (by rw [show p - 2 + 1 = p - 1 by omega, hP1]; omega),
      show P + q + ρ - q = P + ρ by omega, Ez_in (by omega) (by omega) (by omega), hBL, hBρ,
      Ez_out (Or.inr (by omega))]
    ring
  have hT3 : Tz p q I' ((q + ρ : ℕ) : ℤ) = -1 := by
    rw [Tz_mid hI1 hI2 (by omega) (by omega), show q + ρ - q = ρ by omega,
      Ez_out (Or.inl (by omega)), Ez_in hIc hIc' (by omega), hBI, hBq]; ring
  have hI'g : I' + 1 ≤ (p * q).totient := by omega
  refine ⟨P + t, (p * q).totient - 1 - I', ((P + q - ρ : ℕ) : ZMod (p * q)), by omega, by omega, ?_⟩
  unfold V2
  have h0 : ((P + 2 * q : ℕ) : ZMod (p * q)) = 0 := by rw [← hP2]; exact ZMod.natCast_self _
  push_cast at h0
  have e0 : -((P + q - ρ : ℕ) : ZMod (p * q)) = ((q + ρ : ℕ) : ZMod (p * q)) := by
    push_cast [Nat.cast_sub (show ρ ≤ P + q by omega)]; linear_combination -h0
  have e1 : ((P + q - ρ : ℕ) : ZMod (p * q)) + 2 * ((ρ : ℕ) : ZMod (p * q))
      = ((P + q + ρ : ℕ) : ZMod (p * q)) := by
    push_cast [Nat.cast_sub (show ρ ≤ P + q by omega)]; ring
  have e2 : ((P + q - ρ : ℕ) : ZMod (p * q)) + ((ρ : ℕ) : ZMod (p * q))
      = ((P + q : ℕ) : ZMod (p * q)) := by
    push_cast [Nat.cast_sub (show ρ ≤ P + q by omega)]; ring
  rw [F_symm hp hq hpq hI'g, e0, e1, e2, F_eq_Tz hp hq hpq (by omega) (by omega),
    F_eq_Tz hp hq hpq (by omega) (by omega), F_eq_Tz hp hq hpq (by omega) (by omega), hT1, hT2, hT3]
  norm_num

/-! ### Rule M3 -/

/-- The Frobenius number `pq - p - q = g - 1` is not in `pℕ + qℕ`. -/
lemma Bv_frob (hp : p.Prime) (hq : q.Prime) (hpq : p < q) : Bv p q ((p * q).totient - 1) = 0 := by
  have hg := totient_pq hp hq (by omega)
  obtain ⟨P1, hP1⟩ : ∃ P, P = (p - 1) * q := ⟨_, rfl⟩
  have hqpq : q ≤ p * q := Nat.le_mul_of_pos_left q hp.pos
  have h1 : p * q = P1 + q := by rw [hP1, Nat.sub_mul, one_mul]; omega
  have hp1 : p - 1 < p := by have := hp.pos; omega
  have hqP : q ≤ P1 := by rw [hP1]; exact Nat.le_mul_of_pos_left q (by have := hp.two_le; omega)
  have hlt : (p * q).totient - 1 < (p - 1) * q := by rw [← hP1]; omega
  have heq : (p * q).totient - 1 + p * 1 = (p - 1) * q + p * 0 := by rw [← hP1]; omega
  exact Bv_zero_of_eq hp hq (by omega) hp1 hlt heq

/-- **M3.** If `y - p ∈ pℕ + qℕ` and `y - p < g`, then `(y - p, y)` contains a non-member:
`p` consecutive members would put every larger number in the semigroup, also `g - 1`. -/
lemma exists_gap (hp : p.Prime) (hq : q.Prime) (hpq : p < q) {y : ℕ} (hpy : p ≤ y)
    (hy : y - p < (p * q).totient) (hB : Bv p q (y - p) = 1) :
    ∃ L, y - p < L ∧ L < y ∧ Bv p q L = 0 := by
  by_contra hc
  push_neg at hc
  have hall : ∀ n, y - p ≤ n → Bv p q n = 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      rcases Nat.lt_or_ge n y with h | h
      · rcases Nat.eq_or_lt_of_le hn with h' | h'
        · rw [← h']; exact hB
        · rcases Bv_cases (p := p) (q := q) n with h0 | h1
          · exact absurd h0 (hc n h' h)
          · exact h1
      · have := ih (n - p) (by have := hp.pos; omega) (by omega)
        rw [show n = n - p + p by omega]; exact Bv_add_p this
  have := hall ((p * q).totient - 1) (by omega)
  rw [Bv_frob hp hq hpq] at this
  exact absurd this (by norm_num)

lemma Ez_in_lt {L a : ℕ} (h1 : L < a) (h2 : a ≤ L + p) (hap : a < p) :
    Ez p q L (a : ℤ) = Bv p q L := by
  unfold Ez Bz
  rw [if_pos ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩, if_pos (by omega)]
  ring

lemma Tz_zero (hq : 0 < q) (L : ℕ) : Tz p q L ((0 : ℕ) : ℤ) = -1 := by
  unfold Tz Ez
  rw [if_pos (by simp), if_neg (by push_cast; positivity), if_neg (by push_cast; omega),
    if_neg (by push_cast; omega)]
  ring

/-- **Theorem 4A.4k, family (X): the pq-level witness.** For `q < ρ < g`: the column `L`
(a multiple of `p` in `[a - p, a)`, `a = ρ - q`, when `a - p ∉ pℕ + qℕ`; otherwise a non-member
in `(ρ - p, ρ)` by M3) has `T_L(ρ) = 1`, and `I = g - 1 - L`, `x = -ρ` give `V₂ = -3`. -/
lemma V2_X (hp : p.Prime) (hq : q.Prime) (hpq : p < q) {ρ : ℕ} (hρ1 : q < ρ)
    (hρg : ρ < (p * q).totient) :
    ∃ L I x, L + 1 ≤ (p * q).totient ∧ I + 1 ≤ (p * q).totient
      ∧ V2 p q L I (ρ : ZMod (p * q)) x = -3 := by
  have hpq' : p ≠ q := by omega
  have hg := totient_pq hp hq hpq'
  have : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have hp0 : 0 < p := hp.pos
  have hq0 : 0 < q := hq.pos
  obtain ⟨L, hLρ, hLg, hT⟩ : ∃ L, L < ρ ∧ L + 1 ≤ (p * q).totient ∧ Tz p q L ((ρ : ℕ) : ℤ) = 1 := by
    have hdm := Nat.div_mul_le_self
    by_cases hA : ρ - q < p ∨ Bv p q (ρ - q - p) = 0
    · -- case A: a multiple of `p` just below `a = ρ - q`
      have := Nat.div_add_mod (ρ - q - 1) p
      have := Nat.mod_lt (ρ - q - 1) hp0
      obtain ⟨L, hL⟩ : ∃ L, L = p * ((ρ - q - 1) / p) := ⟨_, rfl⟩
      have hBL : Bv p q L = 1 := hL ▸ Bv_mul_p _ hp0
      have hL1 : L < ρ - q := by omega
      have hL2 : ρ - q ≤ L + p := by omega
      have h3 := hdm L q
      refine ⟨L, by omega, by omega, ?_⟩
      rw [Tz_nat hρ1.le, if_neg (by omega), if_neg (by rw [add_mul, one_mul]; omega),
        Ez_out (a := ρ) (Or.inr (by omega))]
      rcases Nat.lt_or_ge (ρ - q) p with h' | h'
      · rw [Ez_in_lt hL1 hL2 h', hBL]; ring
      · have h := hA.resolve_left (by omega)
        rw [Ez_in hL1 hL2 h', hBL, h]; ring
    · -- case B: a non-member in `(ρ - p, ρ)` (M3)
      push_neg at hA
      obtain ⟨hap, hBa⟩ := hA
      have hBa1 : Bv p q (ρ - q - p) = 1 := by
        rcases Bv_cases (p := p) (q := q) (ρ - q - p) with h | h
        · exact absurd h hBa
        · exact h
      have hBρ : Bv p q (ρ - p) = 1 := by
        rw [show ρ - p = ρ - q - p + q by omega]; exact Bv_add_q hBa1
      obtain ⟨L, hL1, hL2, hBL⟩ := exists_gap hp hq hpq (y := ρ) (by omega) (by omega) hBρ
      have h3 := hdm L q
      have hLq : L / q < p := by
        rw [Nat.div_lt_iff_lt_mul hq0]; omega
      refine ⟨L, hL2, by omega, ?_⟩
      have hne : ρ ≠ (L / q + 1) * q := by
        intro h
        rw [add_mul, one_mul] at h
        have := Bv_zero_of_eq hp hq hpq' (t := ρ - q - p) (k0 := L / q) (K := 1) (M := 0) hLq
          (by omega) (by omega)
        rw [hBa1] at this
        exact absurd this (by norm_num)
      rw [Tz_nat hρ1.le, if_neg (by omega), if_neg hne, Ez_out (a := ρ - q) (Or.inl (by omega)),
        Ez_in hL2 (by omega) (by omega), hBL, hBρ]
      ring
  refine ⟨L, (p * q).totient - 1 - L, -((ρ : ℕ) : ZMod (p * q)), by omega, by omega, ?_⟩
  unfold V2
  rw [F_symm hp hq hpq hLg, neg_neg, show -((ρ : ℕ) : ZMod (p * q)) + 2 * ((ρ : ℕ) : ZMod (p * q))
      = ((ρ : ℕ) : ZMod (p * q)) by ring, neg_add_cancel, ← Nat.cast_zero (R := ZMod (p * q)),
    F_eq_Tz hp hq hpq (by omega) (by omega), F_eq_Tz hp hq hpq (by omega) (by omega), hT,
    Tz_zero hq0]
  norm_num

/-! ### Theorem 4A.4k in Lean -/

/-- Family (X) of Theorem 4A.4k: `q < ρ < g`. -/
def FamX (p q ρ : ℕ) : Prop := q < ρ ∧ ρ < (p * q).totient

/-- Family (Y) of Theorem 4A.4k: `2 ≤ ρ < q`, `ρ ≢ 0, q, -q (mod p)`, `q mod p < ρ` if `ρ < p`. -/
def FamY (p q ρ : ℕ) : Prop :=
  2 ≤ ρ ∧ ρ < q ∧ ¬ p ∣ ρ ∧ ¬ p ∣ ρ + q ∧ ρ % p ≠ q % p ∧ (ρ < p → q % p < ρ)

/-- Family (Z) of Theorem 4A.4k: `2 ≤ ρ < q`, `ρ ≡ -q (mod p)`. -/
def FamZ (p q ρ : ℕ) : Prop := 2 ≤ ρ ∧ ρ < q ∧ p ∣ ρ + q

/-- **Theorem 4A.4k in Lean.** Setting `Base` and `5 ≤ p`. If `r ≡ ρ` or `r ≡ -ρ (mod pq)` with
`ρ` in one of the families (X), (Y), (Z), then `Φ_pqrs` has a coefficient `±3`. -/
theorem Base.three_le_end (H : Base p q r s w) (hp5 : 5 ≤ p) {ρ : ℕ}
    (hr : r % (p * q) = ρ ∨ r % (p * q) = p * q - ρ) (hρ : FamX p q ρ ∨ FamY p q ρ ∨ FamZ p q ρ) :
    ∃ N, 3 ≤ |(cyclotomic (p * q * r * s) ℤ).coeff N| := by
  have hp := H.hp; have hq := H.hq; have hpq := H.hpq
  have hg := totient_pq hp hq (by omega)
  have hρpq : ρ ≤ p * q := by
    rcases hρ with h | h | h
    · exact le_of_lt (lt_of_lt_of_le h.2 (by omega))
    · have := Nat.le_mul_of_pos_left q hp.pos; exact le_of_lt (lt_of_lt_of_le h.2.1 this)
    · have := Nat.le_mul_of_pos_left q hp.pos; exact le_of_lt (lt_of_lt_of_le h.2.1 this)
  have hpm := H.cast_pm hρpq hr
  rcases hρ with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3⟩
  · obtain ⟨L, I, x, hL, hI, hV⟩ := V2_X hp hq hpq h1 h2
    obtain ⟨N, hN⟩ := H.exists_coeff_V2 hL hI hpm x
    exact ⟨N, by rw [hN, hV]; norm_num⟩
  · obtain ⟨L, I, x, hL, hI, hV⟩ := V2_Y hp hq hpq hp5 h1 h2 h3 h4 h5 h6
    obtain ⟨N, hN⟩ := H.exists_coeff_V2 hL hI hpm x
    exact ⟨N, by rw [hN, hV]; norm_num⟩
  · obtain ⟨L, I, x, hL, hI, hV⟩ := V2_Z hp hq hpq hp5 h1 h2 h3
    obtain ⟨N, hN⟩ := H.exists_coeff_V2 hL hI hpm x
    exact ⟨N, by rw [hN, hV]; norm_num⟩

/-- **Theorem 4A.4k in Lean, family `±1/w`.** Let `5 ≤ p < q < r < s` be primes, `w ≥ 2` with
`w ≡ 1 (mod pq)` and `φ(pq) w < r`, and `pqr < s` with `s w ≡ ±1 (mod pqr)`. If `r ≡ ±ρ (mod pq)`
with `ρ` in (X), (Y) or (Z), then `Φ_pqrs` has a coefficient `±3`. -/
theorem three_le_height_end (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hp5 : 5 ≤ p) (hpq : p < q) (hqr : q < r) (hms : p * q * r < s) (hw : 2 ≤ w)
    (hwn : w % (p * q) = 1) (hgw : (p * q).totient * w < r)
    (hsw : (s * w) % (p * q * r) = 1 ∨ (s * w) % (p * q * r) = p * q * r - 1) {ρ : ℕ}
    (hρr : r % (p * q) = ρ ∨ r % (p * q) = p * q - ρ) (hρ : FamX p q ρ ∨ FamY p q ρ ∨ FamZ p q ρ) :
    ∃ N, 3 ≤ |(cyclotomic (p * q * r * s) ℤ).coeff N| := by
  have hp3 : 3 ≤ p := by omega
  rcases hsw with h1 | h1
  · exact (Base.mk hp hq hr hs hp3 hpq hqr hms hw hwn hgw h1).three_le_end hp5 hρr hρ
  · obtain ⟨s', B', hrefl⟩ := exists_reflect hp hq hr hs hp3 hpq hqr hms hw hwn hgw h1
    obtain ⟨N, hN⟩ := B'.three_le_end hp5 hρr hρ
    obtain ⟨N', hN'⟩ := hrefl N
    exact ⟨N', by rw [hN', abs_neg]; exact hN⟩

end Quinary.Window
