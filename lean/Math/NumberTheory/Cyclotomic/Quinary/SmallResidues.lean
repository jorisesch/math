import Math.NumberTheory.Cyclotomic.Quinary.ResiduesQ

/-!
# Height at least three on small residues (Theorem 4A.4m, cases (Q), (R), (±2))

Notes: `notes/coordinated-proof/README.md`, §4A.4 (Theorem 4A.4m, paper proof by the four-prime
workstream).

* `Base.exists_coeff_Vp_lt`, `Base.exists_coeff_Vp_le`: formula (1) at `T = p + 1` with `J = p + 1`
  (branch `I < L`) or `J = p` (branch `L ≤ I`); both read
  `V = -F_{I+1}(x) + F_{L+1}(y + pρ) - F_{L+1}(y + (p-1)ρ) + F_{L+1}(y)` with `y = x + ρ`, resp.
  `y = x` (`F_{p+1}(p+1) = -1`, `sum_b_p`).
* `Vp_Q`, `Vp_R`, `Vm_two`: the witnesses of (Q), (R) and (±2) (the last through
  `Base.exists_coeff_Vm` at `m = 1`).
* `Base.three_le_m`, `three_le_height_m`: **Theorem 4A.4m (Q), (R), (±2) in Lean** (`3 ≤ p`,
  primes free). Case (N), with its block condition, is not formalized here.
-/

open Polynomial Finset

namespace Quinary.Window

variable {p q r s w : ℕ}

/-- Setup for `q ≡ -1 (mod p)` with `2p < q`: `P₂ = (p-2) q`, `P₁ = (p-1) q`, `3p - 1 ≤ q`. -/
lemma setup_neg_one (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hp3 : 3 ≤ p)
    (hq1 : q % p = p - 1) (h2p : 2 * p < q) :
    3 * p - 1 ≤ q ∧ (p - 1) * q = (p - 2) * q + q ∧ p * q = (p - 1) * q + q
      ∧ ((q : ℕ) : ZMod p) = -1 := by
  have hp0 := hp.pos
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := Nat.div_add_mod q p
    by_contra h
    have hc : q / p ≤ 1 := by
      by_contra hc
      have : p * 2 ≤ p * (q / p) := Nat.mul_le_mul_left p (by omega)
      omega
    have : p * (q / p) ≤ p * 1 := Nat.mul_le_mul_left p hc
    omega
  · rw [show p - 1 = (p - 2) + 1 by omega, add_mul, one_mul]
  · rw [Nat.sub_mul, one_mul]; have := Nat.le_mul_of_pos_left q hp0; omega
  · have h1 : ((q % p : ℕ) : ZMod p) = q := ZMod.natCast_mod q p
    rw [← h1, hq1, Nat.cast_sub (by omega), ZMod.natCast_self]; ring

/-- **Theorem 4A.4m (±2), `r ≡ 2`: the pq-level witness** (`V = 3`). -/
lemma Vm_two (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hp3 : 3 ≤ p) (hq1 : q % p = p - 1)
    (h2p : 2 * p < q) :
    ∃ L I x, I + 1 ≤ (p * q).totient ∧ L ≤ I
      ∧ Vm p q 1 L I ((2 : ℕ) : ZMod (p * q)) x = 3 ∧
    ∃ L I x, I + 1 ≤ (p * q).totient ∧ L ≤ I
      ∧ Vm p q 1 L I (-((2 : ℕ) : ZMod (p * q))) x = -3 := by
  have hpq' : p ≠ q := by omega
  have hg := totient_pq hp hq hpq'
  have hp0 : 0 < p := hp.pos
  have : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
  obtain ⟨h3p, hP12, hP1n, cq⟩ := setup_neg_one hp hq hpq hp3 hq1 h2p
  obtain ⟨P2, hP2⟩ : ∃ P, P = (p - 2) * q := ⟨_, rfl⟩
  obtain ⟨P1, hP1⟩ : ∃ P, P = (p - 1) * q := ⟨_, rfl⟩
  rw [← hP1, ← hP2] at hP12
  rw [← hP1] at hP1n
  have hP23 : q ≤ P2 := by rw [hP2]; exact Nat.le_mul_of_pos_left q (by omega)
  have cP2 : ((P2 : ℕ) : ZMod p) = 2 := by
    rw [hP2]; push_cast [Nat.cast_sub (show 2 ≤ p by omega)]; rw [ZMod.natCast_self, cq]; ring
  have cP1 : ((P1 : ℕ) : ZMod p) = 1 := by
    rw [hP1]; push_cast [Nat.cast_sub (show 1 ≤ p by omega)]; rw [ZMod.natCast_self, cq]; ring
  -- membership
  have hBL : Bv p q (P2 + (p - 1)) = 0 := by
    refine Bv_zero_of_cls (k := p - 2) (by rw [show p - 2 + 1 = p - 1 by omega, ← hP1]; omega) ?_
    intro i hi h
    have : (i : ZMod p) * q = ((p - 1 : ℕ) : ZMod p) * q := by
      rw [← h]; push_cast [Nat.cast_sub (show 1 ≤ p by omega)]; rw [cP2, ZMod.natCast_self, cq]; ring
    have := cls_inj hp hq hpq' (by omega) (by omega) this
    omega
  have hBI : Bv p q (P2 + (2 * p - 1)) = 0 := by
    refine Bv_zero_of_cls (k := p - 2) (by rw [show p - 2 + 1 = p - 1 by omega, ← hP1]; omega) ?_
    intro i hi h
    have : (i : ZMod p) * q = ((p - 1 : ℕ) : ZMod p) * q := by
      rw [← h]; push_cast [Nat.cast_sub (show 1 ≤ p by omega), Nat.cast_sub (show 1 ≤ 2 * p by omega)]
      rw [cP2, ZMod.natCast_self, cq]; ring
    have := cls_inj hp hq hpq' (by omega) (by omega) this
    omega
  have hB0 : Bv p q (P2 + (p - 2)) = 1 := by
    refine Bv_eq_one_iff.2 ⟨0, by omega, by omega, dvd_of_cast ?_⟩
    rw [zero_mul, Nat.sub_zero]; push_cast [Nat.cast_sub (show 2 ≤ p by omega)]
    rw [cP2, ZMod.natCast_self]; ring
  have hBq : Bv p q (P1 - 2 - p) = 1 := by
    refine Bv_eq_one_iff.2 ⟨1, by omega, by omega, dvd_of_cast ?_⟩
    rw [one_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega), cP1, cq,
      ZMod.natCast_self]; ring
  have hBp : Bv p q (P2 + p) = 1 :=
    Bv_eq_one_iff.2 ⟨p - 2, by omega, by rw [← hP2]; omega, ⟨1, by rw [← hP2]; omega⟩⟩
  -- prefix values at `L = P₂ + p - 1`
  have hLq : (P2 + (p - 1)) / q = p - 2 := by
    rw [hP2, add_comm, Nat.add_mul_div_right _ _ hq.pos, Nat.div_eq_of_lt (by omega), zero_add]
  have hIq : (P2 + (2 * p - 1)) / q = p - 2 := by
    rw [hP2, add_comm, Nat.add_mul_div_right _ _ hq.pos, Nat.div_eq_of_lt (by omega), zero_add]
  have hm : p - 2 + 1 = p - 1 := by omega
  have hTa : Tz p q (P2 + (p - 1)) ((P1 + 2 * p : ℕ) : ℤ) = 0 := by
    rw [Tz_nat (by omega), hLq, if_neg (by omega), if_neg (by rw [hm, ← hP1]; omega),
      Ez_out (Or.inr (by omega)), Ez_out (Or.inr (by omega))]; ring
  have hTb : Tz p q (P2 + (p - 1)) ((P1 + 2 * p - 2 : ℕ) : ℤ) = -1 := by
    rw [Tz_nat (by omega), hLq, if_neg (by omega), if_neg (by rw [hm, ← hP1]; omega),
      Ez_in (by omega) (by omega) (by omega), hBL, show P1 + 2 * p - 2 - q - p = P2 + (p - 2) by omega,
      hB0, Ez_out (Or.inr (by omega))]; ring
  have hTc : Tz p q (P2 + (p - 1)) ((P1 : ℕ) : ℤ) = 1 := by
    rw [Tz_nat (by omega), hLq, if_neg (by omega), if_pos (by rw [hm, ← hP1]),
      Ez_out (Or.inl (by omega)), Ez_out (Or.inr (by omega))]; ring
  have hTd : Tz p q (P2 + (p - 1)) ((P1 - 2 : ℕ) : ℤ) = 0 := by
    rw [Tz_nat (by omega), hLq, if_neg (by omega), if_neg (by rw [hm, ← hP1]; omega),
      Ez_out (Or.inl (by omega)), Ez_out (Or.inr (by omega))]; ring
  have hgq : ((p * q).totient - 1) / q = p - 2 := by
    rw [show (p * q).totient - 1 = (q - p) + (p - 2) * q by rw [← hP2]; omega,
      Nat.add_mul_div_right _ _ hq.pos, Nat.div_eq_of_lt (by omega), zero_add]
  have hTe : Tz p q ((p * q).totient - 1) ((P1 - 2 : ℕ) : ℤ) = 1 := by
    rw [Tz_nat (by omega), hgq, if_neg (by omega), if_neg (by rw [hm, ← hP1]; omega),
      Ez_out (Or.inl (by omega)), Ez_in (by omega) (by omega) (by omega), Bv_frob hp hq hpq, hBq]
    ring
  have hTf : Tz p q (P2 + (2 * p - 1)) ((P1 + 2 * p : ℕ) : ℤ) = -1 := by
    rw [Tz_nat (by omega), hIq, if_neg (by omega), if_neg (by rw [hm, ← hP1]; omega),
      Ez_in (by omega) (by omega) (by omega), hBI, show P1 + 2 * p - q - p = P2 + p by omega, hBp,
      Ez_out (Or.inr (by omega))]
    ring
  have h2 : ((2 : ℕ) : ZMod (p * q)) = 2 := by norm_num
  refine ⟨P2 + (p - 1), (p * q).totient - 1, ((P1 - 2 : ℕ) : ZMod (p * q)), by omega, by omega, ?_,
    P2 + (p - 1), P2 + (2 * p - 1), ((P1 + 2 * p : ℕ) : ZMod (p * q)), by omega, by omega, ?_⟩
  · rw [Vm_one, show (p * q).totient - 1 + 1 = ((p * q).totient - 1) + 1 from rfl]
    have e1 : ((P1 - 2 : ℕ) : ZMod (p * q)) + (p + 1) * ((2 : ℕ) : ZMod (p * q))
        = ((P1 + 2 * p : ℕ) : ZMod (p * q)) := by push_cast [Nat.cast_sub (show 2 ≤ P1 by omega)]; ring
    have e2 : ((P1 - 2 : ℕ) : ZMod (p * q)) + p * ((2 : ℕ) : ZMod (p * q))
        = ((P1 + 2 * p - 2 : ℕ) : ZMod (p * q)) := by
      push_cast [Nat.cast_sub (show 2 ≤ P1 by omega), Nat.cast_sub (show 2 ≤ P1 + 2 * p by omega)]; ring
    have e3 : ((P1 - 2 : ℕ) : ZMod (p * q)) + ((2 : ℕ) : ZMod (p * q)) = ((P1 : ℕ) : ZMod (p * q)) := by
      push_cast [Nat.cast_sub (show 2 ≤ P1 by omega)]; ring
    rw [e1, e2, e3]
    repeat rw [F_eq_Tz hp hq hpq (by omega) (by omega)]
    rw [hTe, hTa, hTb, hTc, hTd]; norm_num
  · rw [Vm_one]
    have e1 : ((P1 + 2 * p : ℕ) : ZMod (p * q)) + (p + 1) * -((2 : ℕ) : ZMod (p * q))
        = ((P1 - 2 : ℕ) : ZMod (p * q)) := by push_cast [Nat.cast_sub (show 2 ≤ P1 by omega)]; ring
    have e2 : ((P1 + 2 * p : ℕ) : ZMod (p * q)) + p * -((2 : ℕ) : ZMod (p * q))
        = ((P1 : ℕ) : ZMod (p * q)) := by push_cast; ring
    have e3 : ((P1 + 2 * p : ℕ) : ZMod (p * q)) + -((2 : ℕ) : ZMod (p * q))
        = ((P1 + 2 * p - 2 : ℕ) : ZMod (p * q)) := by
      push_cast [Nat.cast_sub (show 2 ≤ P1 + 2 * p by omega)]; ring
    rw [e1, e2, e3]
    repeat rw [F_eq_Tz hp hq hpq (by omega) (by omega)]
    rw [hTf, hTa, hTb, hTc, hTd]; norm_num

lemma sum_b_p (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hp3 : 3 ≤ p) (hpq2 : p + 2 < q)
    (f : ℕ → ℤ) :
    ∑ d ∈ range (p + 1), (cyclotomic (p * q) ℤ).coeff d * f d = f 0 - f 1 + f p := by
  have h := sum_blocks hp hq hpq hp3 f 1 (by omega)
  rw [one_mul, show p + 2 = (p + 1) + 1 by ring, sum_range_succ _ (p + 1), sum_range_succ _ 1,
    sum_range_one] at h
  have hb : (cyclotomic (p * q) ℤ).coeff (p + 1) = -1 := by
    rw [coeff_lt_q hp hq hpq (by omega) (by omega), Nat.add_sub_cancel, if_pos dvd_rfl,
      if_neg (fun h' => by
        have := (Nat.dvd_add_right (dvd_refl p)).1 h'
        exact absurd (Nat.le_of_dvd one_pos this) (by omega))]
    ring
  rw [hb] at h
  simp only [zero_mul, one_mul, zero_add] at h
  linarith

/-- Formula (1) at `J = p + 1` (branch `I < L`) or `J = p` (branch `L ≤ I`), `T = p + 1`:
`V = -F_{I+1}(x) + F_{L+1}(y + pρ) - F_{L+1}(y + (p-1)ρ) + F_{L+1}(y)`, with `y = x + ρ` or `y = x`. -/
noncomputable def Vp (p q L I : ℕ) (ρ y x : ZMod (p * q)) : ℤ :=
  -HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (I + 1) x
    + HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (L + 1) (y + p * ρ)
    - HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (L + 1) (y + (p - 1) * ρ)
    + HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (L + 1) y

lemma Base.F_pp (H : Base p q r s w) (hpq2 : p + 2 < q) :
    HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (p + 1) (((p + 1 : ℕ)) : ZMod (p * q)) = -1 := by
  have hp := H.hp; have hq := H.hq; have hpq := H.hpq; have hp3 := H.hp3
  have hpq3 : 3 * q ≤ p * q := Nat.mul_le_mul_right q hp3
  unfold HeightTwo.F
  rw [sum_b_p hp hq hpq hp3 hpq2]
  simp only [Nat.cast_zero, sub_zero]
  rw [show ((p + 1 : ℕ) : ZMod (p * q)) - ((1 : ℕ) : ZMod (p * q)) = ((p : ℕ) : ZMod (p * q)) by
      push_cast; ring,
    show ((p + 1 : ℕ) : ZMod (p * q)) - ((p : ℕ) : ZMod (p * q)) = ((1 : ℕ) : ZMod (p * q)) by
      push_cast; ring,
    Psi_nat hp hq hpq (by omega), Psi_nat hp hq hpq (by omega), Psi_nat hp hq hpq (by omega)]
  rw [if_neg (show ¬ (q ≤ p + 1 ∧ p + 1 < q + p) by omega), if_neg (show ¬ p + 1 < p by omega),
    if_neg (show ¬ (q ≤ p ∧ p < q + p) by omega), if_neg (show ¬ p < p by omega),
    if_neg (show ¬ (q ≤ 1 ∧ 1 < q + p) by omega), if_pos (show 1 < p by omega)]
  ring

lemma Base.G_p (H : Base p q r s w) (hpq2 : p + 2 < q) (Lc : ℕ) (y : ZMod (p * q)) :
    HeightTwo.G (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (r : ZMod (p * q)) (p + 1) Lc y
      = HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) Lc (y + p * (r : ZMod (p * q)))
        - HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) Lc (y + (p - 1) * (r : ZMod (p * q)))
        + HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) Lc y := by
  unfold HeightTwo.G
  rw [sum_b_p H.hp H.hq H.hpq H.hp3 hpq2]
  simp only [Nat.add_sub_cancel, Nat.sub_zero, Nat.sub_self, Nat.cast_zero, mul_zero, add_zero]
  rw [show p - 1 = p - 1 from rfl]
  push_cast [Nat.cast_sub H.hp.one_lt.le]
  ring_nf

theorem Base.exists_coeff_Vp_lt (H : Base p q r s w) (hpq2 : p + 2 < q) {L I : ℕ}
    (hL : L + 1 ≤ (p * q).totient) (hIL : I < L) (x : ZMod (p * q)) :
    ∃ N, (cyclotomic (p * q * r * s) ℤ).coeff N
      = Vp p q L I (r : ZMod (p * q)) (x + (r : ZMod (p * q))) x := by
  have hg := totient_pq H.hp H.hq (by have := H.hpq; omega)
  have hpq3 : 3 * q ≤ p * q := Nat.mul_le_mul_right q H.hp3
  obtain ⟨N, hN⟩ := H.exists_coeff_eq (J := p + 1) (Lc := L + 1) (I := I + 1) (by omega)
    (by omega) (by omega) hL (Or.inr (by omega)) x (((p + 1 : ℕ)) : ZMod (p * q))
  refine ⟨N, ?_⟩
  rw [hN, if_neg (by omega), H.F_pp hpq2, H.G_p hpq2,
    show ((p + 1 : ℕ) : ZMod (p * q)) - ((p + 1 : ℕ) : ZMod (p * q)) = ((0 : ℕ) : ZMod (p * q)) by simp,
    Psi_nat H.hp H.hq H.hpq (by omega), if_neg (by omega), if_pos H.hp.pos]
  unfold Vp; ring

theorem Base.exists_coeff_Vp_le (H : Base p q r s w) (hpq2 : p + 2 < q) {L I : ℕ}
    (hI : I + 1 ≤ (p * q).totient) (hLI : L ≤ I) (x : ZMod (p * q)) :
    ∃ N, (cyclotomic (p * q * r * s) ℤ).coeff N = Vp p q L I (r : ZMod (p * q)) x x := by
  have hg := totient_pq H.hp H.hq (by have := H.hpq; omega)
  have hpq3 : 3 * q ≤ p * q := Nat.mul_le_mul_right q H.hp3
  obtain ⟨N, hN⟩ := H.exists_coeff_eq (J := p) (Lc := L + 1) (I := I + 1) (by omega)
    (by omega) hI (by omega) (Or.inr (by have := H.hp3; omega)) x (((p + 1 : ℕ)) : ZMod (p * q))
  refine ⟨N, ?_⟩
  rw [hN, if_pos (by omega), H.F_pp hpq2, H.G_p hpq2,
    show ((p + 1 : ℕ) : ZMod (p * q)) - ((p : ℕ) : ZMod (p * q)) = ((1 : ℕ) : ZMod (p * q)) by
      push_cast; ring,
    Psi_nat H.hp H.hq H.hpq (by omega), if_neg (by omega), if_pos (by have := H.hp3; omega)]
  unfold Vp; ring

/-- **Theorem 4A.4m (Q): the pq-level witness** (`V = -3`). For `2 ≤ ρ < p`,
`ρ ≢ -q, -2q (mod p)` and `p(ρ+1) < q`: `L` the multiple of `p` just below `2q - (p-1)ρ`,
`I` the multiple of `p` just below `q - pρ`, `x = 2q - pρ`. -/
lemma Vp_Q (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hp3 : 3 ≤ p) {ρ : ℕ} (hρ2 : 2 ≤ ρ)
    (hρp : ρ < p) (h1 : ¬ p ∣ ρ + q) (h2 : ¬ p ∣ ρ + 2 * q) (hρq : p * (ρ + 1) < q) :
    ∃ L I x, L + 1 ≤ (p * q).totient ∧ I < L
      ∧ Vp p q L I (ρ : ZMod (p * q)) (x + (ρ : ZMod (p * q))) x = -3 := by
  have hpq' : p ≠ q := by omega
  have hg := totient_pq hp hq hpq'
  have hp0 : 0 < p := hp.pos
  have : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have hpq3 : 3 * q ≤ p * q := Nat.mul_le_mul_right q hp3
  obtain ⟨A, hAd⟩ : ∃ A, A = (p - 1) * ρ := ⟨_, rfl⟩
  have hE : p * ρ = A + ρ := by rw [hAd, Nat.sub_mul, one_mul]; have := Nat.le_mul_of_pos_left ρ hp0; omega
  rw [mul_add, mul_one] at hρq
  have hAp : p + 1 ≤ A := by
    rw [hAd]; have := Nat.mul_le_mul_left (p - 1) hρ2; omega
  have cA : ((A : ℕ) : ZMod p) = -ρ := by
    rw [hAd]; push_cast [Nat.cast_sub hp0]; rw [ZMod.natCast_self]; ring
  have cE : ((p * ρ : ℕ) : ZMod p) = 0 := by push_cast; rw [ZMod.natCast_self]; ring
  -- `L`
  have := Nat.div_add_mod (2 * q - A - 1) p
  have := Nat.mod_lt (2 * q - A - 1) hp0
  obtain ⟨L, hL⟩ : ∃ L, L = p * ((2 * q - A - 1) / p) := ⟨_, rfl⟩
  have hBL : Bv p q L = 1 := hL ▸ Bv_mul_p _ hp0
  have hBx : Bv p q (2 * q - A - p) = 0 := by
    refine Bv_zero_of_cls (k := 1) (by omega) ?_
    intro i hi h
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), cA, ZMod.natCast_self] at h
    push_cast at h
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact h2 (dvd_of_cast (by push_cast; linear_combination h))
    · exact h1 (dvd_of_cast (by push_cast; linear_combination h))
  -- `I`
  have := Nat.div_add_mod (q - p * ρ - 1) p
  have := Nat.mod_lt (q - p * ρ - 1) hp0
  obtain ⟨I, hI⟩ : ∃ I, I = p * ((q - p * ρ - 1) / p) := ⟨_, rfl⟩
  have hBI : Bv p q I = 1 := hI ▸ Bv_mul_p _ hp0
  have hBa : Bv p q (q - p * ρ - p) = 0 := by
    rw [B_lt_q hp (by omega), if_neg]
    intro h
    have := dvd_of_cast (p := p) (y := q) (by
      have h' := (ZMod.natCast_eq_zero_iff _ p).2 h
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), cE, ZMod.natCast_self] at h'
      linear_combination h')
    exact hpq' ((Nat.prime_dvd_prime_iff_eq hp hq).1 this)
  -- prefix values
  have hT1 : Tz p q L ((2 * q - A : ℕ) : ℤ) = -1 := by
    rw [Tz_mid (by omega) (by omega) (by omega) (by omega), Ez_out (a := 2 * q - A - q) (Or.inl (by omega)),
      Ez_in (by omega) (by omega) (by omega), hBL, hBx]; ring
  have hT2 : Tz p q L ((2 * q : ℕ) : ℤ) = 1 := by
    rw [Tz_nat (by omega), show L / q = 1 from Nat.div_eq_of_lt_le (by omega) (by omega),
      if_neg (by omega), if_pos (by omega), Ez_out (a := 2 * q - q) (Or.inl (by omega)),
      Ez_out (a := 2 * q) (Or.inr (by omega))]; ring
  have hT3 : Tz p q L ((2 * q + ρ : ℕ) : ℤ) = 0 := by
    rw [Tz_mid (by omega) (by omega) (by omega) (by omega), Ez_out (a := 2 * q + ρ - q) (Or.inl (by omega)),
      Ez_out (a := 2 * q + ρ) (Or.inr (by omega))]; ring
  have hT4 : Tz p q I ((2 * q - p * ρ : ℕ) : ℤ) = 1 := by
    rw [Tz_nat (by omega), Nat.div_eq_of_lt (show I < q by omega), if_neg (by omega), if_neg (by omega),
      show 2 * q - p * ρ - q = q - p * ρ by omega, Ez_in (by omega) (by omega) (by omega), hBI, hBa,
      Ez_out (a := 2 * q - p * ρ) (Or.inr (by omega))]; ring
  refine ⟨L, I, ((2 * q - p * ρ : ℕ) : ZMod (p * q)), by omega, by omega, ?_⟩
  unfold Vp
  have e0 : ((2 * q - p * ρ : ℕ) : ZMod (p * q)) + (ρ : ℕ) = ((2 * q - A : ℕ) : ZMod (p * q)) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), hE]; push_cast; ring
  have e1 : ((2 * q - A : ℕ) : ZMod (p * q)) + p * (ρ : ℕ) = ((2 * q + ρ : ℕ) : ZMod (p * q)) := by
    rw [Nat.cast_sub (by omega), ← Nat.cast_mul, hE]; push_cast; ring
  have e2 : ((2 * q - A : ℕ) : ZMod (p * q)) + (p - 1) * (ρ : ℕ) = ((2 * q : ℕ) : ZMod (p * q)) := by
    rw [Nat.cast_sub (by omega), hAd]; push_cast [Nat.cast_sub hp0]; ring
  rw [e0, e1, e2]
  repeat rw [F_eq_Tz hp hq hpq (by omega) (by omega)]
  rw [hT1, hT2, hT3, hT4]; norm_num

/-- **Theorem 4A.4m (R): the pq-level witness** (`V = -3`, step `-ρ`). For `q ≡ -1 (mod p)`,
`3 ≤ ρ < p` and `pρ < q`: `k = p - ρ`, `L = kq + (p-1)(ρ-1)`, `B = L + q + p - 1`, and `I` the
element of class `(p-1)q` in `[B - p, B)`. -/
lemma Vp_R (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hp3 : 3 ≤ p) (hq1 : q % p = p - 1)
    {ρ : ℕ} (hρ3 : 3 ≤ ρ) (hρp : ρ < p) (hρq : p * ρ < q) :
    ∃ L I x, I + 1 ≤ (p * q).totient ∧ L ≤ I
      ∧ Vp p q L I (-(ρ : ZMod (p * q))) x x = -3 := by
  have hpq' : p ≠ q := by omega
  have hg := totient_pq hp hq hpq'
  have hp0 : 0 < p := hp.pos
  have : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have hpq3 : 3 * q ≤ p * q := Nat.mul_le_mul_right q hp3
  have cq : ((q : ℕ) : ZMod p) = -1 := by
    have h1 : ((q % p : ℕ) : ZMod p) = q := ZMod.natCast_mod q p
    rw [← h1, hq1, Nat.cast_sub (by omega), ZMod.natCast_self]; ring
  -- `q + 1 = p c` with `ρ + 1 ≤ c`
  obtain ⟨c, hc⟩ : ∃ c, q + 1 = p * c := by
    refine ⟨(q + 1) / p, (Nat.mul_div_cancel' ?_).symm⟩
    exact Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, hq1]; simp [Nat.sub_add_cancel hp0])
  have hcρ : ρ + 1 ≤ c := by
    by_contra h
    have : p * c ≤ p * ρ := Nat.mul_le_mul_left p (by omega)
    omega
  obtain ⟨A, hAd⟩ : ∃ A, A = (p - 1) * ρ := ⟨_, rfl⟩
  have hE : p * ρ = A + ρ := by rw [hAd, Nat.sub_mul, one_mul]; have := Nat.le_mul_of_pos_left ρ hp0; omega
  have hAp : p ≤ A := by rw [hAd]; have := Nat.mul_le_mul_left (p - 1) hρ3; omega
  obtain ⟨K, hK⟩ : ∃ K, K = (p - ρ) * q := ⟨_, rfl⟩
  have hKq : q ≤ K := by rw [hK]; exact Nat.le_mul_of_pos_left q (by omega)
  -- the bound `(p - ρ + 1) q + A ≤ g`
  have hKg : K + q + A ≤ (p * q).totient := by
    have h1 : K + q = (p - ρ + 1) * q := by rw [hK, add_mul, one_mul]
    have hpq'' : p * q = K + ρ * q := by
      rw [hK, ← add_mul, Nat.sub_add_cancel hρp.le]
    zify [hρp.le, (show 1 ≤ p by omega)] at hAd hpq'' hg hc hcρ ⊢
    nlinarith [mul_le_mul_of_nonneg_left (show ((ρ : ℤ) + 1) * p - 1 ≤ q by nlinarith)
      (show (0 : ℤ) ≤ (ρ : ℤ) - 2 by omega),
      mul_nonneg (mul_nonneg (show (0 : ℤ) ≤ (ρ : ℤ) - 3 by omega) (show (0 : ℤ) ≤ (ρ : ℤ) + 1 by omega))
        (show (0 : ℤ) ≤ (p : ℤ) by omega)]
  have cK : ((K : ℕ) : ZMod p) = ρ := by
    rw [hK]; push_cast [Nat.cast_sub hρp.le]; rw [ZMod.natCast_self, cq]; ring
  have cA : ((A : ℕ) : ZMod p) = -ρ := by
    rw [hAd]; push_cast [Nat.cast_sub hp0]; rw [ZMod.natCast_self]; ring
  have cls1 : ∀ i, i < p → (i : ZMod p) * q = 1 → i = p - 1 := by
    intro i hi h
    apply cls_inj hp hq hpq' hi (by omega)
    rw [h]; push_cast [Nat.cast_sub hp0]; rw [ZMod.natCast_self, cq]; ring
  -- `L = K + (A - (p - 1))`, `B = K + q + A`
  obtain ⟨L, hL⟩ : ∃ L, L = K + (A - (p - 1)) := ⟨_, rfl⟩
  have cL : ((L : ℕ) : ZMod p) = 1 := by
    rw [hL]; push_cast [Nat.cast_sub (show p - 1 ≤ A by omega), Nat.cast_sub hp0]
    rw [cK, cA, ZMod.natCast_self]; ring
  have hBL : Bv p q L = 0 := by
    refine Bv_zero_of_cls (k := p - ρ) (by rw [add_mul, one_mul, ← hK]; omega) ?_
    intro i hi h
    have := cls1 i (by omega) (by rw [← h, cL])
    omega
  have hBL1 : Bv p q (L - 1) = 1 := by
    refine Bv_eq_one_iff.2 ⟨0, by omega, by omega, dvd_of_cast ?_⟩
    rw [zero_mul, Nat.sub_zero, Nat.cast_sub (by omega), cL]; simp
  have hLq : L / q = p - ρ := by
    rw [hL, hK, add_comm, Nat.add_mul_div_right _ _ hq.pos, Nat.div_eq_of_lt (by omega), zero_add]
  have hm : p - ρ + 1 = p - ρ + 1 := rfl
  have hK1 : (p - ρ + 1) * q = K + q := by rw [hK, add_mul, one_mul]
  -- `I`
  obtain ⟨B, hB⟩ : ∃ B, B = K + q + A := ⟨_, rfl⟩
  have cB : ((B : ℕ) : ZMod p) = -1 := by rw [hB]; push_cast; rw [cK, cq, cA]; ring
  obtain ⟨d, hd⟩ : ∃ d, d = (B - 2) % p := ⟨_, rfl⟩
  have hdp : d < p := hd ▸ Nat.mod_lt _ hp0
  obtain ⟨I, hI⟩ : ∃ I, I = B - 1 - d := ⟨_, rfl⟩
  have cI : ((I : ℕ) : ZMod p) = 1 := by
    have h1 : ((d : ℕ) : ZMod p) = ((B - 2 : ℕ) : ZMod p) := by rw [hd, ZMod.natCast_mod]
    rw [hI, Nat.cast_sub (by omega), Nat.cast_sub (by omega), h1, Nat.cast_sub (by omega)]; ring
  have hBI : Bv p q I = 0 := by
    refine Bv_zero_of_cls (k := p - ρ + 1) (by rw [add_mul, one_mul, hK1]; omega) ?_
    intro i hi h
    have := cls1 i (by omega) (by rw [← h, cI])
    omega
  have hBp : Bv p q (B - p) = 1 := by
    refine Bv_eq_one_iff.2 ⟨1, by omega, by omega, dvd_of_cast ?_⟩
    rw [one_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega), cB, cq, ZMod.natCast_self]; ring
  have hIq : I / q = p - ρ + 1 := by
    rw [show I = (I - (K + q)) + (p - ρ + 1) * q by rw [hK1]; omega, Nat.add_mul_div_right _ _ hq.pos,
      Nat.div_eq_of_lt (by omega), zero_add]
  -- prefix values
  have hT1 : Tz p q L ((K + q - ρ : ℕ) : ℤ) = 0 := by
    rw [Tz_nat (by omega), hLq, if_neg (by omega), if_neg (by rw [hK1]; omega),
      Ez_out (a := K + q - ρ - q) (Or.inl (by omega))]
    rcases Nat.lt_or_ge (L + p) (K + q - ρ) with h | h
    · rw [Ez_out (Or.inr h)]; ring
    · rw [Ez_in (by omega) h (by omega), show K + q - ρ - p = L by omega]; ring
  have hT2 : Tz p q L ((K + q : ℕ) : ℤ) = 1 := by
    rw [Tz_nat (by omega), hLq, if_neg (by omega), if_pos (by rw [hK1]),
      Ez_out (a := K + q - q) (Or.inl (by omega)), Ez_out (a := K + q) (Or.inr (by omega))]; ring
  have hT3 : Tz p q L ((B : ℕ) : ℤ) = -1 := by
    rw [Tz_nat (by omega), hLq, if_neg (by omega), if_neg (by rw [hK1]; omega),
      Ez_in (by omega) (by omega) (by omega), show B - q - p = L - 1 by omega, hBL, hBL1,
      Ez_out (a := B) (Or.inr (by omega))]; ring
  have hT4 : Tz p q I ((B : ℕ) : ℤ) = 1 := by
    rw [Tz_nat (by omega), hIq, if_neg (by omega), if_neg (by rw [add_mul, one_mul, hK1]; omega),
      Ez_out (a := B - q) (Or.inl (by omega)), Ez_in (by omega) (by omega) (by omega), hBI, hBp]; ring
  refine ⟨L, I, ((B : ℕ) : ZMod (p * q)), by omega, by omega, ?_⟩
  unfold Vp
  have e1 : ((B : ℕ) : ZMod (p * q)) + p * -((ρ : ℕ) : ZMod (p * q)) = ((K + q - ρ : ℕ) : ZMod (p * q)) := by
    rw [hB, Nat.cast_sub (by omega)]; push_cast
    have : ((A : ℕ) : ZMod (p * q)) + ρ = p * ρ := by rw [← Nat.cast_add, ← hE]; push_cast; ring
    linear_combination this
  have e2 : ((B : ℕ) : ZMod (p * q)) + (p - 1) * -((ρ : ℕ) : ZMod (p * q)) = ((K + q : ℕ) : ZMod (p * q)) := by
    rw [hB, hAd]; push_cast [Nat.cast_sub hp0]; ring
  rw [e1, e2]
  repeat rw [F_eq_Tz hp hq hpq (by omega) (by omega)]
  rw [hT1, hT2, hT3, hT4]; norm_num

/-- The cases (Q), (R), (±2) of Theorem 4A.4m. -/
def CaseM (p q r : ℕ) : Prop :=
  (∃ ρ, r % (p * q) = ρ ∧ 2 ≤ ρ ∧ ρ < p ∧ ¬ p ∣ ρ + q ∧ ¬ p ∣ ρ + 2 * q ∧ p * (ρ + 1) < q)
  ∨ (q % p = p - 1 ∧ ∃ ρ, r % (p * q) = p * q - ρ ∧ 3 ≤ ρ ∧ ρ < p ∧ p * ρ < q)
  ∨ (q % p = p - 1 ∧ 2 * p < q ∧ (r % (p * q) = 2 ∨ r % (p * q) = p * q - 2))

/-- **Theorem 4A.4m (Q), (R), (±2) in Lean.** Setting `Base`; in each case of `CaseM`, `Φ_pqrs`
has a coefficient `±3`. -/
theorem Base.three_le_m (H : Base p q r s w) (hM : CaseM p q r) :
    ∃ N, 3 ≤ |(cyclotomic (p * q * r * s) ℤ).coeff N| := by
  have hp := H.hp; have hq := H.hq; have hpq := H.hpq; have hp3 := H.hp3
  have hpq3 : 3 * q ≤ p * q := Nat.mul_le_mul_right q hp3
  have hneg : ∀ ρ, ρ ≤ p * q → r % (p * q) = p * q - ρ → (r : ZMod (p * q)) = -(ρ : ZMod (p * q)) := by
    intro ρ hρ hr
    rw [← ZMod.natCast_mod, hr, Nat.cast_sub hρ, ZMod.natCast_self, zero_sub]
  rcases hM with ⟨ρ, hr, h2, hρp, h1, h2q, hρq⟩ | ⟨hq1, ρ, hr, h3, hρp, hρq⟩ | ⟨hq1, h2p, hr⟩
  · have hc : (r : ZMod (p * q)) = (ρ : ZMod (p * q)) := by rw [← ZMod.natCast_mod, hr]
    have : p * 3 ≤ p * (ρ + 1) := Nat.mul_le_mul_left p (by omega)
    obtain ⟨L, I, x, hL, hIL, hV⟩ := Vp_Q hp hq hpq hp3 h2 hρp h1 h2q hρq
    obtain ⟨N, hN⟩ := H.exists_coeff_Vp_lt (by omega) hL hIL x
    exact ⟨N, by rw [hN, hc, hV]; norm_num⟩
  · have : p * 3 ≤ p * ρ := Nat.mul_le_mul_left p h3
    obtain ⟨L, I, x, hI, hLI, hV⟩ := Vp_R hp hq hpq hp3 hq1 h3 hρp hρq
    obtain ⟨N, hN⟩ := H.exists_coeff_Vp_le (by omega) hI hLI x
    exact ⟨N, by rw [hN, hneg ρ (by omega) hr, hV]; norm_num⟩
  · obtain ⟨L, I, x, hI, hLI, hV, L', I', x', hI', hLI', hV'⟩ := Vm_two hp hq hpq hp3 hq1 h2p
    have hp1q : 1 * p + 1 < q := by omega
    rcases hr with hr | hr
    · have hc : (r : ZMod (p * q)) = ((2 : ℕ) : ZMod (p * q)) := by rw [← ZMod.natCast_mod, hr]
      obtain ⟨N, hN⟩ := H.exists_coeff_Vm hp1q hI hLI x
      exact ⟨N, by rw [hN, hc, hV]; norm_num⟩
    · obtain ⟨N, hN⟩ := H.exists_coeff_Vm hp1q hI' hLI' x'
      exact ⟨N, by rw [hN, hneg 2 (by omega) hr, hV']; norm_num⟩

/-- **Theorem 4A.4m (Q), (R), (±2) in Lean, family `±1/w`.** Let `3 ≤ p < q < r < s` be primes,
`w ≥ 2` with `w ≡ 1 (mod pq)` and `φ(pq) w < r`, and `pqr < s` with `s w ≡ ±1 (mod pqr)`. In each
case of `CaseM`, `Φ_pqrs` has a coefficient `±3`. -/
theorem three_le_height_m (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hp3 : 3 ≤ p) (hpq : p < q) (hqr : q < r) (hms : p * q * r < s) (hw : 2 ≤ w)
    (hwn : w % (p * q) = 1) (hgw : (p * q).totient * w < r)
    (hsw : (s * w) % (p * q * r) = 1 ∨ (s * w) % (p * q * r) = p * q * r - 1) (hM : CaseM p q r) :
    ∃ N, 3 ≤ |(cyclotomic (p * q * r * s) ℤ).coeff N| := by
  rcases hsw with h1 | h1
  · exact (Base.mk hp hq hr hs hp3 hpq hqr hms hw hwn hgw h1).three_le_m hM
  · obtain ⟨s', B', hrefl⟩ := exists_reflect hp hq hr hs hp3 hpq hqr hms hw hwn hgw h1
    obtain ⟨N, hN⟩ := B'.three_le_m hM
    obtain ⟨N', hN'⟩ := hrefl N
    exact ⟨N', by rw [hN', abs_neg]; exact hN⟩

end Quinary.Window
