import Math.NumberTheory.Cyclotomic.Quinary.EndResidues

/-!
# Height at least three on the residues `ρ ≡ q (mod p)` (Theorem 4A.4l)

Notes: `notes/coordinated-proof/README.md`, §4A.4 (Theorem 4A.4l, paper proof by the four-prime
workstream).

* `sum_blocks`: below `q`, `b_d = [p ∣ d] - [p ∣ d - 1]`, so for `mp + 1 < q`,
  `Σ_{d ≤ mp+1} b_d f(d) = Σ_{l ≤ m} (f(lp) - f(lp+1))`.
* `Base.exists_coeff_Vm`: formula (1) at `J = mp + 1`, `T = (m+1)p`, branch `L ≤ I`, is
  `V_m = F_{I+1}(x) + Σ_{l ≤ m} (F_{L+1}(x + (mp+1-lp)ρ) - F_{L+1}(x + (mp-lp)ρ))`
  (`F_{J+1}(T) = 1`, `χ(p - 1) = -1`), and it is a coefficient of `Φ_pqrs` for any `m`.
* `Vm_l_plus`, `Vm_l_minus` (`m = 1`, `q < (p-1)ρ`) and `Vm_l_plus_small` (`(p-1)ρ ≤ q`, `m` least
  with `q + p ≤ (mp+1)ρ`, the gap rule `exists_gap_lt`): the witnesses, values `-3`, `3`, `-3`.
* `Base.three_le_l`, `three_le_height_l`: **Theorem 4A.4l in Lean** (`5 ≤ p`, primes free).
-/

open Polynomial Finset

namespace Quinary.Window

variable {p q r s w : ℕ}

/-- Below `q`, `b_d = [p ∣ d] - [p ∣ d - 1]`. -/
lemma coeff_lt_q (hp : p.Prime) (hq : q.Prime) (hpq : p < q) {d : ℕ} (hd1 : 1 ≤ d) (hdq : d < q) :
    (cyclotomic (p * q) ℤ).coeff d = (if p ∣ d then 1 else 0) - (if p ∣ d - 1 then 1 else 0) := by
  have : q ≤ p * q := Nat.le_mul_of_pos_left q hp.pos
  rw [coeff_pq_B hp hq (by omega) (by omega), if_pos hd1, B_lt_q hp hdq, B_lt_q hp (by omega)]

/-- **Block sums.** For `m p + 1 < q`: `Σ_{d ≤ mp+1} b_d f(d) = Σ_{l ≤ m} (f(lp) - f(lp+1))`. -/
lemma sum_blocks (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hp3 : 3 ≤ p) (f : ℕ → ℤ) :
    ∀ m, m * p + 1 < q → ∑ d ∈ range (m * p + 2), (cyclotomic (p * q) ℤ).coeff d * f d
      = ∑ l ∈ range (m + 1), (f (l * p) - f (l * p + 1)) := by
  have hn2 : 2 ≤ p * q := by nlinarith [hp.two_le, hq.two_le]
  intro m
  induction m with
  | zero =>
    intro _
    simp only [zero_mul, zero_add, sum_range_succ, sum_range_zero]
    rw [cyclotomic_coeff_zero ℤ hn2, coeff_lt_q hp hq hpq le_rfl (by omega), if_neg
      (Nat.not_dvd_of_pos_of_lt one_pos (by omega)), if_pos (by simp)]
    ring
  | succ m ih =>
    intro hm
    have hmp : m * p + p = (m + 1) * p := by ring
    rw [sum_range_succ _ (m + 1), ← ih (by nlinarith),
      show (m + 1) * p + 2 = (m * p + 2) + (p - 2) + 1 + 1 by rw [← hmp]; omega,
      sum_range_succ, sum_range_succ, sum_range_add]
    have hz : ∑ x ∈ range (p - 2), (cyclotomic (p * q) ℤ).coeff (m * p + 2 + x) * f (m * p + 2 + x)
        = 0 := by
      apply sum_eq_zero
      intro x hx
      have hx' := mem_range.1 hx
      rw [coeff_lt_q hp hq hpq (by omega) (by rw [← hmp] at hm; omega),
        show m * p + 2 + x = p * m + (x + 2) by ring,
        if_neg (ndvd_mul_add (by omega) (by omega)),
        show p * m + (x + 2) - 1 = p * m + (x + 1) by omega,
        if_neg (ndvd_mul_add (by omega) (by omega))]
      ring
    rw [hz, add_zero, coeff_lt_q hp hq hpq (by omega) (by rw [← hmp] at hm; omega),
      coeff_lt_q hp hq hpq (by omega) (by rw [← hmp] at hm; omega),
      show m * p + 2 + (p - 2) = p * (m + 1) by rw [mul_add, mul_one, mul_comm]; omega,
      show p * (m + 1) - 1 = p * m + (p - 1) by rw [mul_add, mul_one]; omega,
      show p * (m + 1) + 1 - 1 = p * (m + 1) by omega,
      if_pos (dvd_mul_right p _), if_neg (ndvd_mul_add (by omega) (by omega)),
      if_neg (ndvd_mul_add one_pos (by omega)),
      show p * (m + 1) = (m + 1) * p by ring]
    ring

lemma Psi_nat (hp : p.Prime) (hq : q.Prime) (hpq : p < q) {k : ℕ} (hk : k < p * q) :
    Ψ (p * q) ((k : ℕ) : ZMod (p * q))
      = (if q ≤ k ∧ k < q + p then 1 else 0) - (if k < p then 1 else 0) := by
  have : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
  unfold Ψ
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk, psi_pq_coeff hp hq (by omega)]

/-- Formula (1) at `J = mp + 1`, `T = (m+1)p`, branch `L ≤ I`:
`V = F_{I+1}(x) + Σ_{l ≤ m} (F_{L+1}(x + (mp+1-lp)ρ) - F_{L+1}(x + (mp-lp)ρ))`. -/
noncomputable def Vm (p q m L I : ℕ) (ρ x : ZMod (p * q)) : ℤ :=
  HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (I + 1) x
    + ∑ l ∈ range (m + 1),
      (HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (L + 1)
          (x + ρ * ((m * p + 1 - l * p : ℕ) : ZMod (p * q)))
        - HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (L + 1)
          (x + ρ * ((m * p - l * p : ℕ) : ZMod (p * q))))

/-- Every `V_m` with `mp + 1 < q`, `L ≤ I ≤ g - 1` is a coefficient of `Φ_pqrs`. -/
theorem Base.exists_coeff_Vm (H : Base p q r s w) {m L I : ℕ} (hm : m * p + 1 < q)
    (hI : I + 1 ≤ (p * q).totient) (hLI : L ≤ I) (x : ZMod (p * q)) :
    ∃ N, (cyclotomic (p * q * r * s) ℤ).coeff N = Vm p q m L I (r : ZMod (p * q)) x := by
  have hp := H.hp; have hq := H.hq; have hpq := H.hpq; have hp3 := H.hp3
  have hg := totient_pq hp hq (by omega)
  have hpq3 : 3 * q ≤ p * q := Nat.mul_le_mul_right q hp3
  have : NeZero (p * q) := ⟨by omega⟩
  obtain ⟨N, hN⟩ := H.exists_coeff_eq (J := m * p + 1) (Lc := L + 1) (I := I + 1) (by omega)
    (by omega) hI (by omega) (Or.inr (by omega)) x ((((m + 1) * p : ℕ)) : ZMod (p * q))
  refine ⟨N, ?_⟩
  rw [hN, if_pos (by omega)]
  have hmp : (m + 1) * p = m * p + p := by ring
  -- `F_{J+1}(T) = 1`
  have hF : HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (m * p + 1 + 1)
      ((((m + 1) * p : ℕ)) : ZMod (p * q)) = 1 := by
    unfold HeightTwo.F
    rw [sum_blocks hp hq hpq hp3 (fun e => Ψ (p * q) ((((m + 1) * p : ℕ)) - (e : ZMod (p * q))))
      m hm, sum_range_succ]
    have hz : ∀ l ∈ range m, Ψ (p * q) ((((m + 1) * p : ℕ)) - ((l * p : ℕ) : ZMod (p * q)))
        - Ψ (p * q) ((((m + 1) * p : ℕ)) - ((l * p + 1 : ℕ) : ZMod (p * q))) = 0 := by
      intro l hl
      have hl' := mem_range.1 hl
      have h2 : (l + 2) * p ≤ (m + 1) * p := Nat.mul_le_mul_right p (by omega)
      have h2' : (l + 2) * p = l * p + 2 * p := by ring
      obtain ⟨k, hk⟩ : ∃ k, k = (m + 1) * p - l * p := ⟨_, rfl⟩
      have hdk : p ∣ k := hk ▸ Nat.dvd_sub (dvd_mul_left p _) (dvd_mul_left p _)
      have hkq : k ≠ q := by
        intro h; rw [h] at hdk; exact (by omega : p ≠ q) ((Nat.prime_dvd_prime_iff_eq hp hq).1 hdk)
      rw [← Nat.cast_sub (by omega), ← Nat.cast_sub (by omega), ← hk,
        show (m + 1) * p - (l * p + 1) = k - 1 by omega, Psi_nat hp hq hpq (by omega),
        Psi_nat hp hq hpq (by omega), if_neg (show ¬ k < p by omega),
        if_neg (show ¬ k - 1 < p by omega)]
      by_cases hqk : q ≤ k
      · rw [if_pos (show q ≤ k ∧ k < q + p by omega), if_pos (show q ≤ k - 1 ∧ k - 1 < q + p by omega)]
        ring
      · rw [if_neg (show ¬ (q ≤ k ∧ k < q + p) by omega),
          if_neg (show ¬ (q ≤ k - 1 ∧ k - 1 < q + p) by omega)]
        ring
    rw [sum_eq_zero hz, zero_add, ← Nat.cast_sub (by omega), ← Nat.cast_sub (by omega),
      show (m + 1) * p - m * p = p by omega, show (m + 1) * p - (m * p + 1) = p - 1 by omega,
      Psi_nat hp hq hpq (by omega), Psi_nat hp hq hpq (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    ring
  have hχ : Ψ (p * q) ((((m + 1) * p : ℕ)) - (((m * p + 1 : ℕ)) : ZMod (p * q))) = -1 := by
    rw [← Nat.cast_sub (by omega), show (m + 1) * p - (m * p + 1) = p - 1 by omega,
      Psi_nat hp hq hpq (by omega), if_neg (by omega), if_pos (by omega)]
    ring
  have hG : HeightTwo.G (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (r : ZMod (p * q)) (m * p + 1 + 1)
      (L + 1) x = ∑ l ∈ range (m + 1),
      (HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (L + 1)
          (x + (r : ZMod (p * q)) * ((m * p + 1 - l * p : ℕ) : ZMod (p * q)))
        - HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (L + 1)
          (x + (r : ZMod (p * q)) * ((m * p - l * p : ℕ) : ZMod (p * q)))) := by
    unfold HeightTwo.G
    rw [sum_blocks hp hq hpq hp3 (fun d => HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q))
      (L + 1) (x + (r : ZMod (p * q)) * ((m * p + 1 + 1 - 1 - d : ℕ) : ZMod (p * q)))) m hm]
    apply sum_congr rfl
    intro l hl
    have : l * p ≤ m * p := Nat.mul_le_mul_right p (by have := mem_range.1 hl; omega)
    rw [show m * p + 1 + 1 - 1 - l * p = m * p + 1 - l * p by omega,
      show m * p + 1 + 1 - 1 - (l * p + 1) = m * p - l * p by omega]
  rw [hF, hχ, hG]
  unfold Vm
  ring

/-- `T_L(y) = 0` for `0 < y ≤ L`. -/
lemma Tz_le (hq : 0 < q) {L y : ℕ} (hy0 : 0 < y) (hyL : y ≤ L) : Tz p q L (y : ℤ) = 0 := by
  have h3 := Nat.lt_div_mul_add (a := L) hq
  unfold Tz Ez
  rw [if_neg (by omega), if_neg (by rw [Nat.cast_inj, add_mul, one_mul]; omega),
    if_neg (by omega), if_neg (by omega)]
  ring

/-- `T_L(y) = -E_L(y)` for `0 < y < q` and `L < q`. -/
lemma Tz_lt_q {L y : ℕ} (hy0 : 0 < y) (hyq : y < q) (hLq : L < q) :
    Tz p q L (y : ℤ) = -Ez p q L (y : ℤ) := by
  unfold Tz
  rw [if_neg (by omega), Nat.div_eq_of_lt hLq, if_neg (by push_cast; omega)]
  unfold Ez
  rw [if_neg (show ¬ ((L : ℤ) < (y : ℤ) - q ∧ _) by omega)]
  ring

lemma not_q_dvd_mul (hq : q.Prime) (hpq : p < q) (hp0 : 0 < p) {ρ : ℕ} (hρ0 : 0 < ρ) (hρq : ρ < q) :
    ¬ q ∣ p * ρ := by
  intro h
  rcases (Nat.Prime.dvd_mul hq).1 h with h | h
  · exact absurd (Nat.le_of_dvd hp0 h) (by omega)
  · exact absurd (Nat.le_of_dvd hρ0 h) (by omega)

/-- The column of Theorem 4A.4l: for `p ≤ ρ < q`, `ρ ≡ q (mod p)`, `q < (p-1)ρ`, the multiple
`L` of `p` just below `a = (p-1)ρ - q` has `T_L((p-1)ρ) = 1`, `T_L(pρ) = 0`, `T_{g-1-L}(ρ) = 0`. -/
lemma col_l (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hp3 : 3 ≤ p) {ρ : ℕ} (hρp : p ≤ ρ) (hρq : ρ < q)
    (hτ : ρ % p = q % p) (hA : q < (p - 1) * ρ) :
    ∃ L, L < (p - 1) * ρ - q ∧ Tz p q L (((p - 1) * ρ : ℕ) : ℤ) = 1
      ∧ Tz p q L ((p * ρ : ℕ) : ℤ) = 0 ∧ Tz p q ((p * q).totient - 1 - L) ((ρ : ℕ) : ℤ) = 0 := by
  have hpq' : p ≠ q := by omega
  have hg := totient_pq hp hq hpq'
  have hp0 : 0 < p := hp.pos
  obtain ⟨A, hAd⟩ : ∃ A, A = (p - 1) * ρ := ⟨_, rfl⟩
  rw [← hAd] at hA ⊢
  have hpA : p * ρ = A + ρ := by rw [hAd, Nat.sub_mul, one_mul]; have := Nat.le_mul_of_pos_left ρ hp0; omega
  have hpρ : p * (ρ + 1) ≤ p * q := Nat.mul_le_mul_left p (by omega)
  rw [mul_add, mul_one] at hpρ
  obtain ⟨Q1, hQ1⟩ : ∃ Q, Q = (p - 1) * q := ⟨_, rfl⟩
  obtain ⟨Q2, hQ2⟩ : ∃ Q, Q = (p - 2) * q := ⟨_, rfl⟩
  have hQ1' : p * q = Q1 + q := by rw [hQ1, Nat.sub_mul, one_mul]; have := Nat.le_mul_of_pos_left q hp0; omega
  have hQ2' : Q1 = Q2 + q := by
    rw [hQ1, hQ2, show p - 1 = (p - 2) + 1 by have := hp.two_le; omega, add_mul, one_mul]
  have hAQ : A < Q1 := by rw [hAd, hQ1]; exact Nat.mul_lt_mul_of_pos_left hρq (by have := hp.two_le; omega)
  have hqρ : ¬ q ∣ p * ρ := not_q_dvd_mul hq hpq hp0 (by omega) hρq
  have cA : ((A : ℕ) : ZMod p) = -q := by
    have h1 : ((ρ : ℕ) : ZMod p) = q := (ZMod.natCast_eq_natCast_iff' ρ q p).2 hτ
    rw [hAd]; push_cast [Nat.cast_sub hp.one_lt.le]; rw [ZMod.natCast_self, h1]; ring
  -- `L`
  have := Nat.div_add_mod (A - q - 1) p
  have := Nat.mod_lt (A - q - 1) hp0
  obtain ⟨L, hL⟩ : ∃ L, L = p * ((A - q - 1) / p) := ⟨_, rfl⟩
  have hBL : Bv p q L = 1 := hL ▸ Bv_mul_p _ hp0
  have hL1 : L < A - q := by omega
  have hL2 : A - q ≤ L + p := by omega
  have h3 := Nat.div_mul_le_self L q
  refine ⟨L, hL1, ?_, ?_, ?_⟩
  · rw [Tz_nat (by omega), if_neg (by omega), if_neg (by rw [add_mul, one_mul]; omega),
      Ez_out (a := A) (Or.inr (by omega))]
    rcases Nat.lt_or_ge (A - q) p with h' | h'
    · rw [Ez_in_lt hL1 hL2 h', hBL]; ring
    · have hB : Bv p q (A - q - p) = 0 := by
        refine Bv_zero_of_cls (k := p - 3) ?_ ?_
        · rw [show p - 3 + 1 = p - 2 by omega, ← hQ2]; omega
        · intro i hi h
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), cA, ZMod.natCast_self] at h
          have : (i : ZMod p) * q = ((p - 2 : ℕ) : ZMod p) * q := by
            rw [← h]; push_cast [Nat.cast_sub hp.two_le]; rw [ZMod.natCast_self]; ring
          have := cls_inj hp hq hpq' (by omega) (by omega) this
          omega
      rw [Ez_in hL1 hL2 h', hBL, hB]; ring
  · rw [Tz_nat (by omega), if_neg (by omega),
      if_neg (by intro h; exact hqρ ⟨L / q + 1, by rw [h]; ring⟩),
      Ez_out (Or.inr (by omega)), Ez_out (Or.inr (by omega))]
    ring
  · exact Tz_le hq.pos (by omega) (by omega)

lemma Vm_one (L I : ℕ) (ρ x : ZMod (p * q)) :
    Vm p q 1 L I ρ x = HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (I + 1) x
      + HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (L + 1) (x + (p + 1) * ρ)
      - HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (L + 1) (x + p * ρ)
      + HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (L + 1) (x + ρ)
      - HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (L + 1) x := by
  unfold Vm
  simp only [sum_range_succ, sum_range_zero, zero_add, one_mul, zero_mul, Nat.sub_zero,
    Nat.add_sub_cancel_left, Nat.sub_self, Nat.cast_zero, mul_zero, add_zero, Nat.cast_one, mul_one]
  push_cast
  ring_nf

/-- **Theorem 4A.4l, `+ρ` with `q < (p-1)ρ`: the pq-level witness** (`V = -3`). -/
lemma Vm_l_plus (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hp3 : 3 ≤ p) {ρ : ℕ} (hρp : p ≤ ρ)
    (hρq : ρ < q) (hτ : ρ % p = q % p) (hA : q < (p - 1) * ρ) :
    ∃ L I x, I + 1 ≤ (p * q).totient ∧ L ≤ I ∧ Vm p q 1 L I (ρ : ZMod (p * q)) x = -3 := by
  have hpq' : p ≠ q := by omega
  have hg := totient_pq hp hq hpq'
  have hp0 : 0 < p := hp.pos
  have : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
  obtain ⟨L, hLa, h1, h2, h3⟩ := col_l hp hq hpq hp3 hρp hρq hτ hA
  obtain ⟨A, hAd⟩ : ∃ A, A = (p - 1) * ρ := ⟨_, rfl⟩
  rw [← hAd] at hLa hA h1
  have hpA : p * ρ = A + ρ := by rw [hAd, Nat.sub_mul, one_mul]; have := Nat.le_mul_of_pos_left ρ hp0; omega
  have hpρ : p * (ρ + 1) ≤ p * q := Nat.mul_le_mul_left p (by omega)
  rw [mul_add, mul_one] at hpρ
  -- the row: `I'` the multiple of `p` in `[ρ - p, ρ)`
  have := Nat.div_add_mod (ρ - 1) p
  have := Nat.mod_lt (ρ - 1) hp0
  obtain ⟨I', hI'⟩ : ∃ I, I = p * ((ρ - 1) / p) := ⟨_, rfl⟩
  have hBI : Bv p q I' = 1 := hI' ▸ Bv_mul_p _ hp0
  have hBρ : Bv p q (ρ - p) = 0 := by
    rw [B_lt_q hp (by omega), if_neg]
    intro h
    have h2 : p ∣ ρ := by have := dvd_add h (dvd_refl p); rwa [Nat.sub_add_cancel hρp] at this
    have h4 : q % p = 0 := by rw [← hτ]; exact Nat.mod_eq_zero_of_dvd h2
    exact hpq' ((Nat.prime_dvd_prime_iff_eq hp hq).1 (Nat.dvd_of_mod_eq_zero h4))
  have hT : Tz p q I' ((ρ : ℕ) : ℤ) = -1 := by
    rw [Tz_lt_q (by omega) hρq (by omega), Ez_in (by omega) (by omega) hρp, hBI, hBρ]; ring
  have hI'g : I' + 1 ≤ (p * q).totient := by omega
  have hLg : L + 1 ≤ (p * q).totient := by omega
  refine ⟨L, (p * q).totient - 1 - I', -((ρ : ℕ) : ZMod (p * q)), by omega, by omega, ?_⟩
  rw [Vm_one, F_symm hp hq hpq hI'g, neg_neg]
  have hsym := F_symm hp hq hpq (K := (p * q).totient - 1 - L) (by omega) (-((ρ : ℕ) : ZMod (p * q)))
  rw [show (p * q).totient - 1 - ((p * q).totient - 1 - L) = L by omega, neg_neg] at hsym
  have e1 : -((ρ : ℕ) : ZMod (p * q)) + (p + 1) * (ρ : ℕ) = ((p * ρ : ℕ) : ZMod (p * q)) := by
    push_cast; ring
  have e2 : -((ρ : ℕ) : ZMod (p * q)) + p * (ρ : ℕ) = ((A : ℕ) : ZMod (p * q)) := by
    rw [hAd]; push_cast [Nat.cast_sub hp0]; ring
  have e3 : -((ρ : ℕ) : ZMod (p * q)) + (ρ : ℕ) = ((0 : ℕ) : ZMod (p * q)) := by push_cast; ring
  rw [e1, e2, e3, hsym, F_eq_Tz hp hq hpq (by omega) (by omega),
    F_eq_Tz hp hq hpq (by omega) (by omega), F_eq_Tz hp hq hpq (by omega) (by omega),
    F_eq_Tz hp hq hpq (by omega) (by omega), F_eq_Tz hp hq hpq (by omega) (by omega),
    hT, h1, h2, h3, Tz_zero hq.pos]
  norm_num

/-- **Theorem 4A.4l, `-ρ` with `q < (p-1)ρ`: the pq-level witness** (`V = 3`, step `-ρ`). -/
lemma Vm_l_minus (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hp3 : 3 ≤ p) {ρ : ℕ} (hρp : p ≤ ρ)
    (hρq : ρ < q) (hτ : ρ % p = q % p) (hA : q < (p - 1) * ρ) :
    ∃ L I x, I + 1 ≤ (p * q).totient ∧ L ≤ I ∧ Vm p q 1 L I (-(ρ : ZMod (p * q))) x = 3 := by
  have hpq' : p ≠ q := by omega
  have hg := totient_pq hp hq hpq'
  have hp0 : 0 < p := hp.pos
  have : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
  obtain ⟨L, hLa, h1, h2, h3⟩ := col_l hp hq hpq hp3 hρp hρq hτ hA
  obtain ⟨A, hAd⟩ : ∃ A, A = (p - 1) * ρ := ⟨_, rfl⟩
  rw [← hAd] at hLa hA h1
  have hpA : p * ρ = A + ρ := by rw [hAd, Nat.sub_mul, one_mul]; have := Nat.le_mul_of_pos_left ρ hp0; omega
  have hpρ : p * (ρ + 1) ≤ p * q := Nat.mul_le_mul_left p (by omega)
  rw [mul_add, mul_one] at hpρ
  obtain ⟨Q1, hQ1⟩ : ∃ Q, Q = (p - 1) * q := ⟨_, rfl⟩
  have hQ1' : p * q = Q1 + q := by rw [hQ1, Nat.sub_mul, one_mul]; have := Nat.le_mul_of_pos_left q hp0; omega
  have hqρ : ¬ q ∣ p * ρ := not_q_dvd_mul hq hpq hp0 (by omega) hρq
  -- the row: `I` the multiple of `p` in `[pρ - q - p, pρ - q)`
  have := Nat.div_add_mod (p * ρ - q - 1) p
  have := Nat.mod_lt (p * ρ - q - 1) hp0
  obtain ⟨I, hI⟩ : ∃ I, I = p * ((p * ρ - q - 1) / p) := ⟨_, rfl⟩
  have hBI : Bv p q I = 1 := hI ▸ Bv_mul_p _ hp0
  have hB : Bv p q (p * ρ - q - p) = 0 := by
    refine Bv_zero_of_cls (k := p - 2) ?_ ?_
    · rw [show p - 2 + 1 = p - 1 by omega, ← hQ1]; omega
    · intro i hi h
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at h
      push_cast at h
      rw [ZMod.natCast_self] at h
      have : (i : ZMod p) * q = ((p - 1 : ℕ) : ZMod p) * q := by
        rw [← h]; push_cast [Nat.cast_sub hp0]; rw [ZMod.natCast_self]; ring
      have := cls_inj hp hq hpq' (by omega) (by omega) this
      omega
  have h3' := Nat.div_mul_le_self I q
  have hT : Tz p q I ((p * ρ : ℕ) : ℤ) = 1 := by
    rw [Tz_nat (by omega), if_neg (by omega),
      if_neg (by intro h; exact hqρ ⟨I / q + 1, by rw [h]; ring⟩),
      Ez_in (by omega) (by omega) (by omega), hBI, hB, Ez_out (a := p * ρ) (Or.inr (by omega))]
    ring
  have hLg : L + 1 ≤ (p * q).totient := by omega
  refine ⟨L, I, ((p * ρ : ℕ) : ZMod (p * q)), by omega, by omega, ?_⟩
  rw [Vm_one]
  have hsym := F_symm hp hq hpq (K := (p * q).totient - 1 - L) (by omega) (-((ρ : ℕ) : ZMod (p * q)))
  rw [show (p * q).totient - 1 - ((p * q).totient - 1 - L) = L by omega, neg_neg] at hsym
  have e1 : ((p * ρ : ℕ) : ZMod (p * q)) + (p + 1) * -((ρ : ℕ) : ZMod (p * q))
      = -((ρ : ℕ) : ZMod (p * q)) := by push_cast; ring
  have e2 : ((p * ρ : ℕ) : ZMod (p * q)) + p * -((ρ : ℕ) : ZMod (p * q)) = ((0 : ℕ) : ZMod (p * q)) := by
    push_cast; ring
  have e3 : ((p * ρ : ℕ) : ZMod (p * q)) + -((ρ : ℕ) : ZMod (p * q)) = ((A : ℕ) : ZMod (p * q)) := by
    rw [hAd]; push_cast [Nat.cast_sub hp0]; ring
  rw [e1, e2, e3, hsym, F_eq_Tz hp hq hpq (by omega) (by omega),
    F_eq_Tz hp hq hpq (by omega) (by omega), F_eq_Tz hp hq hpq (by omega) (by omega),
    F_eq_Tz hp hq hpq (by omega) (by omega), F_eq_Tz hp hq hpq (by omega) (by omega),
    hT, h1, h2, h3, Tz_zero hq.pos]
  norm_num

/-- M3 with the gap below `g`. -/
lemma exists_gap_lt (hp : p.Prime) (hq : q.Prime) (hpq : p < q) {y : ℕ} (hpy : p ≤ y)
    (hy : y - p < (p * q).totient) (hB : Bv p q (y - p) = 1) :
    ∃ L, y - p < L ∧ L < y ∧ L < (p * q).totient ∧ Bv p q L = 0 := by
  by_contra hc
  push_neg at hc
  have hall : ∀ n, y - p ≤ n → n < (p * q).totient → Bv p q n = 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn hng
      rcases Nat.lt_or_ge n y with h | h
      · rcases Nat.eq_or_lt_of_le hn with h' | h'
        · rw [← h']; exact hB
        · rcases Bv_cases (p := p) (q := q) n with h0 | h1
          · exact absurd h0 (hc n h' h hng)
          · exact h1
      · have := ih (n - p) (by have := hp.pos; omega) (by omega) (by omega)
        rw [show n = n - p + p by omega]; exact Bv_add_p this
  have := hall ((p * q).totient - 1) (by omega) (by omega)
  rw [Bv_frob hp hq hpq] at this
  exact absurd this (by norm_num)

lemma dvd_of_cast {y : ℕ} (h : ((y : ℕ) : ZMod p) = 0) : p ∣ y := (ZMod.natCast_eq_zero_iff y p).1 h

/-- **Theorem 4A.4l, `+ρ` with `(p-1)ρ ≤ q`: the pq-level witness** (`V = -3`). With `m ≥ 1`
least such that `q + p ≤ c = (mp+1)ρ`, a non-member `L' ∈ (c - p, c)` (M3), `L = g - 1 - L'`,
`I = L + q` and `x = -c`. -/
lemma Vm_l_plus_small (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hp5 : 5 ≤ p) {ρ : ℕ}
    (hρp : p ≤ ρ) (hρq : ρ < q) (hτ : ρ % p = q % p) (hA : (p - 1) * ρ ≤ q) :
    ∃ m L I x, m * p + 1 < q ∧ I + 1 ≤ (p * q).totient ∧ L ≤ I
      ∧ Vm p q m L I (ρ : ZMod (p * q)) x = -3 := by
  classical
  have hpq' : p ≠ q := by omega
  have hg := totient_pq hp hq hpq'
  have hp0 : 0 < p := hp.pos
  have : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have hpq5 : 5 * q ≤ p * q := Nat.mul_le_mul_right q hp5
  have cρ : ((ρ : ℕ) : ZMod p) = q := (ZMod.natCast_eq_natCast_iff' ρ q p).2 hτ
  have h4ρ : 4 * ρ ≤ q := le_trans (Nat.mul_le_mul_right ρ (by omega)) hA
  have hE : p * ρ ≤ q + ρ := by
    have : p * ρ = (p - 1) * ρ + ρ := by
      rw [Nat.sub_mul, one_mul]; have := Nat.le_mul_of_pos_left ρ hp0; omega
    omega
  -- the least `n` with `q + p ≤ ((n+1)p + 1)ρ`
  have hex : ∃ n, q + p ≤ ((n + 1) * p + 1) * ρ :=
    ⟨q, by nlinarith⟩
  obtain ⟨n, hn⟩ : ∃ n, n = Nat.find hex := ⟨_, rfl⟩
  have hc : q + p ≤ ((n + 1) * p + 1) * ρ := hn ▸ Nat.find_spec hex
  have hmin : (n * p + 1) * ρ < q + p := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0]; omega
    · have := Nat.find_min hex (show n - 1 < Nat.find hex by omega)
      rw [show n - 1 + 1 = n by omega] at this
      omega
  obtain ⟨D, hD⟩ : ∃ D, D = (n * p + 1) * ρ := ⟨_, rfl⟩
  obtain ⟨c, hcd⟩ : ∃ c, c = ((n + 1) * p + 1) * ρ := ⟨_, rfl⟩
  have hcD : c = D + p * ρ := by rw [hcd, hD]; ring
  rw [← hcd] at hc
  rw [← hD] at hmin
  have hρD : ρ ≤ D := by rw [hD]; nlinarith
  have hmq : (n + 1) * p + 1 < q := by
    have h1 : (n * p + 1) * p ≤ D := by rw [hD]; exact Nat.mul_le_mul_left _ hρp
    nlinarith
  have hcpq : c < p * q := by omega
  have hpρ1 : p ≤ p * ρ := Nat.le_mul_of_pos_right p (by omega)
  have hA2 : (n + 1) * p * ρ + ρ = c := by rw [hcd]; ring
  have hcg : c - p < (p * q).totient := by omega
  -- membership
  have ccast : ((c : ℕ) : ZMod p) = q := by
    rw [hcd]; push_cast; rw [ZMod.natCast_self, cρ]; ring
  have hBcp : Bv p q (c - p) = 1 := by
    refine Bv_eq_one_iff.2 ⟨1, by omega, by omega, dvd_of_cast ?_⟩
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), ccast, ZMod.natCast_self]; ring
  have hBcqp : Bv p q (c - q - p) = 1 := by
    refine Bv_eq_one_iff.2 ⟨0, by omega, by omega, dvd_of_cast ?_⟩
    rw [zero_mul, Nat.sub_zero, Nat.cast_sub (by omega), Nat.cast_sub (by omega), ccast,
      ZMod.natCast_self]; ring
  have hqc : ¬ q ∣ c := by
    rw [hcd]; intro h
    rcases (Nat.Prime.dvd_mul hq).1 h with h | h
    · exact absurd (Nat.le_of_dvd (by omega) h) (by omega)
    · exact absurd (Nat.le_of_dvd (by omega) h) (by omega)
  obtain ⟨L', hL1, hL2, hLg, hBL⟩ := exists_gap_lt hp hq hpq (y := c) (by omega) hcg hBcp
  have hBLq : Bv p q (L' - q) = 0 := by
    rcases Bv_cases (p := p) (q := q) (L' - q) with h | h
    · exact h
    · have := Bv_add_q h; rw [Nat.sub_add_cancel (by omega), hBL] at this
      exact absurd this (by norm_num)
  -- the two prefix values
  have hd1 := Nat.div_mul_le_self L' q
  have hd2 := Nat.div_mul_le_self (L' - q) q
  have hTc : Tz p q L' ((c : ℕ) : ℤ) = 1 := by
    rw [Tz_nat (by omega), if_neg (by omega), if_neg (by intro h; exact hqc ⟨L' / q + 1, by rw [h]; ring⟩),
      Ez_out (a := c - q) (Or.inl (by omega)), Ez_in hL2 (by omega) (by omega), hBL, hBcp]
    ring
  have hTI : Tz p q (L' - q) ((c : ℕ) : ℤ) = -1 := by
    rw [Tz_nat (by omega), if_neg (by omega),
      if_neg (by intro h; exact hqc ⟨(L' - q) / q + 1, by rw [h]; ring⟩),
      Ez_in (by omega) (by omega) (by omega), hBLq, show c - q - p = c - q - p from rfl, hBcqp,
      Ez_out (a := c) (Or.inr (by omega))]
    ring
  -- each block term
  have hblk : ∀ l ∈ range (n + 1 + 1),
      Tz p q L' (((l * p * ρ : ℕ)) : ℤ) - Tz p q L' ((((l * p + 1) * ρ : ℕ)) : ℤ)
        = (if l = 0 then -1 else 0) + (if l = n + 1 then -1 else 0) := by
    intro l hl
    have hl' := mem_range.1 hl
    have hA1 : l * p * ρ ≤ (n + 1) * p * ρ :=
      Nat.mul_le_mul_right ρ (Nat.mul_le_mul_right p (by omega))
    have h1 : Tz p q L' (((l * p * ρ : ℕ)) : ℤ) = if l = 0 then -1 else 0 := by
      rcases Nat.eq_zero_or_pos l with h0 | h0
      · rw [h0, zero_mul, zero_mul, Tz_zero hq.pos, if_pos rfl]
      · rw [if_neg (by omega)]
        have : 0 < l * p * ρ := Nat.mul_pos (Nat.mul_pos h0 hp0) (by omega)
        exact Tz_le hq.pos this (by omega)
    have h2 : Tz p q L' ((((l * p + 1) * ρ : ℕ)) : ℤ) = if l = n + 1 then 1 else 0 := by
      by_cases hln : l = n + 1
      · rw [hln, if_pos rfl, ← hcd, hTc]
      · rw [if_neg hln]
        have hB1 : (l * p + 1) * ρ ≤ (n * p + 1) * ρ :=
          Nat.mul_le_mul_right ρ (by have := Nat.mul_le_mul_right p (show l ≤ n by omega); omega)
        have : 0 < (l * p + 1) * ρ := Nat.mul_pos (by omega) (by omega)
        exact Tz_le hq.pos this (by omega)
    rw [h1, h2]
    split_ifs <;> simp_all
  have hI'g : L' - q + 1 ≤ (p * q).totient := by omega
  refine ⟨n + 1, (p * q).totient - 1 - L', (p * q).totient - 1 - (L' - q), -((c : ℕ) : ZMod (p * q)),
    hmq, by omega, by omega, ?_⟩
  unfold Vm
  rw [F_symm hp hq hpq hI'g, neg_neg, F_eq_Tz hp hq hpq (by omega) hcpq, hTI]
  have hterm : ∀ l ∈ range (n + 1 + 1),
      HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) ((p * q).totient - 1 - L' + 1)
          (-((c : ℕ) : ZMod (p * q)) + (ρ : ZMod (p * q)) * (((n + 1) * p + 1 - l * p : ℕ) : ZMod (p * q)))
        - HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) ((p * q).totient - 1 - L' + 1)
          (-((c : ℕ) : ZMod (p * q)) + (ρ : ZMod (p * q)) * (((n + 1) * p - l * p : ℕ) : ZMod (p * q)))
        = (if l = 0 then -1 else 0) + (if l = n + 1 then -1 else 0) := by
    intro l hl
    have hl' := mem_range.1 hl
    have hlp : l * p ≤ (n + 1) * p := Nat.mul_le_mul_right p (by omega)
    have hA1 : l * p * ρ ≤ (n + 1) * p * ρ := Nat.mul_le_mul_right ρ hlp
    have hA3 : (l * p + 1) * ρ ≤ c := by rw [hcd]; exact Nat.mul_le_mul_right ρ (by omega)
    have e1 : -((c : ℕ) : ZMod (p * q)) + (ρ : ZMod (p * q)) * (((n + 1) * p + 1 - l * p : ℕ) : ZMod (p * q))
        = -((l * p * ρ : ℕ) : ZMod (p * q)) := by
      rw [hcd, Nat.cast_sub (by omega)]; push_cast; ring
    have e2 : -((c : ℕ) : ZMod (p * q)) + (ρ : ZMod (p * q)) * (((n + 1) * p - l * p : ℕ) : ZMod (p * q))
        = -(((l * p + 1) * ρ : ℕ) : ZMod (p * q)) := by
      rw [hcd, Nat.cast_sub hlp]; push_cast; ring
    rw [e1, e2, F_symm hp hq hpq (by omega), F_symm hp hq hpq (by omega), neg_neg, neg_neg,
      F_eq_Tz hp hq hpq (by omega) (by omega), F_eq_Tz hp hq hpq (by omega) (by omega)]
    exact hblk l hl
  rw [sum_congr rfl hterm, sum_add_distrib, sum_ite_eq' (range (n + 1 + 1)) 0,
    sum_ite_eq' (range (n + 1 + 1)) (n + 1), if_pos (mem_range.2 (by omega)),
    if_pos (mem_range.2 (by omega))]
  norm_num

/-- **Theorem 4A.4l in Lean.** Setting `Base`, `5 ≤ p`, `p ≤ ρ < q` with `ρ ≡ q (mod p)`. Then
`Φ_pqrs` has a coefficient `±3` when `r ≡ ρ (mod pq)`, and when `r ≡ -ρ (mod pq)` with
`q < (p-1)ρ`. -/
theorem Base.three_le_l (H : Base p q r s w) (hp5 : 5 ≤ p) {ρ : ℕ} (hρp : p ≤ ρ) (hρq : ρ < q)
    (hτ : ρ % p = q % p)
    (hr : r % (p * q) = ρ ∨ (r % (p * q) = p * q - ρ ∧ q < (p - 1) * ρ)) :
    ∃ N, 3 ≤ |(cyclotomic (p * q * r * s) ℤ).coeff N| := by
  have hp := H.hp; have hq := H.hq; have hpq := H.hpq
  have hρpq : ρ ≤ p * q := le_trans hρq.le (Nat.le_mul_of_pos_left q hp.pos)
  have hp1q : 1 * p + 1 < q := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    rcases hq.eq_two_or_odd with h' | h'
    · omega
    omega
  rcases hr with hr | ⟨hr, hA⟩
  · have hc : (r : ZMod (p * q)) = (ρ : ZMod (p * q)) := by rw [← ZMod.natCast_mod, hr]
    by_cases hA : q < (p - 1) * ρ
    · obtain ⟨L, I, x, hI, hLI, hV⟩ := Vm_l_plus hp hq hpq (by omega) hρp hρq hτ hA
      obtain ⟨N, hN⟩ := H.exists_coeff_Vm hp1q hI hLI x
      exact ⟨N, by rw [hN, hc, hV]; norm_num⟩
    · obtain ⟨m, L, I, x, hm, hI, hLI, hV⟩ :=
        Vm_l_plus_small hp hq hpq hp5 hρp hρq hτ (by omega)
      obtain ⟨N, hN⟩ := H.exists_coeff_Vm hm hI hLI x
      exact ⟨N, by rw [hN, hc, hV]; norm_num⟩
  · have hc : (r : ZMod (p * q)) = -(ρ : ZMod (p * q)) := by
      rw [← ZMod.natCast_mod, hr, Nat.cast_sub hρpq, ZMod.natCast_self, zero_sub]
    obtain ⟨L, I, x, hI, hLI, hV⟩ := Vm_l_minus hp hq hpq (by omega) hρp hρq hτ hA
    obtain ⟨N, hN⟩ := H.exists_coeff_Vm hp1q hI hLI x
    exact ⟨N, by rw [hN, hc, hV]; norm_num⟩

/-- **Theorem 4A.4l in Lean, family `±1/w`.** Let `5 ≤ p < q < r < s` be primes, `w ≥ 2` with
`w ≡ 1 (mod pq)` and `φ(pq) w < r`, and `pqr < s` with `s w ≡ ±1 (mod pqr)`. If `p ≤ ρ < q`,
`ρ ≡ q (mod p)` and `r ≡ ρ (mod pq)`, or `r ≡ -ρ (mod pq)` with `q < (p-1)ρ`, then `Φ_pqrs` has a
coefficient `±3`. -/
theorem three_le_height_l (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hp5 : 5 ≤ p) (hpq : p < q) (hqr : q < r) (hms : p * q * r < s) (hw : 2 ≤ w)
    (hwn : w % (p * q) = 1) (hgw : (p * q).totient * w < r)
    (hsw : (s * w) % (p * q * r) = 1 ∨ (s * w) % (p * q * r) = p * q * r - 1) {ρ : ℕ}
    (hρp : p ≤ ρ) (hρq : ρ < q) (hτ : ρ % p = q % p)
    (hρr : r % (p * q) = ρ ∨ (r % (p * q) = p * q - ρ ∧ q < (p - 1) * ρ)) :
    ∃ N, 3 ≤ |(cyclotomic (p * q * r * s) ℤ).coeff N| := by
  have hp3 : 3 ≤ p := by omega
  rcases hsw with h1 | h1
  · exact (Base.mk hp hq hr hs hp3 hpq hqr hms hw hwn hgw h1).three_le_l hp5 hρp hρq hτ hρr
  · obtain ⟨s', B', hrefl⟩ := exists_reflect hp hq hr hs hp3 hpq hqr hms hw hwn hgw h1
    obtain ⟨N, hN⟩ := B'.three_le_l hp5 hρp hρq hτ hρr
    obtain ⟨N', hN'⟩ := hrefl N
    exact ⟨N', by rw [hN', abs_neg]; exact hN⟩

end Quinary.Window
