import Math.NumberTheory.Cyclotomic.Quinary.VariableJump

/-!
# A family of non-flat quinary polynomials with arbitrary r and s

When q is congruent to a or -a modulo p, two coefficients at distance a
in the initial copy of Φ_pq give the required obstruction. If r is too
small for this copy, the coefficient of degree r already suffices.
-/

open Polynomial Finset
namespace Quinary.Jump

variable {p q r s t a u : ℕ}

private lemma nd {x y : ℕ} (hx : x.Prime) (h : x < y) : ¬ y ∣ x :=
  fun hd => h.not_ge (Nat.le_of_dvd hx.pos hd)

private lemma rdiv (B : Base p q r s) : ¬ r ∣ p*q := by
  rw [B.hr.dvd_mul]
  exact not_or.mpr ⟨nd B.hp (B.pq.trans B.qr), nd B.hq B.qr⟩

private lemma tdiv (B : Base p q r s) (ht : t.Prime) (hst : s < t) :
    ¬ t ∣ p*q*r*s := by
  rw [ht.dvd_mul, ht.dvd_mul, ht.dvd_mul]
  exact not_or.mpr ⟨not_or.mpr ⟨not_or.mpr ⟨nd B.hp (B.pq.trans (B.qr.trans (B.rs.trans hst))),
    nd B.hq (B.qr.trans (B.rs.trans hst))⟩, nd B.hr (B.rs.trans hst)⟩, nd B.hs hst⟩

private lemma degree_step {m z : ℕ} (hm : 0 < m) (hz : z.Prime) (hd : ¬ z ∣ m) :
    (psi (m*z)).natDegree ≤ (psi m).natDegree*z + m := by
  have h := psi_natDegree (Nat.mul_pos hm hz.pos)
  rw [Nat.totient_mul (Nat.coprime_comm.mp (hz.coprime_iff_not_dvd.mpr hd)),
    Nat.totient_prime hz] at h
  have ht := Nat.totient_le m
  have h1 := congrArg (· * z) (psi_natDegree hm)
  rw [add_mul] at h1
  have h2 : m.totient*z = m.totient*(z-1)+m.totient := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hz.one_le]
  omega

private lemma room (B : Base p q r s) (hr : q+p ≤ r) (ha : 3*a < p) (hu : u < p) :
    a * (psi (p*q*r*s)).natDegree + q*u < p*q*r*s := by
  have hp := B.hp.pos
  have hq := B.hq.pos
  have hpq := B.pq
  have hrs := B.rs
  have h1 := psi_natDegree hp
  rw [Nat.totient_prime B.hp] at h1
  have h2 := degree_step hp B.hq (nd B.hp hpq)
  have h3 := degree_step (Nat.mul_pos hp hq) B.hr (rdiv B)
  have h4 := degree_step (Nat.mul_pos (Nat.mul_pos hp hq) B.hr.pos) B.hs B.sdiv
  have hE1 : (psi p).natDegree = 1 := by omega
  rw [hE1, one_mul] at h2
  have hE2 : p * (psi (p*q)).natDegree ≤ 2*(p*q) := by
    nlinarith only [Nat.mul_le_mul_left p h2, Nat.mul_le_mul_left p hpq.le]
  have hE3 : 2*p * (psi (p*q*r)).natDegree ≤ 5*(p*q*r) := by
    nlinarith only [Nat.mul_le_mul_left (2*p) h3, Nat.mul_le_mul_right r hE2,
      Nat.mul_le_mul_left (p*q) (show 2*p ≤ r by omega)]
  have hE4 : p * (psi (p*q*r*s)).natDegree ≤ 3*(p*q*r*s) := by
    nlinarith only [Nat.mul_le_mul_left (2*p) h4, Nat.mul_le_mul_right s hE3,
      Nat.mul_le_mul_left (p*q*r) (show 2*p ≤ s by omega)]
  have h5 : p * (q*u) < p*q*r*s := by
    rw [← mul_assoc]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (by omega : u < r) (Nat.mul_pos hp hq))
      (Nat.le_mul_of_pos_right _ B.hs.pos)
  apply Nat.lt_of_mul_lt_mul_left (a := p)
  nlinarith only [Nat.mul_le_mul_left a hE4, h5,
    Nat.mul_le_mul_right (p*q*r*s) (show 3*a+1 ≤ p by omega)]

private lemma close (B : Base p q r s) (ht : t.Prime) (hst : s < t) (hr : r < q+p) :
    (cyclotomic (p*q*r*s*t) ℤ).coeff r = -2 := by
  have hp := B.p3
  have hpq := B.pq
  have hqr := B.qr
  have hrs := B.rs
  have h1 := class_formula B.m_ge ht (tdiv B ht hst) 0 r (by omega)
  have h2 := class_formula (two_le_mul2 B.hp B.hq) B.hr (rdiv B) 1 0 B.hr.pos
  have h3 : r < p*q := by have := Nat.mul_le_mul_right q hp; omega
  have h4 : r < p*q*r*s := hrs.trans_le B.s_le_m
  have h5 : (cyclotomic (p*q) ℤ).coeff 1 = -1 := by
    rw [apq_lt_q B.hp B.hq B.pq_ne (by omega), e, Nat.mod_eq_of_lt (by omega)]
    decide
  rw [mul_zero, zero_add, sum_range_one, cyclotomic_coeff_zero ℤ B.m_ge,
    Nat.sub_zero, mul_zero, zero_add, Nat.mod_eq_of_lt h4, one_mul,
    psi_pqrs_lt_s B.hp B.hq B.hr B.hs B.sdiv hrs, neg_neg] at h1
  rw [mul_one, add_zero, sum_range_succ, sum_range_one,
    cyclotomic_coeff_zero ℤ (two_le_mul2 B.hp B.hq), h5] at h2
  rw [h1, h2]
  simp only [Nat.sub_zero, Nat.sub_self, mul_one, mul_zero, add_zero, Nat.zero_mod,
    Nat.mod_eq_of_lt h3, psi_pq_coeff B.hp B.hq B.pq_ne]
  split_ifs <;> omega

private lemma initial (B : Base p q r s) {i : ℕ} (hi : i < r) :
    (cyclotomic (p*q*r*s) ℤ).coeff i = (cyclotomic (p*q) ℤ).coeff i := by
  have he := class_formula B.m'_ge B.hs B.sdiv 0 i (hi.trans B.rs)
  rw [mul_zero, zero_add, sum_range_one, Nat.sub_zero, mul_zero, zero_add,
    Nat.mod_eq_of_lt (hi.trans_le B.r_le_m'), cyclotomic_coeff_zero ℤ B.m'_ge,
    one_mul, psi_pqr_lt_r B.hp B.hq B.hr B.pq B.qr hi, neg_neg] at he
  exact he

private lemma pair (B : Base p q r s) (hr : q+p ≤ r) (ha : 2 ≤ a) (hap : 3*a < p)
    (hq : q % p = a ∨ q % p = p-a) :
    ∃ k, 0 < k ∧ k ≤ q ∧ (cyclotomic (p*q*r*s) ℤ).coeff k = 1 ∧
      (cyclotomic (p*q*r*s) ℤ).coeff (k+a) = 1 := by
  have hpq := B.pq
  have eq : e p q = 0 := by unfold e; split_ifs <;> omega
  have cq : (cyclotomic (p*q*r*s) ℤ).coeff q = 1 := by
    rw [initial B B.qr, apq_lt_two_q B.hp B.hq B.pq_ne le_rfl (by omega), eq,
      Nat.sub_self, e, Nat.zero_mod]
    decide
  rcases hq with h | h
  · refine ⟨q-a, by omega, by omega, ?_, by rwa [Nat.sub_add_cancel (by omega : a ≤ q)]⟩
    have hm : (q-a)%p = 0 := by
      have hq' : q ≡ a [MOD p] := by rw [Nat.ModEq, h, Nat.mod_eq_of_lt (by omega)]
      have hs := hq'.sub_right (by omega : a ≤ q) le_rfl
      rw [Nat.sub_self] at hs
      simpa only [Nat.ModEq, Nat.zero_mod] using hs
    rw [initial B (by omega), apq_lt_q B.hp B.hq B.pq_ne (by omega), e, hm]
    decide
  · refine ⟨q, B.hq.pos, le_rfl, cq, ?_⟩
    have hm : (q+a)%p = 0 := by
      rw [Nat.add_mod, h, Nat.mod_eq_of_lt (by omega : a < p), Nat.sub_add_cancel (by omega),
        Nat.mod_self]
    have ea : e p a = 0 := by
      rw [e, Nat.mod_eq_of_lt (by omega)]
      split_ifs <;> omega
    rw [initial B (by omega), apq_lt_two_q B.hp B.hq B.pq_ne (by omega) (by omega),
      Nat.add_sub_cancel_left, ea, e, hm]
    decide

/-- No spacing conditions on the third or fourth prime. -/
theorem family (B : Base p q r s) (ht : t.Prime) (hst : s < t)
    (ha : 2 ≤ a) (hap : 3*a ≤ p) (hq : q % p = a ∨ q % p = p-a)
    (hu : 0 < u) (hp : u < p) (hc : a.Coprime u) (hj : Relation (p*q*r*s) a t u) :
    ∃ i, 2 ≤ |(cyclotomic (p*q*r*s*t) ℤ).coeff i| := by
  have hlt : 3*a < p := by
    refine lt_of_le_of_ne hap ?_
    intro h
    have h3 : 3 ∣ p := ⟨a, h.symm⟩
    rcases (Nat.dvd_prime B.hp).mp h3 with h' | h' <;> omega
  by_cases hr : r < q+p
  · exact ⟨r, by rw [close B ht hst hr]; decide⟩
  obtain ⟨k, hk, hkq, h₁, h₂⟩ := pair B (by omega) ha hlt hq
  have hb := room B (by omega) hlt hp
  apply nonflat B ht (tdiv B ht hst) hj (by omega) hu hp hc hk
    (lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right u hkq) _) hb)
  dsimp only
  right
  rw [h₁, h₂]
  decide

end Quinary.Jump
