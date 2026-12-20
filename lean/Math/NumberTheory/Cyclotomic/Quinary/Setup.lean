import Math.NumberTheory.Cyclotomic.Quinary.Low

/-!
# Standing hypotheses and the two reductions

`Base p q r s`: primes `3 ≤ p < q < r < s` with `s ∤ pqr`. Under it:

* `lift`: a short sum `∑_{n<c} ψ_m(n) a_m(k + c - n)` of absolute value 2 (with `m = pqrs`)
  is a coefficient, up to sign, of `Φ_{mt}` for every prime `t ≡ ±1 (mod m)`;
* `short_sum_small`: for `c ≤ p` that short sum is `-∑_{n<c} a_m(k + c - n)`;
* `level_two_small_one`, `level_two_small_neg`: for `K < p`, the coefficient `a_m(sK + γ)`
  is a sum of `K + 1` coefficients of `Φ_pq`.
-/

open Polynomial Finset

namespace Quinary

lemma odd_of_prime_ge {x : ℕ} (hx : x.Prime) (h3 : 3 ≤ x) : x % 2 = 1 := by
  rcases hx.eq_two_or_odd with h | h
  · omega
  · exact h

structure Base (p q r s : ℕ) : Prop where
  hp : p.Prime
  hq : q.Prime
  hr : r.Prime
  hs : s.Prime
  p3 : 3 ≤ p
  pq : p < q
  qr : q < r
  rs : r < s
  sdiv : ¬ s ∣ p * q * r

namespace Base

variable {p q r s : ℕ} (B : Base p q r s)
include B

lemma q_ge : p + 2 ≤ q := by
  have := odd_of_prime_ge B.hp B.p3
  have := odd_of_prime_ge B.hq (by have := B.p3; have := B.pq; omega)
  have := B.pq
  omega

lemma r_ge : q + 2 ≤ r := by
  have := odd_of_prime_ge B.hq (by have := B.p3; have := B.pq; omega)
  have := odd_of_prime_ge B.hr (by have := B.p3; have := B.pq; have := B.qr; omega)
  have := B.qr
  omega

lemma pq_ne : p ≠ q := B.pq.ne

lemma m'_ge : 2 ≤ p * q * r := two_le_mul3 B.hp B.hq B.hr

lemma m_ge : 2 ≤ p * q * r * s :=
  le_trans B.m'_ge (Nat.le_mul_of_pos_right _ B.hs.pos)

lemma r_le_m' : r ≤ p * q * r := Nat.le_mul_of_pos_left r (Nat.mul_pos B.hp.pos B.hq.pos)

lemma p_le_pq : p ≤ p * q := Nat.le_mul_of_pos_right p B.hq.pos

lemma s_le_m : s ≤ p * q * r * s := Nat.le_mul_of_pos_left s (by
  have := B.m'_ge; omega)

/-- `a_pqr(J) = 1` for `J < p`. -/
lemma apqr_small {J : ℕ} (hJ : J < p) : (cyclotomic (p * q * r) ℤ).coeff J = 1 := by
  have := B.pq; have := B.qr
  rw [apqr_lt_r B.hp B.hq B.hr B.pq B.qr (by omega),
    Nat.mod_eq_of_lt (lt_of_lt_of_le hJ B.p_le_pq), psi_pq_coeff B.hp B.hq B.pq_ne,
    if_neg (by omega), if_pos hJ]
  norm_num

/-- `ψ_pqrs(n) = -1` for `n < p`. -/
lemma psi_m_small {n : ℕ} (hn : n < p) : (psi (p * q * r * s)).coeff n = -1 := by
  have := B.pq; have := B.qr; have := B.rs
  rw [psi_pqrs_lt_s B.hp B.hq B.hr B.hs B.sdiv (by omega), B.apqr_small hn]

/-- For `c ≤ p` the short sum is minus a window sum of `Φ_pqrs`. -/
lemma short_sum_small (k : ℕ) {c : ℕ} (hc : c ≤ p) :
    ∑ n ∈ range c, (psi (p * q * r * s)).coeff n * (cyclotomic (p * q * r * s) ℤ).coeff (k + c - n)
      = - ∑ n ∈ range c, (cyclotomic (p * q * r * s) ℤ).coeff (k + c - n) := by
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun n hn => ?_
  rw [mem_range] at hn
  rw [B.psi_m_small (by omega)]
  ring

/-- `deg ψ_pqrs ≥ s`. -/
lemma s_le_deg_psi : s ≤ (psi (p * q * r * s)).natDegree := by
  have hm' := B.m'_ge
  rw [psi_mul_prime (by omega) B.hs B.sdiv, natDegree_mul (cyclotomic_ne_zero _ ℤ)
    (by
      intro h
      have := congrArg natDegree h
      rw [natDegree_expand, natDegree_zero] at this
      have h1 := psi_natDegree (n := p * q * r) (by omega)
      have h2 : (p * q * r).totient < p * q * r := Nat.totient_lt _ (by omega)
      rcases Nat.mul_eq_zero.1 this with h3 | h3
      · omega
      · have := B.hs.pos; omega),
    natDegree_expand]
  have h1 := psi_natDegree (n := p * q * r) (by omega)
  have h2 : (p * q * r).totient < p * q * r := Nat.totient_lt _ (by omega)
  have h3 : 1 ≤ (psi (p * q * r)).natDegree := by omega
  nlinarith

/-- **Lift.** A short sum of absolute value 2 gives a coefficient of absolute value 2 of
`Φ_{pqrst}` for every prime `t ≡ ±1 (mod pqrs)`. -/
theorem lift {t : ℕ} (ht : t.Prime)
    (ht1 : t % (p * q * r * s) = 1 ∨ t % (p * q * r * s) = p * q * r * s - 1)
    (k c : ℕ) (hc0 : 0 < c) (hcs : c ≤ s)
    (hW : |∑ n ∈ range c, (psi (p * q * r * s)).coeff n
        * (cyclotomic (p * q * r * s) ℤ).coeff (k + c - n)| = 2) :
    ∃ N, |(cyclotomic (p * q * r * s * t) ℤ).coeff N| = 2 := by
  have hm := B.m_ge
  have hsm := B.s_le_m
  have hdeg := B.s_le_deg_psi
  have h3s : 3 * s ≤ p * q * r * s := Nat.mul_le_mul_right s (by
    have := B.p3; have := Nat.le_mul_of_pos_right p (Nat.mul_pos B.hq.pos B.hr.pos)
    rw [← mul_assoc] at this; omega)
  have htdiv : ¬ t ∣ p * q * r * s := by
    intro h
    have hts : t ≤ s := by
      rcases (Nat.Prime.dvd_mul ht).1 h with h | h
      · rcases (Nat.Prime.dvd_mul ht).1 h with h | h
        · rcases (Nat.Prime.dvd_mul ht).1 h with h | h
          · have := Nat.le_of_dvd B.hp.pos h; have := B.pq; have := B.qr; have := B.rs; omega
          · have := Nat.le_of_dvd B.hq.pos h; have := B.qr; have := B.rs; omega
        · have := Nat.le_of_dvd B.hr.pos h; have := B.rs; omega
      · exact Nat.le_of_dvd B.hs.pos h
    have := Nat.mod_le t (p * q * r * s)
    have := ht.two_le
    rcases ht1 with h1 | h1
    · rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
    · omega
  generalize p * q * r * s = M at *
  rcases ht1 with h1 | h1
  · have htm : M < t := by
      have := Nat.mod_add_div t (M)
      rw [h1] at this
      rcases Nat.eq_zero_or_pos (t / (M)) with h0 | h0
      · rw [h0, mul_zero] at this; have := ht.two_le; omega
      · have : M ≤ M * (t / (M)) :=
          Nat.le_mul_of_pos_right _ h0
        omega
    refine ⟨t * k + c, ?_⟩
    rw [coeff_mod_one hm ht htdiv h1 k c (by omega) hc0 (by omega)]
    exact hW
  · refine ⟨t * k + ((psi M).natDegree - c), ?_⟩
    rw [coeff_mod_neg_one hm ht htdiv h1 k c hc0 (le_trans hcs hdeg), abs_neg]
    exact hW

/-- Second level, `s ≡ 1 (mod pqr)`, `K < p`. -/
lemma level_two_small_one (hs1 : s % (p * q * r) = 1) {K γ : ℕ} (hK : K < p)
    (hKγ : K + γ < r) :
    (cyclotomic (p * q * r * s) ℤ).coeff (s * K + γ)
      = ∑ J ∈ range (K + 1), (cyclotomic (p * q) ℤ).coeff (K - J + γ) := by
  have := B.rs; have := B.r_le_m'
  rw [level_two_one B.m'_ge B.hs B.sdiv hs1 K γ (by omega) (by omega), ← sum_neg_distrib]
  refine sum_congr rfl fun J hJ => ?_
  rw [mem_range] at hJ
  rw [B.apqr_small (by omega), psi_pqr_lt_r B.hp B.hq B.hr B.pq B.qr (by omega)]
  ring

/-- Second level, `s ≡ -1 (mod pqr)`, `K < p`. -/
lemma level_two_small_neg (hs1 : s % (p * q * r) = p * q * r - 1) {K γ : ℕ} (hK : K < p)
    (hKγ : K ≤ γ) (hγ : γ < r) :
    (cyclotomic (p * q * r * s) ℤ).coeff (s * K + γ)
      = ∑ J ∈ range (K + 1), (cyclotomic (p * q) ℤ).coeff (γ - (K - J)) := by
  have := B.rs; have := B.r_le_m'
  rw [level_two_neg_one B.m'_ge B.hs B.sdiv hs1 K γ (by omega) hKγ (by omega),
    ← sum_neg_distrib]
  refine sum_congr rfl fun J hJ => ?_
  rw [mem_range] at hJ
  rw [B.apqr_small (by omega), psi_pqr_lt_r B.hp B.hq B.hr B.pq B.qr (by omega)]
  ring

end Base

end Quinary
