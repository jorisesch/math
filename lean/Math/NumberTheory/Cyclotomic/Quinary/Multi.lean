import Math.NumberTheory.Cyclotomic.Quinary.Chain

/-!
# Five primes, `t ≡ ±1 (mod pqrs)`: sums of several shifted entries of a row

`Qc m c Y = ∑_{n<c} a_m(n) ψ_m((Y - n) mod m)` is the entry in row `c` and column `Y mod m` of
the cyclic array of the base `m`. For a prime `s ∤ m`, the short sum of the base `m s` that
ends at `k s + y₀`, `y₀ < s`, is a sum of `k + 1` entries of one row (`short_multi`):
`∑_{n<c} ψ_ms(n) a_ms(k s + y₀ - n) = ∑_{j ≤ k} a_m(j) Q_c((k - j) s + y₀)`.
So a flat `Φ_pqrst` with `t ≡ ±1 (mod pqrs)` bounds every such sum by `1` (`multi_of_flat`).

The file also computes the columns that the later witnesses use: the column of `0`, a column
past its end, and the column of a `z = t₀ r - N` with `pq ∣ N` and `t₀ < p`, which has one
nonzero entry (`col_small`).
-/

open Polynomial Finset

namespace Quinary.Column

open ElderSix SmallFour Transfer Strip

/-! ### The cyclic array -/

/-- The entry in row `c`, column `Y mod m`, of the cyclic array of the base `m`. -/
noncomputable def Qc (m c Y : ℕ) : ℤ :=
  ∑ n ∈ range c, (cyclotomic m ℤ).coeff n * (psi m).coeff ((Y + m - n) % m)

lemma Qc_mod {m c : ℕ} (hc : c ≤ m) (Y : ℕ) : Qc m c Y = Qc m c (Y % m) := by
  rw [Qc, Qc]
  refine sum_congr rfl fun n hn => ?_
  rw [mem_range] at hn
  have hY := Nat.mod_lt Y (by omega : 0 < m)
  rw [show Y + m - n = m - n + Y by omega, ← Nat.add_mod_mod (m - n) Y m,
    show m - n + Y % m = Y % m + m - n by omega]

lemma Qc_eq {m y c : ℕ} (hym : y < m) (hcy : c ≤ y + 1) :
    Qc m c y = ∑ n ∈ range c, (cyclotomic m ℤ).coeff n * (psi m).coeff (y - n) := by
  rw [Qc]
  refine sum_congr rfl fun n hn => ?_
  rw [mem_range] at hn
  rw [show y + m - n = y - n + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

lemma psi_high {m i : ℕ} (hm : 2 ≤ m) (hi : m < i + m.totient) : (psi m).coeff i = 0 := by
  have := psi_natDegree (n := m) (by omega)
  exact coeff_eq_zero_of_natDegree_lt (by omega)

/-- The column of `0`. -/
lemma Qc_zero {m c : ℕ} (hm : 2 ≤ m) (hc0 : 0 < c) (hcD : c ≤ m.totient) : Qc m c 0 = -1 := by
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  have hD : m.totient < m := Nat.totient_lt _ (by omega)
  rw [Qc, sum_range_succ', Nat.sub_zero, zero_add, Nat.mod_self, cyclotomic_coeff_zero ℤ hm,
    psi_coeff_zero hm]
  have h0 : ∑ n ∈ range c',
      (cyclotomic m ℤ).coeff (n + 1) * (psi m).coeff ((m - (n + 1)) % m) = 0 :=
    sum_eq_zero fun n hn => by
      rw [mem_range] at hn
      rw [Nat.mod_eq_of_lt (by omega), psi_high hm (by omega), mul_zero]
  rw [h0]
  ring

/-- A column past its end. -/
lemma Qc_over {m y c : ℕ} (hm : 2 ≤ m) (hy0 : 0 < y) (hym : y < m) (hyc : y < c)
    (hcD : c ≤ m.totient) : Qc m c y = 0 := by
  have h1 : ∑ n ∈ range (y + 1),
      (cyclotomic m ℤ).coeff n * (psi m).coeff ((y + m - n) % m) = 0 := by
    rw [← column_full hm hy0 hym]
    refine sum_congr rfl fun n hn => ?_
    rw [mem_range] at hn
    rw [show y + m - n = y - n + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have h2 : ∑ n ∈ Ico (y + 1) c,
      (cyclotomic m ℤ).coeff n * (psi m).coeff ((y + m - n) % m) = 0 :=
    sum_eq_zero fun n hn => by
      rw [mem_Ico] at hn
      rw [Nat.mod_eq_of_lt (by omega), psi_high hm (by omega), mul_zero]
  rw [Qc, ← sum_range_add_sum_Ico _ (show y + 1 ≤ c by omega), h1, h2, add_zero]

/-! ### Several shifted entries -/

/-- **Sums of several shifted entries of a row.** -/
theorem short_multi {m s : ℕ} (hm : 2 ≤ m) (hs : s.Prime) (hdiv : ¬ s ∣ m) {k y0 c : ℕ}
    (hk : 1 ≤ k) (hy0 : y0 < s) (hcs : c ≤ s) (hcD : c ≤ m.totient) :
    ∑ n ∈ range c, (psi (m * s)).coeff n * (cyclotomic (m * s) ℤ).coeff (s * k + y0 - n)
      = ∑ j ∈ range (k + 1), (cyclotomic m ℤ).coeff j * Qc m c (s * (k - j) + y0) := by
  have hD : m.totient < m := Nat.totient_lt _ (by omega)
  have hsk : s ≤ s * k := Nat.le_mul_of_pos_right s hk
  simp only [Qc, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun n hn => ?_
  rw [mem_range] at hn
  rw [psi_mul_prime_coeff hm hs hdiv (by omega : n < s)]
  by_cases hny : n ≤ y0
  · rw [show s * k + y0 - n = s * k + (y0 - n) by omega,
      class_formula hm hs hdiv k (y0 - n) (by omega), neg_mul_neg, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [show s * (k - j) + y0 + m - n = s * (k - j) + (y0 - n) + m by omega,
      Nat.add_mod_right]
    ring
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [show s * (k' + 1) + y0 - n = s * k' + (s + y0 - n) by rw [Nat.mul_succ]; omega,
      class_formula hm hs hdiv k' (s + y0 - n) (by omega), neg_mul_neg, mul_sum,
      sum_range_succ _ (k' + 1), Nat.sub_self, mul_zero, zero_add,
      Nat.mod_eq_of_lt (by omega : y0 + m - n < m), psi_high hm (by omega), mul_zero,
      mul_zero, add_zero]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    rw [show s * (k' + 1 - j) + y0 + m - n = s * (k' - j) + (s + y0 - n) + m by
        rw [Nat.succ_sub (by omega : j ≤ k'), Nat.mul_succ]; omega,
      Nat.add_mod_right]
    ring

variable {p q r s t : ℕ}

lemma totient_pqr (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hlt : p < q) (hqr : q < r) :
    (p * q * r).totient = (p - 1) * (q - 1) * (r - 1) := by
  have hcop : Nat.Coprime (p * q) r :=
    ((Nat.Prime.coprime_iff_not_dvd hr).2 (r_ndvd hp hq hr hlt hqr)).symm
  rw [Nat.totient_mul hcop, totient_pq hp hq hlt.ne, Nat.totient_prime hr]

/-- `p r ≤ φ(pqr)`. -/
lemma pr_le_totient (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hp3 : 3 ≤ p) (hlt : p < q)
    (hqr : q < r) : p * r ≤ (p * q * r).totient := by
  rw [totient_pqr hp hq hr hlt hqr]
  have h1 : 2 * p ≤ (p - 1) * (q - 1) :=
    le_trans (Nat.mul_le_mul_left 2 (by omega : p ≤ q - 1))
      (Nat.mul_le_mul_right (q - 1) (by omega : 2 ≤ p - 1))
  have h2 : 2 * p * (r - 1) ≤ (p - 1) * (q - 1) * (r - 1) := Nat.mul_le_mul_right _ h1
  have h3 : p * r ≤ 2 * p * (r - 1) := by
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    have : 1 ≤ r' := by omega
    nlinarith
  omega

/-- **Several entries of a row are flat together.** -/
theorem multi_of_flat (B : Base p q r s) (ht : t.Prime)
    (ht1 : t % (p * q * r * s) = 1 ∨ t % (p * q * r * s) = p * q * r * s - 1)
    (hflat : ∀ N, |(cyclotomic (p * q * r * s * t) ℤ).coeff N| ≤ 1) {k y0 c : ℕ}
    (hk1 : 1 ≤ k) (hkp : k < p * r) (hy0 : y0 < s) (hc0 : 0 < c) (hcs : c ≤ s)
    (hcD : c ≤ (p * q * r).totient) :
    |∑ j ∈ range (k + 1),
        (cyclotomic (p * q * r) ℤ).coeff j * Qc (p * q * r) c (s * (k - j) + y0)| ≤ 1 := by
  by_contra hc
  rw [not_le] at hc
  have hm := B.m'_ge
  have hsk : s ≤ s * k := Nat.le_mul_of_pos_right s hk1
  have hdeg : s * k + y0 ≤ (psi (p * q * r * s)).natDegree := by
    have h1 := deg_psi B.hp B.hq B.hr B.pq B.qr
    rw [psi_mul_prime (by omega) B.hs B.sdiv, natDegree_mul (cyclotomic_ne_zero _ ℤ)
      (by
        intro h
        have := congrArg natDegree h
        rw [natDegree_expand, natDegree_zero] at this
        have h2 : 1 ≤ p * r := Nat.mul_pos B.hp.pos B.hr.pos
        rcases Nat.mul_eq_zero.1 this with h3 | h3
        · omega
        · have := B.hs.pos; omega),
      natDegree_expand]
    have h3 : (k + 1) * s ≤ (psi (p * q * r)).natDegree * s :=
      Nat.mul_le_mul_right s (by omega)
    rw [add_one_mul, mul_comm k s] at h3
    omega
  have hle : s * k + y0 ≤ p * q * r * s := by
    have h1 : (k + 1) * s ≤ p * q * r * s := Nat.mul_le_mul_right s (by
      have : p * r ≤ p * q * r := by
        rw [mul_assoc, mul_comm q r, ← mul_assoc]
        exact Nat.le_mul_of_pos_right _ B.hq.pos
      omega)
    rw [add_one_mul, mul_comm k s] at h1
    omega
  have hST : ShortTwo (p * q * r * s) (s * k + y0) := by
    refine ⟨s * k + y0 - c, c, hc0, by omega, ?_⟩
    rw [show s * k + y0 - c + c = s * k + y0 by omega,
      short_multi hm B.hs B.sdiv hk1 hy0 hcs hcD]
    omega
  obtain ⟨N, hN⟩ := hST.exists_coeff B.m_ge ht (t_ndvd B ht ht1) ht1 hle hdeg
  have := hflat N
  omega

/-! ### Rows read in the direction of `r` -/

/-- The row `d(e)`: `e` for `r ≡ 1 (mod pq)` and `g + 1 - e` otherwise. -/
def dR (p q r e : ℕ) : ℕ := if r % (p * q) = 1 then e else (p - 1) * (q - 1) + 1 - e

lemma dR_range {e : ℕ} (he1 : 1 ≤ e) (heg : e ≤ (p - 1) * (q - 1)) :
    1 ≤ dR p q r e ∧ dR p q r e ≤ (p - 1) * (q - 1) := by
  unfold dR
  split_ifs <;> omega

lemma dR_dR {e : ℕ} (he1 : 1 ≤ e) (heg : e ≤ (p - 1) * (q - 1)) :
    dR p q r (dR p q r e) = e := by
  unfold dR
  split_ifs <;> omega

/-- `W_{t r - N}(d(e)) = W_t(e)` for `pq ∣ N`. -/
lemma Wt_dR (hp : p.Prime) (hq : q.Prime) (hlt : p < q)
    (hR : r % (p * q) = 1 ∨ r % (p * q) = p * q - 1) {t N e : ℕ} (ht0 : 0 < t)
    (htn : t < p * q) (hN : p * q ∣ N) (hNt : N < t * r) (he1 : 1 ≤ e)
    (heg : e ≤ (p - 1) * (q - 1)) :
    Wt p q (t * r - N) (dR p q r e) = W p q t e := by
  have hn := pq_eq hp.pos hq.pos
  have h2 := hp.two_le
  have hq2 := hq.two_le
  have hres : (t * r - N) % (p * q) = t * r % (p * q) := by
    obtain ⟨L, rfl⟩ := hN
    exact Nat.sub_mul_mod hNt.le
  rcases hR with hr1 | hr1
  · have e1 := mul_res_pos (r := r) hr1 htn
    rw [Wt_eq_W' hp hq hlt.ne (by omega) (fun hd => by
      rw [Nat.mod_eq_zero_of_dvd hd] at hres; omega) (by rw [dR, if_pos hr1]; omega),
      hres, e1, dR, if_pos hr1]
  · have e1 := mul_res_neg (r := r) hr1 ht0 htn
    have hne : r % (p * q) ≠ 1 := by
      have : 6 ≤ p * q := by nlinarith
      omega
    rw [Wt_eq_W' hp hq hlt.ne (by omega) (fun hd => by
      rw [Nat.mod_eq_zero_of_dvd hd] at hres; omega) (by rw [dR, if_neg hne]; omega),
      hres, e1, dR, if_neg hne]
    exact W_reflect hp hq hlt.ne ht0 htn (by omega)

end Quinary.Column
