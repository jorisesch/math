import Math.NumberTheory.Cyclotomic.Quinary.Transfer
import Math.NumberTheory.Cyclotomic.Quinary.Ancestors

/-!
# The five-prime base through degree `p r`

For odd primes `p < q < r < s` put `P = Φ_pq = ∑ b_j X^j`. Through degree `p r`,

  `Φ_pqrs ≡ P · ∑_{α, β < p} X^{α r + β s}`,

and below `p r` the product `ψ_pqrs · P` is `-(1 - X^r)(1 - X^s)`.
-/

open Polynomial Finset

namespace Quinary.SmallFour

open ElderSix

variable {p q r s : ℕ}

/-- `∑_{α < p} X^{α r}`. -/
noncomputable def comb (p r : ℕ) : ℤ[X] := ∑ α ∈ range p, X ^ (α * r)

lemma comb_eq (hp : p.Prime) (r : ℕ) : comb p r = expand ℤ r (cyclotomic p ℤ) := by
  haveI := Fact.mk hp
  rw [cyclotomic_prime ℤ p, map_sum, comb]
  refine sum_congr rfl fun α _ => ?_
  rw [map_pow, expand_X, ← pow_mul, mul_comm]

lemma expand_mul_comb (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (r : ℕ) :
    expand ℤ r (cyclotomic (p * q) ℤ) * comb p r = expand ℤ (r * q) (cyclotomic p ℤ) := by
  have hdiv : ¬ q ∣ p := fun h => hpq ((Nat.prime_dvd_prime_iff_eq hq hp).1 h).symm
  rw [comb_eq hp, ← map_mul, ← cyclotomic_expand_eq_cyclotomic_mul hq hdiv, expand_expand]

lemma Base.r_ndvd (B : Base p q r s) : ¬ r ∣ p * q := by
  intro h
  have := B.pq; have := B.qr
  rcases (Nat.Prime.dvd_mul B.hr).1 h with h | h
  · exact absurd (Nat.le_of_dvd B.hp.pos h) (by omega)
  · exact absurd (Nat.le_of_dvd B.hq.pos h) (by omega)

lemma Base.s_ndvd (B : Base p q r s) : ¬ s ∣ p * q := fun h =>
  B.sdiv (dvd_mul_of_dvd_left h r)

/-- `Φ_pqrs · P(X^r) P(X^s) = P(X) P(X^{rs})`. -/
lemma four_term (B : Base p q r s) :
    cyclotomic (p * q * r * s) ℤ
        * (expand ℤ r (cyclotomic (p * q) ℤ) * expand ℤ s (cyclotomic (p * q) ℤ))
      = cyclotomic (p * q) ℤ * expand ℤ (r * s) (cyclotomic (p * q) ℤ) := by
  have hrM : ¬ r ∣ p * q * s := by
    intro h
    rcases (Nat.Prime.dvd_mul B.hr).1 h with h | h
    · exact Base.r_ndvd B h
    · have := (Nat.prime_dvd_prime_iff_eq B.hr B.hs).1 h
      have := B.rs
      omega
  rw [expand_two (M := p * q) B.hr B.hs hrM (Base.s_ndvd B),
    cyclotomic_expand_eq_cyclotomic_mul B.hr (Base.r_ndvd B),
    cyclotomic_expand_eq_cyclotomic_mul B.hs (Base.s_ndvd B)]
  ring

/-- **`Φ_pqrs` through degree `p r`.** -/
theorem coeff_low (B : Base p q r s) {N : ℕ} (hN : N ≤ p * r) :
    (cyclotomic (p * q * r * s) ℤ).coeff N
      = ∑ α ∈ range p, ∑ β ∈ range p,
          if α * r + β * s ≤ N then b p q (N - (α * r + β * s)) else 0 := by
  have hpq := B.pq
  have hrs := B.rs
  have hqr := B.qr
  have h1 : p * r < r * q := by rw [mul_comm r q]; exact Nat.mul_lt_mul_of_pos_right hpq B.hr.pos
  have h2 : r * q < s * q := Nat.mul_lt_mul_of_pos_right hrs B.hq.pos
  have h3 : p * r < r * s := by
    rw [mul_comm r s]; exact Nat.mul_lt_mul_of_pos_right (by omega) B.hr.pos
  have key : cyclotomic (p * q * r * s) ℤ * expand ℤ (r * q) (cyclotomic p ℤ)
        * expand ℤ (s * q) (cyclotomic p ℤ)
      = cyclotomic (p * q) ℤ * (comb p r * comb p s)
        * expand ℤ (r * s) (cyclotomic (p * q) ℤ) := by
    rw [← expand_mul_comb B.hp B.hq hpq.ne r, ← expand_mul_comb B.hp B.hq hpq.ne s]
    linear_combination (comb p r * comb p s) * four_term B
  have hL := congrArg (fun f => f.coeff N) key
  beta_reduce at hL
  rw [coeff_mul_low (L := s * q) (by omega) (expand_cyclotomic_zero B.hp.two_le (by omega))
      (fun j hj0 hj => expand_cyclotomic_low hj0 hj),
    coeff_mul_low (L := r * q) (by omega) (expand_cyclotomic_zero B.hp.two_le (by omega))
      (fun j hj0 hj => expand_cyclotomic_low hj0 hj),
    coeff_mul_low (L := r * s) (by omega)
      (expand_cyclotomic_zero (two_le_mul2 B.hp B.hq) (by omega))
      (fun j hj0 hj => expand_cyclotomic_low hj0 hj)] at hL
  rw [hL, comb, comb, sum_mul_sum, mul_sum, finsetSum_coeff]
  refine sum_congr rfl fun α _ => ?_
  rw [mul_sum, finsetSum_coeff]
  refine sum_congr rfl fun β _ => ?_
  rw [← pow_add, coeff_mul_X_pow', b]

/-! ### The inverse side -/

/-- The coefficient of the power series `1/Φ_pq` at `z`. -/
noncomputable def cz (p q z : ℕ) : ℤ := - (psi (p * q)).coeff (z % (p * q))

/-- `Φ_pqr` below `p r`. -/
lemma apqr_low (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hlt : p < q) (hqr : q < r)
    {m : ℕ} (hm : m < p * r) :
    (cyclotomic (p * q * r) ℤ).coeff m = cz p q m - (if r ≤ m then cz p q (m - r) else 0) := by
  by_cases hmr : m < r
  · rw [apqr_lt_r hp hq hr hlt hqr hmr, if_neg (by omega), cz, sub_zero]
  · have hk1 : 1 ≤ m / r := Nat.div_pos (by omega) hr.pos
    have hkp : m / r < p := Nat.div_lt_of_lt_mul (by rwa [mul_comm] at hm)
    have hdm := Nat.div_add_mod m r
    have h := apqr_block hp hq hr hlt hqr hk1 hkp (Nat.mod_lt m hr.pos)
    have e1 : r * (m / r - 1) = r * (m / r) - r := by rw [Nat.mul_sub, mul_one]
    have e2 : r ≤ r * (m / r) := Nat.le_mul_of_pos_right r hk1
    rw [hdm, show r * (m / r - 1) + m % r = m - r by omega] at h
    rw [h, if_pos (by omega), cz, cz]
    ring

/-- `ψ_pqrs` below `p r`. -/
lemma psiM_low (B : Base p q r s) {m : ℕ} (hm : m < p * r) :
    (psi (p * q * r * s)).coeff m
      = - (cyclotomic (p * q * r) ℤ).coeff m
        + (if s ≤ m then (cyclotomic (p * q * r) ℤ).coeff (m - s) else 0) := by
  have hm' := B.m'_ge
  have hrs := B.rs
  have hp2 := B.hp.two_le
  rw [psi_mul_prime (by omega) B.hs B.sdiv, mul_comm,
    coeff_expand_mul B.hs.pos _ _ (le_refl m)]
  have hterm : ∀ j ∈ range (m + 1),
      (if s * j ≤ m then (psi (p * q * r)).coeff j * (cyclotomic (p * q * r) ℤ).coeff (m - s * j)
        else 0)
      = (if j = 0 then - (cyclotomic (p * q * r) ℤ).coeff m else 0)
        + (if j = 1 then (if s ≤ m then (cyclotomic (p * q * r) ℤ).coeff (m - s) else 0)
            else 0) := by
    intro j _
    by_cases hj : s * j ≤ m
    · have hjp : j < p := by
        by_contra hc
        have h1 : s * p ≤ s * j := Nat.mul_le_mul_left s (by omega)
        have h2 : p * r < s * p := by
          rw [mul_comm s p]; exact Nat.mul_lt_mul_of_pos_left hrs B.hp.pos
        omega
      have hjr : j < r := by have := B.pq; have := B.qr; omega
      rw [if_pos hj, psi_pqr_lt_r B.hp B.hq B.hr B.pq B.qr hjr]
      have hb := b_small B.hp B.hq B.pq hjp
      rw [b] at hb
      rw [hb]
      rcases Nat.lt_or_ge j 1 with h0 | h1
      · have : j = 0 := by omega
        subst this
        simp
      · rcases Nat.lt_or_ge j 2 with h1' | h2
        · have : j = 1 := by omega
          subst this
          rw [mul_one] at hj
          simp [hj]
        · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          simp
    · have hj0 : j ≠ 0 := by rintro rfl; simp at hj
      rw [if_neg hj, if_neg hj0]
      by_cases hj1 : j = 1
      · subst hj1
        rw [mul_one] at hj
        simp [hj]
      · rw [if_neg hj1, add_zero]
  rw [sum_congr rfl hterm, sum_add_distrib, sum_ite_eq', sum_ite_eq', if_pos (mem_range.2 (by omega))]
  by_cases hsm : s ≤ m
  · rw [if_pos (mem_range.2 (by have := B.hs.pos; omega))]
  · rw [if_neg hsm]
    simp

/-- `Φ_pqr · Φ_pq = Φ_pq(X^r)`, read at one coefficient. -/
lemma conv3 (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hlt : p < q) (hqr : q < r) (z : ℕ) :
    ∑ n ∈ range (z + 1), (cyclotomic (p * q * r) ℤ).coeff n * b p q (z - n)
      = if r ∣ z then b p q (z / r) else 0 := by
  have h := congrArg (fun f => f.coeff z)
    (cyclotomic_expand_eq_cyclotomic_mul hr (r_ndvd hp hq hr hlt hqr) ℤ)
  beta_reduce at h
  rw [coeff_expand hr.pos, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ
    (fun x y => (cyclotomic (p * q * r) ℤ).coeff x * (cyclotomic (p * q) ℤ).coeff y)] at h
  exact h.symm

/-- The coefficients of `1 - X^r` (below `p r`). -/
def E3 (r z : ℕ) : ℤ := if z = 0 then 1 else if z = r then -1 else 0

/-- The coefficients of `(1 - X^r)(1 - X^s)`. -/
def e (r s x : ℕ) : ℤ := E3 r x - (if s ≤ x then E3 r (x - s) else 0)

lemma conv3_low (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hlt : p < q) (hqr : q < r)
    {z : ℕ} (hz : z < p * r) :
    ∑ n ∈ range (z + 1), (cyclotomic (p * q * r) ℤ).coeff n * b p q (z - n) = E3 r z := by
  rw [conv3 hp hq hr hlt hqr, E3]
  by_cases hd : r ∣ z
  · obtain ⟨k, rfl⟩ := hd
    have hkp : k < p := by
      by_contra hc
      have : p * r ≤ r * k := by rw [mul_comm p r]; exact Nat.mul_le_mul_left r (by omega)
      omega
    rw [if_pos (Dvd.intro k rfl), Nat.mul_div_cancel_left k hr.pos, b_small hp hq hlt hkp]
    have hr0 := hr.pos
    by_cases hk0 : k = 0
    · subst hk0; simp
    · by_cases hk1 : k = 1
      · subst hk1
        rw [if_neg (by omega), if_pos rfl, if_neg (by omega), if_pos (mul_one r)]
      · have h2 : r * 2 ≤ r * k := Nat.mul_le_mul_left r (by omega)
        rw [if_neg hk0, if_neg hk1, if_neg (by omega), if_neg (by omega)]
  · rw [if_neg hd, if_neg (fun h : z = 0 => hd (h ▸ dvd_zero r)),
      if_neg (fun h : z = r => hd (h ▸ dvd_refl r))]

/-- Below `p r`, `ψ_pqrs · Φ_pq = -(1 - X^r)(1 - X^s)`. -/
lemma conv_low (B : Base p q r s) {x : ℕ} (hx : x < p * r) :
    ∑ n ∈ range (x + 1), (psi (p * q * r * s)).coeff n * b p q (x - n) = - e r s x := by
  have hterm : ∀ n ∈ range (x + 1), (psi (p * q * r * s)).coeff n * b p q (x - n)
      = - ((cyclotomic (p * q * r) ℤ).coeff n * b p q (x - n))
        + (if s ≤ n then (cyclotomic (p * q * r) ℤ).coeff (n - s) * b p q (x - n) else 0) := by
    intro n hn
    rw [mem_range] at hn
    rw [psiM_low B (by omega : n < p * r)]
    split_ifs <;> ring
  rw [sum_congr rfl hterm, sum_add_distrib, sum_neg_distrib,
    conv3_low B.hp B.hq B.hr B.pq B.qr hx, e]
  by_cases hsx : s ≤ x
  · rw [if_pos hsx, ← sum_range_add_sum_Ico _ (show s ≤ x + 1 by omega),
      sum_eq_zero (s := range s) (fun n hn => by
        rw [mem_range] at hn; rw [if_neg (by omega)]), zero_add, sum_Ico_eq_sum_range,
      show x + 1 - s = x - s + 1 by omega,
      ← conv3_low B.hp B.hq B.hr B.pq B.qr (by omega : x - s < p * r)]
    rw [neg_sub, sub_eq_neg_add]
    congr 1
    refine sum_congr rfl fun k hk => ?_
    rw [mem_range] at hk
    rw [if_pos (by omega), show s + k - s = k by omega, show x - (s + k) = x - s - k by omega]
  · rw [if_neg hsx, sum_eq_zero (fun n hn => by
      rw [mem_range] at hn; rw [if_neg (by omega)])]
    ring

/-! ### Tails -/

/-- The tail sum `W_z(d) = ∑_{d ≤ j ≤ z} b_j c_{z - j}`. -/
noncomputable def Wt (p q z d : ℕ) : ℤ := ∑ j ∈ Ico d (z + 1), b p q j * cz p q (z - j)

lemma sum_Ico_shift_guard (F : ℕ → ℤ) {d : ℕ} (hd : 1 ≤ d) (x r : ℕ) :
    ∑ j ∈ Ico d (x + 1), (if j + r ≤ x then F j else 0) = ∑ j ∈ Ico d (x - r + 1), F j := by
  rw [← sum_filter]
  congr 1
  ext j
  simp only [mem_filter, mem_Ico]
  omega

lemma tail3 (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hlt : p < q) (hqr : q < r)
    {z d : ℕ} (hd : 1 ≤ d) (hz : z ≤ p * r) :
    ∑ j ∈ Ico d (z + 1), b p q j * (cyclotomic (p * q * r) ℤ).coeff (z - j)
      = Wt p q z d - Wt p q (z - r) d := by
  have h := sum_Ico_shift_guard (fun j => b p q j * cz p q (z - r - j)) hd z r
  rw [Wt, Wt, ← h, ← sum_sub_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_Ico] at hj
  rw [apqr_low hp hq hr hlt hqr (by omega : z - j < p * r)]
  by_cases hjr : j + r ≤ z
  · rw [if_pos hjr, if_pos (by omega), show z - j - r = z - r - j by omega]
    ring
  · rw [if_neg hjr, if_neg (by omega)]
    ring

/-- The four tails at a remaining degree `x`. -/
noncomputable def T (p q r s x d : ℕ) : ℤ :=
  Wt p q x d - Wt p q (x - r) d - Wt p q (x - s) d + Wt p q (x - r - s) d

/-- A prefix of `ψ_pqrs` against `Φ_pq`, at a degree above the prefix. -/
lemma prefix_tail (B : Base p q r s) {c x : ℕ} (hc0 : 0 < c) (hcx : c ≤ x) (hx : x ≤ p * r) :
    ∑ n ∈ range c, (psi (p * q * r * s)).coeff n * b p q (x - n)
      = - T p q r s x (x + 1 - c) := by
  have hd : 1 ≤ x + 1 - c := by omega
  have h1 : ∑ n ∈ range c, (psi (p * q * r * s)).coeff n * b p q (x - n)
      = ∑ j ∈ Ico (x + 1 - c) (x + 1), b p q j * (psi (p * q * r * s)).coeff (x - j) := by
    rw [sum_Ico_eq_sum_range, show x + 1 - (x + 1 - c) = c by omega, ← sum_range_reflect]
    refine sum_congr rfl fun k hk => ?_
    rw [mem_range] at hk
    rw [show x - (c - 1 - k) = x + 1 - c + k by omega,
      show x - (x + 1 - c + k) = c - 1 - k by omega]
    ring
  have hterm : ∀ j ∈ Ico (x + 1 - c) (x + 1), b p q j * (psi (p * q * r * s)).coeff (x - j)
      = - (b p q j * (cyclotomic (p * q * r) ℤ).coeff (x - j))
        + (if j + s ≤ x then b p q j * (cyclotomic (p * q * r) ℤ).coeff (x - s - j) else 0) := by
    intro j hj
    rw [mem_Ico] at hj
    rw [psiM_low B (by omega : x - j < p * r)]
    by_cases hjs : j + s ≤ x
    · rw [if_pos hjs, if_pos (by omega), show x - j - s = x - s - j by omega]
      ring
    · rw [if_neg hjs, if_neg (by omega)]
      ring
  rw [h1, sum_congr rfl hterm, sum_add_distrib, sum_neg_distrib,
    tail3 B.hp B.hq B.hr B.pq B.qr hd hx,
    sum_Ico_shift_guard (fun j => b p q j * (cyclotomic (p * q * r) ℤ).coeff (x - s - j)) hd x s,
    tail3 B.hp B.hq B.hr B.pq B.qr hd (by omega : x - s ≤ p * r), T,
    show x - s - r = x - r - s by omega]
  ring

/-! ### The prefix coefficients -/

/-- The contribution of one center, at remaining degree `x`, to the prefix `i`. -/
noncomputable def G (p q r s i x : ℕ) : ℤ :=
  if x ≤ i then e r s x else T p q r s x (x - i)

/-- `U_i(y) = [X^y] Φ_pqrs · J_{≤ i}` for `y ≤ p r`, with `J = (1 - X^{pqrs})/Φ_pqrs`. -/
noncomputable def U (p q r s i y : ℕ) : ℤ :=
  ∑ α ∈ range p, ∑ β ∈ range p,
    if α * r + β * s ≤ y then G p q r s i (y - (α * r + β * s)) else 0

/-- **The short sums of the base `pqrs` that end at or below `p r`.** -/
theorem short_eq (B : Base p q r s) {k c : ℕ} (hc0 : 0 < c) (hy : k + c ≤ p * r) :
    ∑ n ∈ range c, (psi (p * q * r * s)).coeff n
        * (cyclotomic (p * q * r * s) ℤ).coeff (k + c - n)
      = - U p q r s (c - 1) (k + c) := by
  have hterm : ∀ n ∈ range c, (psi (p * q * r * s)).coeff n
        * (cyclotomic (p * q * r * s) ℤ).coeff (k + c - n)
      = ∑ α ∈ range p, ∑ β ∈ range p, (psi (p * q * r * s)).coeff n
          * (if α * r + β * s ≤ k + c - n then b p q (k + c - n - (α * r + β * s)) else 0) := by
    intro n _
    rw [coeff_low B (by omega : k + c - n ≤ p * r), mul_sum]
    refine sum_congr rfl fun α _ => ?_
    rw [mul_sum]
  rw [sum_congr rfl hterm, sum_comm, U, ← sum_neg_distrib]
  refine sum_congr rfl fun α _ => ?_
  rw [sum_comm, ← sum_neg_distrib]
  refine sum_congr rfl fun β _ => ?_
  by_cases hctr : α * r + β * s ≤ k + c
  · rw [if_pos hctr, G]
    by_cases hxc : k + c - (α * r + β * s) ≤ c - 1
    · -- the prefix covers the remaining degree
      rw [if_pos hxc, ← conv_low B (by omega : k + c - (α * r + β * s) < p * r),
        ← sum_range_add_sum_Ico _ (show k + c - (α * r + β * s) + 1 ≤ c by omega)]
      rw [sum_eq_zero (s := Ico _ _) (fun n hn => by
        rw [mem_Ico] at hn; rw [if_neg (by omega), mul_zero]), add_zero]
      refine sum_congr rfl fun n hn => ?_
      rw [mem_range] at hn
      rw [if_pos (by omega), show k + c - n - (α * r + β * s) = k + c - (α * r + β * s) - n by omega]
    · rw [if_neg hxc, show k + c - (α * r + β * s) - (c - 1) = k + c - (α * r + β * s) + 1 - c by omega,
        ← prefix_tail B hc0 (by omega) (by omega)]
      refine sum_congr rfl fun n hn => ?_
      rw [mem_range] at hn
      rw [if_pos (by omega), show k + c - n - (α * r + β * s) = k + c - (α * r + β * s) - n by omega]
  · rw [if_neg hctr, neg_zero]
    refine sum_eq_zero fun n _ => ?_
    rw [if_neg (by omega), mul_zero]

/-! ### From a prefix coefficient to a coefficient of `Φ_pqrst` -/

lemma pr_le_deg_psi (B : Base p q r s) : p * r ≤ (psi (p * q * r * s)).natDegree := by
  have hm' := B.m'_ge
  have hne : expand ℤ s (psi (p * q * r)) ≠ 0 := fun h =>
    psi_ne_zero (by omega) ((expand_eq_zero B.hs.pos).1 h)
  rw [psi_mul_prime (by omega) B.hs B.sdiv, natDegree_mul (cyclotomic_ne_zero _ ℤ) hne,
    natDegree_expand]
  have h1 := deg_psi B.hp B.hq B.hr B.pq B.qr
  have h2 : (psi (p * q * r)).natDegree ≤ (psi (p * q * r)).natDegree * s :=
    Nat.le_mul_of_pos_right _ B.hs.pos
  omega

/-- All prefix coefficients through degree `p r` are in `{-1, 0, 1}`. -/
def PrefixFlat (p q r s : ℕ) : Prop := ∀ i y, i < y → y ≤ p * r → |U p q r s i y| ≤ 1

/-- **Prefix transfer.** For a prime `t ≡ ±1 (mod pqrs)`, a prefix coefficient of absolute
value at least `2` is a coefficient of `Φ_pqrst`. -/
theorem exists_coeff_of_U (B : Base p q r s) {t : ℕ} (ht : t.Prime)
    (ht1 : t % (p * q * r * s) = 1 ∨ t % (p * q * r * s) = p * q * r * s - 1) {i y : ℕ}
    (hiy : i < y) (hy : y ≤ p * r) (h2 : 2 ≤ |U p q r s i y|) :
    ∃ N, 2 ≤ |(cyclotomic (p * q * r * s * t) ℤ).coeff N| := by
  have hdeg := pr_le_deg_psi B
  have hlt := psi_natDegree_lt (n := p * q * r * s) (by have := B.m_ge; omega)
  refine exists_of_sum B.m_ge ht (Transfer.t_ndvd B ht ht1) ht1 (y - i - 1) (i + 1) (by omega)
    (by omega) (by omega) (short_eq B (k := y - i - 1) (c := i + 1) (by omega) (by omega)) ?_
  rw [abs_neg, show y - i - 1 + (i + 1) = y by omega, show i + 1 - 1 = i by omega]
  exact h2

/-- A flat `Φ_pqrst` with `t ≡ ±1 (mod pqrs)` has flat prefixes. -/
theorem prefixFlat_of_flat (B : Base p q r s) {t : ℕ} (ht : t.Prime)
    (ht1 : t % (p * q * r * s) = 1 ∨ t % (p * q * r * s) = p * q * r * s - 1)
    (hflat : ∀ N, |(cyclotomic (p * q * r * s * t) ℤ).coeff N| ≤ 1) : PrefixFlat p q r s := by
  intro i y hiy hy
  by_contra hc
  obtain ⟨N, hN⟩ := exists_coeff_of_U B ht ht1 hiy hy (by omega)
  have := hflat N
  omega

end Quinary.SmallFour
