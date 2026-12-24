import Math.NumberTheory.Cyclotomic.Quinary.SmallFourFinal

/-!
# Five primes, `t ≡ ±1 (mod pqrs)`, `p = 3`, `s < 3 r`: never flat

`SmallFourFinal` needs `p ≥ 5` in two places. For `p = 3` there is a shorter route, which
uses neither the nearby pairs nor the three translates.

Assume flat prefixes and `s < 3 r`. By `exists_A`, `s < 2 r` and `3 ∣ x`, `x = 2 r - s`.

* At degree `r`: `U_{r-d}(r) = 1 + W_r(d)` (`U_at_r`), so `W_r ≤ 0`.
* At degree `2 r`: `U_{x-d}(2 r) = 1 + W_x(d) + W_r(s - r + d)` (`U_at_two_r`). The sum over
  `d` of `W_x(d)` is `λ(x)`, and the shifted tail of `W_r` sums to at least `λ(r) = -1`.
  So `λ(x) ≤ 1`, and since `3 ∣ x` this forces `3 q ∣ x` (`q_dvd_of_three`).
* At degree `3 r`: the monotonicity inequality `mono` at the center `0` reads
  `0 ≤ λ(3 r) - λ(2 r) - λ(x + r) + λ(x) = 6 - 2 q`, which is false.

The first two steps hold for every `p ≥ 3` when `s < 2 r`.
-/

open Polynomial Finset

namespace Quinary.SmallFour

open ElderSix

variable {p q r s : ℕ}

/-- The prefix coefficients at degree `r`. -/
theorem U_at_r (B : Base p q r s) {d : ℕ} (hd1 : 1 ≤ d) (hdr : d ≤ r) :
    U p q r s (r - d) r = 1 + Wt p q r d := by
  have hp3 := B.p3
  have hrs := B.rs
  have hr0 := B.hr.pos
  have hs0 := B.hs.pos
  rw [U_two B (a0 := 0) (b0 := 0) (a1 := 1) (b1 := 0) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)]
  · rw [show r - (0 * r + 0 * s) = r by omega, show r - (1 * r + 0 * s) = 0 by omega,
      G_zero hs0, G_mid (by omega), show r - (r - d) = d by omega, T, Nat.sub_self,
      show r - s = 0 by omega, Nat.zero_sub, Wt_of_lt (z := 0) (by omega)]
    ring
  · intro α β hα hβ n0 n1
    left
    rcases Nat.eq_zero_or_pos β with rfl | hβ0
    · have h2 : 2 * r ≤ α * r := Nat.mul_le_mul_right r (by omega)
      omega
    · have h2 : s ≤ β * s := Nat.le_mul_of_pos_left s hβ0
      omega

/-- With flat prefixes, `W_r ≤ 0`. -/
theorem Wt_r_nonpos (B : Base p q r s) (hPF : PrefixFlat p q r s) {d : ℕ} (hd1 : 1 ≤ d) :
    Wt p q r d ≤ 0 := by
  by_cases hdr : d ≤ r
  · have h := U_at_r B hd1 hdr
    have h2 := hPF (r - d) r (by have := B.hr.pos; omega)
      (Nat.le_mul_of_pos_left r B.hp.pos)
    rw [h, abs_le] at h2
    linarith [h2.2]
  · rw [Wt_of_lt (by omega)]

/-- A shifted tail of `W_r` sums to at least `λ(r) = -1`. -/
lemma shifted_tail_ge (B : Base p q r s) (hPF : PrefixFlat p q r s) (D : ℕ) :
    -1 ≤ ∑ d ∈ Ico 1 ((p - 1) * (q - 1) + 1), Wt p q r (D + d) := by
  have hlt := B.pq
  have hqr := B.qr
  have hpr : ¬ p ∣ r := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq B.hp B.hr).1 h; omega
  have hqr' : ¬ q ∣ r := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq B.hq B.hr).1 h; omega
  have htot : ∑ d ∈ Ico 1 ((p - 1) * (q - 1) + 1), Wt p q r d = -1 := by
    rw [sum_Wt' B.hp B.hq hlt.ne, Lam_unit hpr hqr']
  have hzero : ∑ d ∈ Ico ((p - 1) * (q - 1) + 1) (D + (p - 1) * (q - 1) + 1), Wt p q r d = 0 := by
    refine sum_eq_zero fun d hd => ?_
    rw [mem_Ico] at hd
    exact Wt_of_gt B.hp B.hq hlt.ne (by omega)
  have hhead : ∑ d ∈ Ico 1 (D + 1), Wt p q r d ≤ 0 := by
    refine sum_nonpos fun d hd => ?_
    rw [mem_Ico] at hd
    exact Wt_r_nonpos B hPF hd.1
  have h1 := sum_Ico_consecutive (fun d => Wt p q r d)
    (by omega : 1 ≤ (p - 1) * (q - 1) + 1)
    (by omega : (p - 1) * (q - 1) + 1 ≤ D + (p - 1) * (q - 1) + 1)
  have h2 := sum_Ico_consecutive (fun d => Wt p q r d) (by omega : 1 ≤ D + 1)
    (by omega : D + 1 ≤ D + (p - 1) * (q - 1) + 1)
  have h3 := sum_Ico_add (fun d => Wt p q r d) 1 ((p - 1) * (q - 1) + 1) D
  rw [h3, show 1 + D = D + 1 by omega,
    show (p - 1) * (q - 1) + 1 + D = D + (p - 1) * (q - 1) + 1 by omega]
  linarith

/-- The prefix coefficients at degree `2 r`, for `s < 2 r`. -/
theorem U_at_two_r (B : Base p q r s) (hrg : (p - 1) * (q - 1) < r) {x d : ℕ}
    (hx : x + s = 2 * r) (hd1 : 1 ≤ d) (hdx : d ≤ x) :
    U p q r s (x - d) (2 * r) = 1 + Wt p q x d + Wt p q r (s - r + d) := by
  have hp3 := B.p3
  have hrs := B.rs
  have hr0 := B.hr.pos
  have hs0 := B.hs.pos
  have hG1 : G p q r s (x - d) r = Wt p q r (s - r + d) := by
    rw [G_mid (by omega), T, show r - (x - d) = s - r + d by omega, Nat.sub_self,
      show r - s = 0 by omega, Nat.zero_sub, Wt_of_lt (z := 0) (by omega)]
    ring
  have hG2 : G p q r s (x - d) x = Wt p q x d := by
    rw [G_mid (by omega), T, show x - (x - d) = d by omega, show x - r = 0 by omega,
      Nat.zero_sub, show x - s = 0 by omega, Wt_of_lt (z := 0) (by omega)]
    ring
  rw [U_three B (a0 := 1) (b0 := 0) (a1 := 0) (b1 := 1) (a2 := 2) (b2 := 0) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)]
  · rw [show 2 * r - (1 * r + 0 * s) = r by omega, show 2 * r - (0 * r + 1 * s) = x by omega,
      show 2 * r - (2 * r + 0 * s) = 0 by omega, hG1, hG2, G_zero hs0]
    ring
  · intro α β hα hβ n0 n1 n2
    rcases Nat.eq_zero_or_pos β with rfl | hβ0
    · rcases Nat.eq_zero_or_pos α with rfl | hα0
      · right
        omega
      · left
        have h2 : 3 * r ≤ α * r := Nat.mul_le_mul_right r (by omega)
        omega
    · left
      rcases Nat.eq_zero_or_pos α with rfl | hα0
      · have h2 : 2 * s ≤ β * s := Nat.mul_le_mul_right s (by omega)
        omega
      · have h2 : s ≤ β * s := Nat.le_mul_of_pos_left s hβ0
        have h3 : r ≤ α * r := Nat.le_mul_of_pos_left r hα0
        omega

/-- **Degree `2 r`.** With flat prefixes and `s < 2 r`, the integer `x = 2 r - s` satisfies
`λ(x) ≤ 1`. -/
theorem Lam_two_r_le (B : Base p q r s) (hPF : PrefixFlat p q r s) {x : ℕ}
    (hx : x + s = 2 * r) : Lam p q x ≤ 1 := by
  have hp3 := B.p3
  have hrs := B.rs
  have hrg := g_lt_r B hPF
  have h2r : 2 * r ≤ p * r := Nat.mul_le_mul_right r (by omega)
  have key : ∀ d, 1 ≤ d → Wt p q x d + Wt p q r (s - r + d) ≤ 0 := by
    intro d hd1
    by_cases hdx : d ≤ x
    · have h := U_at_two_r B hrg hx hd1 hdx
      have h2 := hPF (x - d) (2 * r) (by omega) h2r
      rw [h, abs_le] at h2
      linarith [h2.2]
    · rw [Wt_of_lt (by omega), Wt_of_lt (by omega)]
      norm_num
  have hsum : ∑ d ∈ Ico 1 ((p - 1) * (q - 1) + 1), (Wt p q x d + Wt p q r (s - r + d)) ≤ 0 := by
    refine sum_nonpos fun d hd => ?_
    rw [mem_Ico] at hd
    exact key d hd.1
  rw [sum_add_distrib, sum_Wt' B.hp B.hq B.pq.ne] at hsum
  have h := shifted_tail_ge B hPF (s - r)
  linarith

/-- With flat prefixes, `s < 2 r` and `p ∣ 2 r - s`, also `q ∣ 2 r - s`. -/
theorem q_dvd_of_two_r (B : Base p q r s) (hPF : PrefixFlat p q r s) {x : ℕ}
    (hx : x + s = 2 * r) (hx0 : 0 < x) (hpx : p ∣ x) : q ∣ x := by
  by_contra hqx
  have h1 := Lam_two_r_le B hPF hx
  rw [Lam_p hx0 hpx hqx] at h1
  have hp3 : (3 : ℤ) ≤ p := by exact_mod_cast B.p3
  linarith

/-- **The contradiction for `p = 3`.** -/
theorem three_contra (B : Base p q r s) (hPF : PrefixFlat p q r s) (hp : p = 3)
    (hsp : s < p * r) : False := by
  obtain ⟨A, hA2, hAp, hAr, hAd⟩ := exists_A B hPF hsp
  subst hp
  have hA : A = 2 := by omega
  subst hA
  have hlt := B.pq
  have hqr := B.qr
  have hrs := B.rs
  have hr0 := B.hr.pos
  have hrg := g_lt_r B hPF
  obtain ⟨x, hx⟩ : ∃ x, x + s = 2 * r := ⟨2 * r - s, by omega⟩
  rw [show 2 * r - s = x by omega] at hAd
  have hx0 : 0 < x := by omega
  have hqx := q_dvd_of_two_r B hPF hx hx0 hAd
  have hpr : ¬ 3 ∣ r := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq B.hp B.hr).1 h; omega
  have hqr' : ¬ q ∣ r := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq B.hq B.hr).1 h; omega
  have hq3 : ¬ q ∣ 3 := fun h => by
    have := Nat.le_of_dvd (by omega) h; omega
  have hq2 : ¬ q ∣ 2 := fun h => by
    have := Nat.le_of_dvd (by omega) h; omega
  have h32 : ¬ 3 ∣ 2 := by omega
  -- the inequality at the center `0`, remaining degree `3 r`
  have M := mono B hPF (α0 := 0) (β0 := 0) (x := 3 * r) (by omega) (by omega) (by omega)
    (by omega) (fun α β _ _ hne => by
      right; left
      rcases Nat.eq_zero_or_pos α with rfl | hα0
      · have hβ0 : 0 < β := by omega
        have h2 : s ≤ β * s := Nat.le_mul_of_pos_left s hβ0
        omega
      · have h3 : r ≤ α * r := Nat.le_mul_of_pos_left r hα0
        omega)
  rw [show 3 * r - r = 2 * r by omega, show 3 * r - s = x + r by omega,
    show 2 * r - s = x by omega] at M
  have L1 : Lam 3 q (3 * r) = 2 := by
    rw [Lam_p (by omega) (Dvd.intro r rfl) (fun h => by
      rcases (Nat.Prime.dvd_mul B.hq).1 h with h | h
      · exact hq3 h
      · exact hqr' h)]
    norm_num
  have L2 : Lam 3 q (2 * r) = -1 := by
    refine Lam_unit (fun h => ?_) (fun h => ?_)
    · rcases (Nat.Prime.dvd_mul B.hp).1 h with h | h
      · exact h32 h
      · exact hpr h
    · rcases (Nat.Prime.dvd_mul B.hq).1 h with h | h
      · exact hq2 h
      · exact hqr' h
  have L3 : Lam 3 q (x + r) = -1 := Lam_unit (ndvd_add hAd hpr) (ndvd_add hqx hqr')
  have L4 := Lam_pq B.hp B.hq hlt.ne hx0 hAd hqx
  rw [L1, L2, L3, L4] at M
  have hq5 : (3 : ℤ) < q := by exact_mod_cast hlt
  push_cast at M
  linarith

/-- **Five primes, `t ≡ ±1 (mod pqrs)`, `s < p r`, every `p ≥ 3`.** For primes
`3 ≤ p < q < r < s < p r` and a prime `t ≡ ±1 (mod pqrs)`, the polynomial `Φ_pqrst` has a
coefficient of absolute value at least `2`. -/
theorem exists_coeff_two_of_lt' (B : Base p q r s) (hsp : s < p * r) {t : ℕ} (ht : t.Prime)
    (ht1 : t % (p * q * r * s) = 1 ∨ t % (p * q * r * s) = p * q * r * s - 1) :
    ∃ N, 2 ≤ |(cyclotomic (p * q * r * s * t) ℤ).coeff N| := by
  rcases Nat.lt_or_ge p 5 with h5 | h5
  · have hp3 : p = 3 := by
      have h3 := B.p3
      rcases Nat.lt_or_ge p 4 with h4 | h4
      · omega
      · have hp4 : p = 4 := by omega
        have := B.hp
        rw [hp4] at this
        exact absurd this (by norm_num)
    by_contra hc
    push Not at hc
    have hPF := prefixFlat_of_flat B ht ht1 (fun N => by have := hc N; omega)
    exact three_contra B hPF hp3 hsp
  · exact exists_coeff_two_of_lt B h5 hsp ht ht1

/-- **Five primes, `t ≡ ±1 (mod pqrs)`, every `p ≥ 3`: what is proved.** The polynomial
`Φ_pqrst` has a coefficient of absolute value at least `2` whenever `s < p r`, and also
whenever `r ≢ ±1 (mod pq)`. -/
theorem exists_coeff_two_of_lt_or' (B : Base p q r s) {t : ℕ} (ht : t.Prime)
    (ht1 : t % (p * q * r * s) = 1 ∨ t % (p * q * r * s) = p * q * r * s - 1)
    (h : s < p * r ∨ (r % (p * q) ≠ 1 ∧ r % (p * q) ≠ p * q - 1)) :
    ∃ N, 2 ≤ |(cyclotomic (p * q * r * s * t) ℤ).coeff N| := by
  rcases Nat.lt_or_ge s (p * r) with hs | hs
  · exact exists_coeff_two_of_lt' B hs ht ht1
  · rcases h with h | ⟨h1, h2⟩
    · omega
    · have hne : s ≠ p * r := by
        intro he
        rcases (Nat.dvd_prime B.hs).1 (Dvd.intro_left p he.symm) with h3 | h3
        · have := B.hr.two_le
          omega
        · have := B.rs
          omega
      exact Transfer.exists_coeff_two_of_gt B ht ht1 (by omega) h1 h2

end Quinary.SmallFour
