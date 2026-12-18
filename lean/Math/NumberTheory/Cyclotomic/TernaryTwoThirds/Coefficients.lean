import Mathlib

/-! # Coefficients of ternary cyclotomic polynomials

Bricks B1–B7: product identities, Lam–Leung, the ternary coefficient formula, Bzdęga's bound,
the Zhao–Zhang χ form, the Dirichlet reduction to the chain case, and Lemmas 3.2, 3.3, 3.8.
-/

open Polynomial Finset


/-- Divisors of a product of two distinct primes. -/
lemma dt_divisors_mul_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    (p * q).divisors = {1, p, q, p * q} := by
  rw [Nat.divisors_mul, hp.divisors, hq.divisors]
  ext x
  simp only [Finset.mem_mul, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp
  · rintro (h | h | h | h) <;> subst h
    · exact ⟨1, Or.inl rfl, 1, Or.inl rfl, by simp⟩
    · exact ⟨x, Or.inr rfl, 1, Or.inl rfl, by simp⟩
    · exact ⟨1, Or.inl rfl, x, Or.inr rfl, by simp⟩
    · exact ⟨p, Or.inr rfl, q, Or.inr rfl, rfl⟩

/-- Φ_pq · (X^p − 1)(X^q − 1) = (X^pq − 1)(X − 1). -/
lemma dt_cyclotomic_pq_mul {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (R : Type*)
    [CommRing R] :
    cyclotomic (p * q) R * ((X ^ p - 1) * (X ^ q - 1)) = (X ^ (p * q) - 1) * (X - 1) := by
  have h1p : (1 : ℕ) ≠ p := hp.one_lt.ne
  have h1q : (1 : ℕ) ≠ q := hq.one_lt.ne
  have hp2 : p ≠ p * q := by
    intro h; have := hq.one_lt; nlinarith [hp.pos, Nat.eq_of_mul_eq_mul_left hp.pos (h.symm.trans (mul_one p).symm)]
  have hq2 : q ≠ p * q := by
    intro h; have := hp.one_lt
    have : q * 1 = q * p := by rw [mul_one, mul_comm]; exact h
    have := Nat.eq_of_mul_eq_mul_left hq.pos this; omega
  have h1pq : (1 : ℕ) ≠ p * q := by
    have := Nat.mul_le_mul hp.two_le hq.two_le; omega
  have hpqn : 0 < p * q := Nat.mul_pos hp.pos hq.pos
  have e1 : (X : R[X]) ^ (p * q) - 1
      = cyclotomic 1 R * (cyclotomic p R * (cyclotomic q R * cyclotomic (p * q) R)) := by
    rw [← prod_cyclotomic_eq_X_pow_sub_one hpqn, dt_divisors_mul_primes hp hq hpq,
      Finset.prod_insert (by simp [h1p, h1q, h1pq]),
      Finset.prod_insert (by simp [hpq, hp2]),
      Finset.prod_insert (by simp [hq2]), Finset.prod_singleton]
  have e2 : (X : R[X]) ^ p - 1 = cyclotomic 1 R * cyclotomic p R := by
    rw [← prod_cyclotomic_eq_X_pow_sub_one hp.pos, hp.divisors,
      Finset.prod_insert (by simp [h1p]), Finset.prod_singleton]
  have e3 : (X : R[X]) ^ q - 1 = cyclotomic 1 R * cyclotomic q R := by
    rw [← prod_cyclotomic_eq_X_pow_sub_one hq.pos, hq.divisors,
      Finset.prod_insert (by simp [h1q]), Finset.prod_singleton]
  rw [e1, e2, e3, cyclotomic_one]
  ring

/-- Brick 1: Φ_pqr · (X^pq − 1)(X − 1) = Φ_pq(X^r) · (X^p − 1)(X^q − 1). -/
theorem dt_cyclotomic_pqr_identity {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hrp : r ≠ p) (hrq : r ≠ q) (R : Type*) [CommRing R] :
    cyclotomic (p * q * r) R * ((X ^ (p * q) - 1) * (X - 1))
      = expand R r (cyclotomic (p * q) R) * ((X ^ p - 1) * (X ^ q - 1)) := by
  have hndvd : ¬ r ∣ p * q := by
    intro h
    rcases (Nat.Prime.dvd_mul hr).1 h with h | h
    · exact hrp ((Nat.prime_dvd_prime_iff_eq hr hp).1 h)
    · exact hrq ((Nat.prime_dvd_prime_iff_eq hr hq).1 h)
  rw [cyclotomic_expand_eq_cyclotomic_mul hr hndvd R, mul_assoc (cyclotomic (p * q * r) R),
    dt_cyclotomic_pq_mul hp hq hpq R]

/-- the second difference operator for (X^n − 1)(X − 1) acting on ℤ → ℤ. -/
def dtΔ (n : ℕ) (f : ℤ → ℤ) (t : ℤ) : ℤ := f t - f (t - 1) - f (t - n) + f (t - n - 1)

/-- uniqueness: functions vanishing on negatives are determined by dtΔ. -/
lemma dt_delta_unique {n : ℕ} (hn : 1 ≤ n) {f g : ℤ → ℤ} (hf : ∀ t < 0, f t = 0)
    (hg : ∀ t < 0, g t = 0) (h : ∀ t, dtΔ n f t = dtΔ n g t) : ∀ t, f t = g t := by
  intro t
  rcases lt_or_ge t 0 with ht | ht
  · rw [hf t ht, hg t ht]
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le ht
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      have key : ∀ s : ℤ, s < k → f s = g s := by
        intro s hs
        rcases lt_or_ge s 0 with h0 | h0
        · rw [hf s h0, hg s h0]
        · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le h0
          exact ih j (by exact_mod_cast hs) (by positivity)
      have := h k
      unfold dtΔ at this
      have e1 := key ((k : ℤ) - 1) (by omega)
      have e2 := key ((k : ℤ) - n) (by omega)
      have e3 := key ((k : ℤ) - n - 1) (by omega)
      linarith

/-- N(t) = ⌊t/n⌋ + 1 for t ≥ 0, else 0: the coefficients of 1/((1−X)(1−X^n)). -/
def dtN (n : ℕ) (t : ℤ) : ℤ := if t < 0 then 0 else t / n + 1

lemma dt_N_delta {n : ℕ} (hn : 1 ≤ n) (t : ℤ) :
    dtΔ n (dtN n) t = if t = 0 then 1 else 0 := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  unfold dtΔ dtN
  rcases lt_trichotomy t 0 with ht | ht | ht
  · simp [ht, show t - 1 < 0 by omega, show t - n < 0 by omega, show t - n - 1 < 0 by omega,
      ht.ne]
  · subst ht
    simp [show -(n:ℤ) < 1 by omega]
    omega
  · rw [if_neg (ne_of_gt ht)]
    rcases lt_or_ge t n with h1 | h1
    · have a1 : t / n = 0 := Int.ediv_eq_zero_of_lt (by omega) h1
      have a2 : (t - 1) / n = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
      simp [show ¬ t < 0 by omega, show ¬ t - 1 < 0 by omega, show t - n < 0 by omega,
        show t - n - 1 < 0 by omega, a1, a2]
    · rcases eq_or_lt_of_le h1 with h2 | h2
      · subst h2
        have a1 : ((n : ℤ) - 1) / n = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
        simp [show ¬ (n : ℤ) < 0 by omega, show ¬ (n : ℤ) - 1 < 0 by omega,
          show (n : ℤ) - n - 1 < 0 by omega, a1, Int.ediv_self hn'.ne']
      · have b1 : (t - n) / n = t / n - 1 := by
          rw [show t - n = t + n * (-1) by ring, Int.add_mul_ediv_left _ _ hn'.ne']; ring
        have b2 : (t - n - 1) / n = (t - 1) / n - 1 := by
          rw [show t - n - 1 = (t - 1) + n * (-1) by ring, Int.add_mul_ediv_left _ _ hn'.ne']; ring
        simp [show ¬ t < 0 by omega, show ¬ t - 1 < 0 by omega, show ¬ t - n < 0 by omega,
          show ¬ t - n - 1 < 0 by omega, b1, b2]

/-- coefficients of an integer polynomial as a function on ℤ, zero on negatives. -/
def dtcz (P : ℤ[X]) (t : ℤ) : ℤ := if t < 0 then 0 else P.coeff t.toNat

lemma dtcz_neg (P : ℤ[X]) {t : ℤ} (ht : t < 0) : dtcz P t = 0 := by simp [dtcz, ht]

lemma dtcz_add (P Q : ℤ[X]) (t : ℤ) : dtcz (P + Q) t = dtcz P t + dtcz Q t := by
  unfold dtcz; split_ifs <;> simp

lemma dtcz_sub (P Q : ℤ[X]) (t : ℤ) : dtcz (P - Q) t = dtcz P t - dtcz Q t := by
  unfold dtcz; split_ifs <;> simp

lemma dtcz_C_mul (c : ℤ) (P : ℤ[X]) (t : ℤ) : dtcz (C c * P) t = c * dtcz P t := by
  unfold dtcz; split_ifs <;> simp

lemma dtcz_sum (s : Finset ℕ) (P : ℕ → ℤ[X]) (t : ℤ) :
    dtcz (∑ m ∈ s, P m) t = ∑ m ∈ s, dtcz (P m) t := by
  unfold dtcz; split_ifs <;> simp

lemma dtcz_mul_X_pow (P : ℤ[X]) (k : ℕ) (t : ℤ) : dtcz (P * X ^ k) t = dtcz P (t - k) := by
  unfold dtcz
  rw [coeff_mul_X_pow']
  by_cases h1 : t < 0
  · simp [h1, show t - k < 0 by omega]
  · by_cases h2 : t - k < 0
    · simp [h1, h2, show ¬ k ≤ t.toNat by omega]
    · simp [h1, h2, show k ≤ t.toNat by omega, show (t - k).toNat = t.toNat - k by omega]

lemma dtcz_one (t : ℤ) : dtcz 1 t = if t = 0 then 1 else 0 := by
  unfold dtcz
  by_cases h1 : t < 0
  · simp [h1, show t ≠ 0 by omega]
  · by_cases h2 : t = 0
    · simp [h2]
    · simp [h1, h2, coeff_one, show t.toNat ≠ 0 by omega]

lemma dtcz_delta (G : ℤ[X]) (n : ℕ) (t : ℤ) :
    dtΔ n (dtcz G) t = dtcz (G * ((X ^ n - 1) * (X - 1))) t := by
  have e : G * ((X ^ n - 1) * (X - 1)) = G * X ^ (n + 1) - G * X ^ n - G * X ^ 1 + G := by ring
  rw [e, dtcz_add, dtcz_sub, dtcz_sub, dtcz_mul_X_pow, dtcz_mul_X_pow, dtcz_mul_X_pow]
  unfold dtΔ
  push_cast
  ring_nf

lemma dtcz_V (p q : ℕ) (t : ℤ) :
    dtcz ((X ^ p - 1) * (X ^ q - 1)) t
      = (if t - p - q = 0 then 1 else 0) - (if t - p = 0 then 1 else 0)
        - (if t - q = 0 then 1 else 0) + (if t = 0 then 1 else 0) := by
  have e : ((X : ℤ[X]) ^ p - 1) * (X ^ q - 1) = 1 * X ^ q * X ^ p - 1 * X ^ p - 1 * X ^ q + 1 := by ring
  rw [e, dtcz_add, dtcz_sub, dtcz_sub, dtcz_mul_X_pow, dtcz_mul_X_pow, dtcz_mul_X_pow,
    dtcz_mul_X_pow, dtcz_one, dtcz_one, dtcz_one, dtcz_one]

/-- dtΔ commutes with shifted linear combinations. -/
lemma dt_delta_sum (n : ℕ) (s : Finset ℕ) (c : ℕ → ℤ) (a : ℕ → ℤ) (g : ℤ → ℤ) (t : ℤ) :
    dtΔ n (fun t => ∑ m ∈ s, c m * g (t - a m)) t = ∑ m ∈ s, c m * dtΔ n g (t - a m) := by
  unfold dtΔ
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  ring_nf

/-- w(t) = N(t) − N(t−p) − N(t−q) + N(t−p−q): the coefficients of (1−X^p)(1−X^q)/((1−X)(1−X^pq)). -/
def dtw (p q : ℕ) (t : ℤ) : ℤ :=
  dtN (p * q) t - dtN (p * q) (t - p) - dtN (p * q) (t - q) + dtN (p * q) (t - p - q)

lemma dtw_neg (p q : ℕ) {t : ℤ} (ht : t < 0) : dtw p q t = 0 := by
  unfold dtw dtN
  simp [ht, show t - p < 0 by omega, show t - q < 0 by omega, show t - p - q < 0 by omega]

lemma dtw_delta {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (t : ℤ) :
    dtΔ (p * q) (dtw p q) t = dtcz ((X ^ p - 1) * (X ^ q - 1)) t := by
  have hn : 1 ≤ p * q := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have e : dtΔ (p * q) (dtw p q) t = dtΔ (p * q) (dtN (p * q)) t - dtΔ (p * q) (dtN (p * q)) (t - p)
      - dtΔ (p * q) (dtN (p * q)) (t - q) + dtΔ (p * q) (dtN (p * q)) (t - p - q) := by
    unfold dtΔ dtw; ring_nf
  rw [e, dt_N_delta hn, dt_N_delta hn, dt_N_delta hn, dt_N_delta hn, dtcz_V]
  ring

/-- Brick 3: the ternary coefficient formula.
a_pqr(k) = Σ_m a_pq(m) · w(k − m r), with w as above. -/
theorem dt_ternary_coeff {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hrp : r ≠ p) (hrq : r ≠ q) (k : ℕ) :
    (cyclotomic (p * q * r) ℤ).coeff k
      = ∑ m ∈ range ((cyclotomic (p * q) ℤ).natDegree + 1),
          (cyclotomic (p * q) ℤ).coeff m * dtw p q ((k : ℤ) - (m * r : ℕ)) := by
  set F := cyclotomic (p * q) ℤ
  set G := cyclotomic (p * q * r) ℤ
  set M := F.natDegree + 1
  have hn : 1 ≤ p * q := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hp.ne_zero hq.ne_zero)
  have hexp : expand ℤ r F = ∑ m ∈ range M, C (F.coeff m) * X ^ (m * r) := by
    conv_lhs => rw [F.as_sum_range' M (Nat.lt_succ_self _)]
    simp only [map_sum, map_mul, expand_C, map_pow, expand_X]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [expand_monomial, ← C_mul_X_pow_eq_monomial]
  have key := dt_delta_unique (n := p * q) (f := dtcz G)
    (g := fun t => ∑ m ∈ range M, F.coeff m * dtw p q (t - (m * r : ℕ))) hn
    (fun t ht => dtcz_neg G ht)
    (fun t ht => Finset.sum_eq_zero (fun m _ => by rw [dtw_neg p q (by omega), mul_zero]))
    (by
      intro t
      rw [dtcz_delta, dt_cyclotomic_pqr_identity hp hq hr hpq hrp hrq ℤ, hexp,
        dt_delta_sum, Finset.sum_mul, dtcz_sum]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      rw [dtw_delta hp.one_lt.le hq.one_lt.le, mul_assoc, dtcz_C_mul, mul_comm (X ^ (m * r)),
        dtcz_mul_X_pow])
  have := key k
  simp only [dtcz, show ¬ ((k : ℤ) < 0) by omega, ite_false, Int.toNat_natCast] at this
  exact this

/-- Bloom's polynomial identity:
Φ_pqr (X−1)(X^qr−1)(X^rp−1)(X^pq−1) = (X^pqr−1)(X^p−1)(X^q−1)(X^r−1). -/
theorem dt_bloom_identity {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hrp : r ≠ p) (hrq : r ≠ q) :
    cyclotomic (p * q * r) ℤ * ((X - 1) * (X ^ (q * r) - 1) * (X ^ (r * p) - 1) * (X ^ (p * q) - 1))
      = (X ^ (p * q * r) - 1) * (X ^ p - 1) * (X ^ q - 1) * (X ^ r - 1) := by
  have hndvd : ¬ r ∣ p * q := by
    intro h
    rcases (Nat.Prime.dvd_mul hr).1 h with h | h
    · exact hrp ((Nat.prime_dvd_prime_iff_eq hr hp).1 h)
    · exact hrq ((Nat.prime_dvd_prime_iff_eq hr hq).1 h)
  have e1 := dt_cyclotomic_pq_mul hp hq hpq ℤ
  have e2 := congrArg (expand ℤ r) e1
  simp only [map_mul, map_sub, map_pow, expand_X, map_one] at e2
  rw [cyclotomic_expand_eq_cyclotomic_mul hr hndvd] at e2
  -- e2 : Φ_pqr Φ_pq ((X^r)^p − 1)((X^r)^q − 1) = ((X^r)^(pq) − 1)(X^r − 1)
  have e3 : cyclotomic (p * q * r) ℤ * ((X - 1) * (X ^ (q * r) - 1) * (X ^ (r * p) - 1) * (X ^ (p * q) - 1))
      = cyclotomic (p * q * r) ℤ * (cyclotomic (p * q) ℤ * (((X : ℤ[X]) ^ r) ^ p - 1) * ((X ^ r) ^ q - 1))
        * ((X ^ p - 1) * (X ^ q - 1)) := by
    rw [← pow_mul, ← pow_mul, mul_comm r p, mul_comm r q]
    have : cyclotomic (p * q) ℤ * ((X ^ p - 1) * (X ^ q - 1)) = (X ^ (p * q) - 1) * (X - 1) := e1
    linear_combination (cyclotomic (p * q * r) ℤ * (X ^ (p * r) - 1) * (X ^ (q * r) - 1)) * this.symm
      + 0 * e1
  rw [e3]
  have e4 : cyclotomic (p * q * r) ℤ * (cyclotomic (p * q) ℤ * (((X : ℤ[X]) ^ r) ^ p - 1) * ((X ^ r) ^ q - 1))
      = ((X ^ r) ^ (p * q) - 1) * (X ^ r - 1) := by rw [← e2]; ring
  rw [e4, ← pow_mul, mul_comm r (p * q)]
  ring

lemma dtcz_mul_X_pow_sub_one_small (P : ℤ[X]) {m : ℕ} {t : ℤ} (ht : t < m) :
    dtcz (P * (X ^ m - 1)) t = - dtcz P t := by
  rw [mul_sub, mul_one, dtcz_sub, dtcz_mul_X_pow, dtcz_neg P (by omega)]; ring

lemma dt_geom_X (L m : ℕ) :
    (∑ a ∈ range L, (X : ℤ[X]) ^ (a * m)) * (X ^ m - 1) = X ^ (L * m) - 1 := by
  have := geom_sum_mul ((X : ℤ[X]) ^ m) L
  simpa [← pow_mul, mul_comm] using this

/-- the generating polynomial of representations a·qr + b·rp + c·pq with a, b, c < L. -/
noncomputable def dtS (p q r L : ℕ) : ℤ[X] :=
  (∑ a ∈ range L, (X : ℤ[X]) ^ (a * (q * r))) * (∑ b ∈ range L, (X : ℤ[X]) ^ (b * (r * p)))
    * (∑ c ∈ range L, (X : ℤ[X]) ^ (c * (p * q)))

/-- Brick 4a (Bloom's formula, with R = coefficients of dtS):
for k < pqr, a_pqr(k) = Σ_{j<p} (R(k−j) − R(k−j−q) − R(k−j−r) + R(k−j−q−r)). -/
theorem dt_bloom_coeff {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hrp : r ≠ p) (hrq : r ≠ q) {k : ℕ} (hk : k < p * q * r) :
    (cyclotomic (p * q * r) ℤ).coeff k
      = ∑ j ∈ range p, (dtcz (dtS p q r (p * q * r)) ((k : ℤ) - j)
          - dtcz (dtS p q r (p * q * r)) ((k : ℤ) - j - q)
          - dtcz (dtS p q r (p * q * r)) ((k : ℤ) - j - r)
          + dtcz (dtS p q r (p * q * r)) ((k : ℤ) - j - q - r)) := by
  set L := p * q * r
  set S := dtS p q r L
  set Φ := cyclotomic (p * q * r) ℤ
  set G := ∑ j ∈ range p, (X : ℤ[X]) ^ j
  have hG : G * (X - 1) = X ^ p - 1 := geom_sum_mul X p
  have hS : S * ((X ^ (q * r) - 1) * (X ^ (r * p) - 1) * (X ^ (p * q) - 1))
      = (X ^ (L * (q * r)) - 1) * (X ^ (L * (r * p)) - 1) * (X ^ (L * (p * q)) - 1) := by
    rw [← dt_geom_X L (q * r), ← dt_geom_X L (r * p), ← dt_geom_X L (p * q)]
    simp only [S, dtS]; ring
  have hB := dt_bloom_identity hp hq hr hpq hrp hrq
  have key : Φ * ((X ^ (L * (q * r)) - 1) * (X ^ (L * (r * p)) - 1) * (X ^ (L * (p * q)) - 1))
      = (G * (X ^ q - 1) * (X ^ r - 1) * S) * (X ^ (p * q * r) - 1) := by
    have hX1 : (X - 1 : ℤ[X]) ≠ 0 := by simpa using X_sub_C_ne_zero (1 : ℤ)
    apply mul_left_cancel₀ hX1
    rw [← hS]
    linear_combination (S : ℤ[X]) * hB - (X ^ (p * q * r) - 1) * (X ^ q - 1) * (X ^ r - 1) * S * hG
  have hL : ∀ m : ℕ, 1 ≤ m → (k : ℤ) < (L * m : ℕ) := by
    intro m hm; have : k < L * m := lt_of_lt_of_le hk (Nat.le_mul_of_pos_right _ hm); exact_mod_cast this
  have hqr : 1 ≤ q * r := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hq.ne_zero hr.ne_zero)
  have hrp' : 1 ≤ r * p := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hr.ne_zero hp.ne_zero)
  have hpq' : 1 ≤ p * q := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hp.ne_zero hq.ne_zero)
  have c1 := congrArg (fun P => dtcz P k) key
  rw [← mul_assoc, ← mul_assoc, dtcz_mul_X_pow_sub_one_small _ (hL _ hpq'),
    dtcz_mul_X_pow_sub_one_small _ (hL _ hrp'), dtcz_mul_X_pow_sub_one_small _ (hL _ hqr),
    dtcz_mul_X_pow_sub_one_small _ (by exact_mod_cast hk)] at c1
  have c2 : dtcz Φ k = dtcz (G * (X ^ q - 1) * (X ^ r - 1) * S) k := by linarith
  have hk0 : ¬ ((k : ℤ) < 0) := by omega
  have lhs : dtcz Φ k = Φ.coeff k := by simp [dtcz, hk0]
  rw [← lhs, c2]
  have e : G * (X ^ q - 1) * (X ^ r - 1) * S
      = ∑ j ∈ range p, (S * X ^ (j + q + r) - S * X ^ (j + q) - S * X ^ (j + r) + S * X ^ j) := by
    simp only [G, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  rw [e, dtcz_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [dtcz_add, dtcz_sub, dtcz_sub, dtcz_mul_X_pow, dtcz_mul_X_pow, dtcz_mul_X_pow, dtcz_mul_X_pow]
  push_cast
  ring_nf

/-! ## Brick 4b: Bzdęga's residues a_k, b_k, c_k and the defect E_k = pqr·F_k -/

/-- a_k: the residue in [0,p) with a_k·qr ≡ k (mod p). -/
def dtA (p q r : ℕ) (k : ℤ) : ℕ := ((k : ZMod p) * ((q * r : ℕ) : ZMod p)⁻¹).val

/-- E_k = a_k qr + b_k rp + c_k pq − k  (this is pqr·F_k in Bzdęga's notation). -/
def dtE (p q r : ℕ) (k : ℤ) : ℤ :=
  (dtA p q r k : ℤ) * (q * r : ℕ) + (dtA q r p k : ℤ) * (r * p : ℕ) + (dtA r p q k : ℤ) * (p * q : ℕ) - k

lemma dtA_lt {p : ℕ} [NeZero p] (q r : ℕ) (k : ℤ) : dtA p q r k < p := ZMod.val_lt _

lemma dtA_spec {p q r : ℕ} [NeZero p] (hcop : Nat.Coprime p (q * r)) (k : ℤ) :
    (((dtA p q r k : ℤ) * (q * r : ℕ) : ℤ) : ZMod p) = (k : ZMod p) := by
  have hu : IsUnit ((q * r : ℕ) : ZMod p) := (ZMod.isUnit_iff_coprime _ _).2 hcop.symm
  unfold dtA
  push_cast
  rw [ZMod.natCast_zmod_val, mul_assoc]
  have : (((q : ZMod p) * r)⁻¹ * ((q : ZMod p) * r)) = 1 := by
    have := ZMod.inv_mul_of_unit _ hu; push_cast at this; exact this
  rw [this, mul_one]

/-- E_k ≡ 0 mod p (and by symmetry mod q, r). -/
lemma dtE_zmod {p q r : ℕ} [NeZero p] (hcop : Nat.Coprime p (q * r)) (k : ℤ) :
    ((dtE p q r k : ℤ) : ZMod p) = 0 := by
  unfold dtE
  have h1 := dtA_spec (q := q) (r := r) hcop k
  have h2 : (((r * p : ℕ) : ℤ) : ZMod p) = 0 := by
    push_cast; simp
  have h3 : (((p * q : ℕ) : ℤ) : ZMod p) = 0 := by
    push_cast; simp
  push_cast at h1 h2 h3 ⊢
  rw [h1]
  simp

lemma dtE_perm (p q r : ℕ) (k : ℤ) : dtE p q r k = dtE q r p k := by
  unfold dtE; push_cast; ring

/-- the standing hypotheses: p, q, r pairwise coprime and ≥ 2. -/
structure DtTriple (p q r : ℕ) : Prop where
  hp : 2 ≤ p
  hq : 2 ≤ q
  hr : 2 ≤ r
  cpq : Nat.Coprime p q
  cqr : Nat.Coprime q r
  crp : Nat.Coprime r p

lemma DtTriple.rot {p q r : ℕ} (h : DtTriple p q r) : DtTriple q r p :=
  ⟨h.hq, h.hr, h.hp, h.cqr, h.crp, h.cpq⟩

lemma DtTriple.cop1 {p q r : ℕ} (h : DtTriple p q r) : Nat.Coprime p (q * r) :=
  Nat.Coprime.mul_right h.cpq h.crp.symm

lemma dtE_dvd_p {p q r : ℕ} (h : DtTriple p q r) (k : ℤ) : (p : ℤ) ∣ dtE p q r k := by
  have : NeZero p := ⟨by have := h.hp; omega⟩
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (dtE_zmod h.cop1 k)

lemma dtE_dvd {p q r : ℕ} (h : DtTriple p q r) (k : ℤ) : ((p * q * r : ℕ) : ℤ) ∣ dtE p q r k := by
  have d1 := dtE_dvd_p h k
  have d2 := dtE_dvd_p h.rot k
  have d3 := dtE_dvd_p h.rot.rot k
  rw [← dtE_perm] at d2
  rw [← dtE_perm, ← dtE_perm] at d3
  push_cast
  have c1 : IsCoprime (p : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.2 h.cpq
  have c2 : IsCoprime ((p : ℤ) * q) (r : ℤ) := by
    apply IsCoprime.mul_left
    · exact (Nat.isCoprime_iff_coprime.2 h.crp).symm
    · exact Nat.isCoprime_iff_coprime.2 h.cqr
  exact c2.mul_dvd (c1.mul_dvd d1 d2) d3

lemma dtE_lower {p q r : ℕ} (h : DtTriple p q r) {k : ℤ} (hk : k < (p * q * r : ℕ)) :
    0 ≤ dtE p q r k := by
  obtain ⟨m, hm⟩ := dtE_dvd h k
  have hpos : (0 : ℤ) < (p * q * r : ℕ) := by
    have := h.hp; have := h.hq; have := h.hr; positivity
  have : -((p * q * r : ℕ) : ℤ) < dtE p q r k := by
    unfold dtE
    have a1 : (0:ℤ) ≤ (dtA p q r k : ℤ) * (q * r : ℕ) := by positivity
    have a2 : (0:ℤ) ≤ (dtA q r p k : ℤ) * (r * p : ℕ) := by positivity
    have a3 : (0:ℤ) ≤ (dtA r p q k : ℤ) * (p * q : ℕ) := by positivity
    linarith
  rw [hm] at this ⊢
  have : -1 < m := by
    by_contra hc; push Not at hc
    have : ((p * q * r : ℕ) : ℤ) * m ≤ ((p * q * r : ℕ) : ℤ) * (-1) := mul_le_mul_of_nonneg_left hc hpos.le
    linarith
  have : 0 ≤ m := by omega
  positivity

lemma dtE_upper {p q r : ℕ} (h : DtTriple p q r) {k : ℤ}
    (hk : -((q * r + r * p + p * q : ℕ) : ℤ) < k) :
    dtE p q r k < 3 * (p * q * r : ℕ) := by
  have : NeZero p := ⟨by have := h.hp; omega⟩
  have : NeZero q := ⟨by have := h.hq; omega⟩
  have : NeZero r := ⟨by have := h.hr; omega⟩
  have a1 : (dtA p q r k : ℤ) ≤ p - 1 := by have := dtA_lt (p := p) q r k; omega
  have a2 : (dtA q r p k : ℤ) ≤ q - 1 := by have := dtA_lt (p := q) r p k; omega
  have a3 : (dtA r p q k : ℤ) ≤ r - 1 := by have := dtA_lt (p := r) p q k; omega
  unfold dtE
  push_cast at hk ⊢
  have hqr : (0:ℤ) ≤ (q:ℤ) * r := by positivity
  have hrp : (0:ℤ) ≤ (r:ℤ) * p := by positivity
  have hpq : (0:ℤ) ≤ (p:ℤ) * q := by positivity
  nlinarith [mul_le_mul_of_nonneg_right a1 hqr, mul_le_mul_of_nonneg_right a2 hrp,
    mul_le_mul_of_nonneg_right a3 hpq]

/-- a residue a < p with a·qr ≡ t (mod p) is a_t. -/
lemma dtA_unique {p q r : ℕ} [NeZero p] (hcop : Nat.Coprime p (q * r)) {a : ℕ} (ha : a < p)
    {t : ℤ} (h : (((a * (q * r) : ℕ) : ℤ) : ZMod p) = (t : ZMod p)) : a = dtA p q r t := by
  have hu : IsUnit ((q * r : ℕ) : ZMod p) := (ZMod.isUnit_iff_coprime _ _).2 hcop.symm
  unfold dtA
  have e : (a : ZMod p) = (t : ZMod p) * ((q * r : ℕ) : ZMod p)⁻¹ := by
    rw [← h]; push_cast
    rw [mul_assoc]
    have : ((q : ZMod p) * r) * ((q : ZMod p) * r)⁻¹ = 1 := by
      have := ZMod.mul_inv_of_unit _ hu; push_cast at this; exact this
    rw [this, mul_one]
  rw [← e, ZMod.val_natCast, Nat.mod_eq_of_lt ha]

lemma dt_coeff_triple_sum (L m1 m2 m3 t : ℕ) :
    ((∑ a ∈ range L, (X : ℤ[X]) ^ (a * m1)) * (∑ b ∈ range L, (X : ℤ[X]) ^ (b * m2))
      * (∑ c ∈ range L, (X : ℤ[X]) ^ (c * m3))).coeff t
      = ((range L ×ˢ range L ×ˢ range L).filter
          (fun x => x.1 * m1 + x.2.1 * m2 + x.2.2 * m3 = t)).card := by
  rw [mul_assoc, Finset.sum_mul_sum (range L) (range L), ← Finset.sum_product',
    Finset.sum_mul_sum, ← Finset.sum_product', finsetSum_coeff]
  simp_rw [← pow_add, coeff_X_pow]
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl (fun x _ => ?_)
  split_ifs <;> first | rfl | (exfalso; omega)

/-- the first component of a representation t = a qr + b rp + c pq (t < pqr) is a_t. -/
lemma dt_rep_fst {p q r : ℕ} (h : DtTriple p q r) {a b c t : ℕ}
    (he : a * (q * r) + b * (r * p) + c * (p * q) = t) (ht : t < p * q * r) :
    a = dtA p q r t := by
  have : NeZero p := ⟨by have := h.hp; omega⟩
  have hqr : 0 < q * r := by have := h.hq; have := h.hr; positivity
  have ha : a < p := by
    by_contra hc; push Not at hc
    have : p * (q * r) ≤ a * (q * r) := Nat.mul_le_mul_right _ hc
    have : p * q * r = p * (q * r) := by ring
    omega
  apply dtA_unique h.cop1 ha
  have e := congrArg (fun n : ℕ => ((n : ℤ) : ZMod p)) he

  push_cast at e ⊢
  rw [← e]
  simp

lemma dt_rep_eq {p q r : ℕ} (h : DtTriple p q r) {a b c t : ℕ}
    (he : a * (q * r) + b * (r * p) + c * (p * q) = t) (ht : t < p * q * r) :
    a = dtA p q r t ∧ b = dtA q r p t ∧ c = dtA r p q t := by
  refine ⟨dt_rep_fst h he ht, dt_rep_fst h.rot (a := b) (b := c) (c := a) ?_ ?_,
    dt_rep_fst h.rot.rot (a := c) (b := a) (c := b) ?_ ?_⟩
  · rw [← he]; ring
  · have : q * r * p = p * q * r := by ring
    omega
  · rw [← he]; ring
  · have : r * p * q = p * q * r := by ring
    omega

/-- Brick 4b core: R(t) = [E_t = 0] for t < pqr (L ≥ p, q, r). -/
theorem dtR_eq {p q r : ℕ} (h : DtTriple p q r) {L : ℕ} (hLp : p ≤ L) (hLq : q ≤ L) (hLr : r ≤ L)
    {t : ℤ} (ht : t < (p * q * r : ℕ)) :
    dtcz (dtS p q r L) t = if dtE p q r t = 0 then 1 else 0 := by
  have : NeZero p := ⟨by have := h.hp; omega⟩
  have : NeZero q := ⟨by have := h.hq; omega⟩
  have : NeZero r := ⟨by have := h.hr; omega⟩
  rcases lt_or_ge t 0 with h0 | h0
  · rw [dtcz_neg _ h0, if_neg]
    unfold dtE
    have a1 : (0:ℤ) ≤ (dtA p q r t : ℤ) * (q * r : ℕ) := by positivity
    have a2 : (0:ℤ) ≤ (dtA q r p t : ℤ) * (r * p : ℕ) := by positivity
    have a3 : (0:ℤ) ≤ (dtA r p q t : ℤ) * (p * q : ℕ) := by positivity
    linarith
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  have hn : n < p * q * r := by exact_mod_cast ht
  simp only [dtcz, show ¬ ((n : ℤ) < 0) by omega, if_false, Int.toNat_natCast, dtS]
  rw [dt_coeff_triple_sum]
  set A := dtA p q r n
  set B := dtA q r p n
  set C := dtA r p q n
  have hsub : (range L ×ˢ range L ×ˢ range L).filter
      (fun x => x.1 * (q * r) + x.2.1 * (r * p) + x.2.2 * (p * q) = n) ⊆ {(A, B, C)} := by
    intro x hx
    simp only [Finset.mem_filter] at hx
    obtain ⟨e1, e2, e3⟩ := dt_rep_eq h hx.2 hn
    simp [Prod.ext_iff, e1, e2, e3, A, B, C]
  by_cases hE : dtE p q r n = 0
  · rw [if_pos hE]
    have hmem : (A, B, C) ∈ (range L ×ˢ range L ×ˢ range L).filter
        (fun x => x.1 * (q * r) + x.2.1 * (r * p) + x.2.2 * (p * q) = n) := by
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      refine ⟨⟨lt_of_lt_of_le (dtA_lt _ _ _) hLp, lt_of_lt_of_le (dtA_lt _ _ _) hLq,
        lt_of_lt_of_le (dtA_lt _ _ _) hLr⟩, ?_⟩
      unfold dtE at hE
      have : ((A * (q * r) + B * (r * p) + C * (p * q) : ℕ) : ℤ) = n := by push_cast at hE ⊢; linarith
      exact_mod_cast this
    rw [Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.2 hmem)]
    simp
  · rw [if_neg hE]
    have : (range L ×ˢ range L ×ˢ range L).filter
        (fun x => x.1 * (q * r) + x.2.1 * (r * p) + x.2.2 * (p * q) = n) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      have hx' := hx
      simp only [Finset.mem_filter] at hx'
      obtain ⟨e1, e2, e3⟩ := dt_rep_eq h hx'.2 hn
      apply hE
      unfold dtE
      have := hx'.2
      rw [e1, e2, e3] at this
      have : ((A * (q * r) + B * (r * p) + C * (p * q) : ℕ) : ℤ) = n := by exact_mod_cast this
      push_cast at this ⊢; linarith
    rw [this]; simp
lemma dt_zmod_val_sub {n : ℕ} [NeZero n] (a b : ZMod n) :
    (a - b).val = if b.val ≤ a.val then a.val - b.val else a.val + n - b.val := by
  split_ifs with h
  · exact ZMod.val_sub h
  · push Not at h
    have hb := ZMod.val_lt b
    have : (a - b) = ((a.val + n - b.val : ℕ) : ZMod n) := by
      rw [Nat.cast_sub (by omega)]; push_cast; simp
    rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := ZMod.val_lt a; omega)]

lemma dtA_sub (p q r : ℕ) [NeZero p] (k d : ℤ) :
    dtA p q r (k - d) = if dtA p q r d ≤ dtA p q r k then dtA p q r k - dtA p q r d
      else dtA p q r k + p - dtA p q r d := by
  unfold dtA; push_cast; rw [sub_mul]; exact dt_zmod_val_sub _ _

lemma dtA_self_zero (p q r : ℕ) [NeZero p] (k : ℤ) (hk : (p : ℤ) ∣ k) : dtA p q r k = 0 := by
  unfold dtA
  rw [(ZMod.intCast_zmod_eq_zero_iff_dvd k p).2 hk, zero_mul, ZMod.val_zero]

/-- two-sided Bezout with given inverses: x r ≡ 1 (p), y p ≡ 1 (r), x < p, y < r ⇒ x r + y p = p r + 1. -/
lemma dt_bezout_unique {p r x y : ℕ} (hp : 2 ≤ p) (hr : 2 ≤ r) (hcop : Nat.Coprime p r)
    (hx : x < p) (hy : y < r) (h1 : x * r ≡ 1 [MOD p]) (h2 : y * p ≡ 1 [MOD r]) :
    x * r + y * p = p * r + 1 := by
  have m1 : x * r + y * p ≡ 1 [MOD p] := by
    have : y * p ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.2 (dvd_mul_left p y)
    simpa using h1.add this
  have m2 : x * r + y * p ≡ 1 [MOD r] := by
    have : x * r ≡ 0 [MOD r] := Nat.modEq_zero_iff_dvd.2 (dvd_mul_left r x)
    simpa using this.add h2
  have m : x * r + y * p ≡ 1 [MOD p * r] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).1 ⟨m1, m2⟩
  have x1 : 1 ≤ x := by
    rcases Nat.eq_zero_or_pos x with h0 | h0
    · subst h0
      have := h1; simp [Nat.ModEq, Nat.mod_eq_of_lt (show 1 < p by omega)] at this
    · exact h0
  have y1 : 1 ≤ y := by
    rcases Nat.eq_zero_or_pos y with h0 | h0
    · subst h0
      have := h2; simp [Nat.ModEq, Nat.mod_eq_of_lt (show 1 < r by omega)] at this
    · exact h0
  have hlt : x * r + y * p < 2 * (p * r) := by nlinarith
  have hgt : 1 < x * r + y * p := by nlinarith
  unfold Nat.ModEq at m
  rw [Nat.mod_eq_of_lt (show 1 < p * r by nlinarith)] at m
  have := Nat.div_add_mod (x * r + y * p) (p * r)
  rw [m] at this
  have hd : (x * r + y * p) / (p * r) = 1 := by
    have h3 : (x * r + y * p) / (p * r) < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by nlinarith)]; linarith
    have h4 : 0 < (x * r + y * p) / (p * r) := by
      rcases Nat.eq_zero_or_pos ((x * r + y * p) / (p * r)) with h | h
      · rw [h] at this; omega
      · exact h
    omega
  rw [hd] at this; linarith

/-- integer form of dtA_sub. -/
lemma dtA_sub_int (p q r : ℕ) [NeZero p] (k d : ℤ) :
    (dtA p q r (k - d) : ℤ) = dtA p q r k - dtA p q r d
      + (if dtA p q r k < dtA p q r d then (p : ℤ) else 0) := by
  rw [dtA_sub]
  split_ifs with h1 h2 h2
  · omega
  · rw [Nat.cast_sub h1]; ring
  · rw [Nat.cast_sub (by have := dtA_lt (p := p) q r d; omega)]; push_cast; ring
  · omega

/-- r' := dtA p q r q is the inverse of r mod p. -/
lemma dtA_inv {p q r : ℕ} (h : DtTriple p q r) :
    dtA p q r q * r ≡ 1 [MOD p] := by
  have : NeZero p := ⟨by have := h.hp; omega⟩
  have hs := dtA_spec h.cop1 (q : ℤ)
  have hu : IsUnit ((q : ℕ) : ZMod p) := (ZMod.isUnit_iff_coprime _ _).2 h.cpq.symm
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast at hs ⊢
  have : ((dtA p q r q : ZMod p) * r) * q = 1 * q := by
    calc ((dtA p q r q : ZMod p) * r) * q = (dtA p q r q : ZMod p) * (q * r) := by ring
      _ = q := hs
      _ = 1 * q := by ring
  exact hu.mul_right_cancel this

/-- Bzdęga's Lemma 2 in E-form: E_k − E_{k−q} = pqr(1 − [a_k < r'] − [c_k < p'_r]). -/
theorem dtE_lemma2 {p q r : ℕ} (h : DtTriple p q r) (k : ℤ) :
    dtE p q r k - dtE p q r (k - q)
      = (p * q * r : ℕ) - (if dtA p q r k < dtA p q r q then ((p * q * r : ℕ) : ℤ) else 0)
        - (if dtA r p q k < dtA r p q q then ((p * q * r : ℕ) : ℤ) else 0) := by
  have : NeZero p := ⟨by have := h.hp; omega⟩
  have : NeZero q := ⟨by have := h.hq; omega⟩
  have : NeZero r := ⟨by have := h.hr; omega⟩
  have hA := dtA_sub_int p q r k q
  have hC := dtA_sub_int r p q k q
  have hB : dtA q r p (k - q) = dtA q r p k := by
    rw [dtA_sub, dtA_self_zero q r p q (dvd_refl _)]; simp
  -- Bezout: r'·r + p'·p = p r + 1
  have hb1 := dtA_inv h
  have h' : DtTriple r q p := ⟨h.hr, h.hq, h.hp, h.cqr.symm, h.cpq.symm, h.crp.symm⟩
  have hb2 := dtA_inv h'
  have hsw : dtA r q p q = dtA r p q q := by unfold dtA; rw [mul_comm q p]
  rw [hsw] at hb2
  have hbz := dt_bezout_unique h.hp h.hr h.crp.symm (dtA_lt (p := p) q r q) (dtA_lt (p := r) p q q)
    hb1 hb2
  have hbz' : ((dtA p q r q : ℕ) : ℤ) * r + (dtA r p q q : ℤ) * p = p * r + 1 := by
    exact_mod_cast hbz
  unfold dtE
  rw [hB, hA, hC]
  push_cast
  split_ifs <;> linear_combination (q : ℤ) * hbz'

/-- Bzdęga's Lemma 3 in E-form. With a = a_k, q' = q⁻¹ mod p, r' = r⁻¹ mod p:
E_k − E_{k−q} − E_{k−r} + E_{k−q−r} = pqr([a+p < q'+r'] − [a < q'] − [a < r'] + [a < q'+r']). -/
theorem dtE_lemma3 {p q r : ℕ} (h : DtTriple p q r) (k : ℤ) :
    dtE p q r k - dtE p q r (k - q) - dtE p q r (k - r) + dtE p q r (k - q - r)
      = ((p * q * r : ℕ) : ℤ) *
        ((if dtA p q r k + p < dtA p q r r + dtA p q r q then 1 else 0)
          - (if dtA p q r k < dtA p q r r then 1 else 0)
          - (if dtA p q r k < dtA p q r q then 1 else 0)
          + (if dtA p q r k < dtA p q r r + dtA p q r q then 1 else 0)) := by
  have : NeZero p := ⟨by have := h.hp; omega⟩
  have : NeZero r := ⟨by have := h.hr; omega⟩
  have L1 := dtE_lemma2 h k
  have L2 := dtE_lemma2 h (k - r)
  have e : k - r - q = k - q - r := by ring
  rw [e] at L2
  have hC : dtA r p q (k - r) = dtA r p q k := by
    rw [dtA_sub, dtA_self_zero r p q r (dvd_refl _)]; simp
  have hA := dtA_sub_int p q r k r
  have hlt := dtA_lt (p := p) q r q
  have hlt2 := dtA_lt (p := p) q r r
  have hlt3 := dtA_lt (p := p) q r k
  rw [hC] at L2
  have goal_eq : dtE p q r k - dtE p q r (k - q) - dtE p q r (k - r) + dtE p q r (k - q - r)
      = (dtE p q r k - dtE p q r (k - q)) - (dtE p q r (k - r) - dtE p q r (k - q - r)) := by ring
  rw [goal_eq, L1, L2]
  set P := ((p * q * r : ℕ) : ℤ)
  clear_value P
  split_ifs at hA ⊢ <;> first | ring1 | (exfalso; clear L1 L2 goal_eq; omega)

lemma dtE_swap (p q r : ℕ) (k : ℤ) : dtE p r q k = dtE p q r k := by
  unfold dtE dtA
  simp only [mul_comm r q, mul_comm q p, mul_comm p r]
  push_cast; ring

lemma DtTriple.swap {p q r : ℕ} (h : DtTriple p q r) : DtTriple p r q :=
  ⟨h.hp, h.hr, h.hq, h.crp.symm, h.cqr.symm, h.cpq.symm⟩

lemma dtA_swap (p q r : ℕ) (k : ℤ) : dtA p r q k = dtA p q r k := by
  unfold dtA; rw [mul_comm r q]

/-- Lemma 2 for the r-shift. -/
theorem dtE_lemma2_r {p q r : ℕ} (h : DtTriple p q r) (k : ℤ) :
    dtE p q r k - dtE p q r (k - r)
      = (p * q * r : ℕ) - (if dtA p q r k < dtA p q r r then ((p * q * r : ℕ) : ℤ) else 0)
        - (if dtA q r p k < dtA q r p r then ((p * q * r : ℕ) : ℤ) else 0) := by
  have := dtE_lemma2 h.swap k
  rw [dtE_swap p q r k, dtE_swap p q r (k - r), dtA_swap p q r k, dtA_swap p q r (r : ℤ),
    show p * r * q = p * q * r by ring] at this
  have e : dtA q p r k = dtA q r p k := by unfold dtA; rw [mul_comm p r]
  have e2 : dtA q p r r = dtA q r p r := by unfold dtA; rw [mul_comm p r]
  rw [e, e2] at this
  exact this

/-- F-values: E_k ∈ {0, P, 2P} on the range −(qr+rp+pq) < k < pqr. -/
lemma dtE_cases {p q r : ℕ} (h : DtTriple p q r) {k : ℤ}
    (hk1 : -((q * r + r * p + p * q : ℕ) : ℤ) < k) (hk2 : k < (p * q * r : ℕ)) :
    dtE p q r k = 0 ∨ dtE p q r k = (p * q * r : ℕ) ∨ dtE p q r k = 2 * (p * q * r : ℕ) := by
  obtain ⟨m, hm⟩ := dtE_dvd h k
  have lo := dtE_lower h hk2
  have hi := dtE_upper h hk1
  have hP : (0 : ℤ) < (p * q * r : ℕ) := by
    have := h.hp; have := h.hq; have := h.hr; positivity
  rw [hm] at lo hi ⊢
  have m0 : 0 ≤ m := by
    by_contra hc; push Not at hc
    nlinarith
  have m3 : m < 3 := by
    by_contra hc; push Not at hc
    nlinarith
  interval_cases m
  · left; ring
  · right; left; ring
  · right; right; ring

/-- Lemma 1 (E form): E_k = 0 ⇒ a_k·qr ≤ k. -/
lemma dt_lemma1_zero {p q r : ℕ} {k : ℤ} (hE : dtE p q r k = 0) :
    (dtA p q r k : ℤ) * (q * r : ℕ) ≤ k := by
  unfold dtE at hE
  have a2 : (0:ℤ) ≤ (dtA q r p k : ℤ) * (r * p : ℕ) := by positivity
  have a3 : (0:ℤ) ≤ (dtA r p q k : ℤ) * (p * q : ℕ) := by positivity
  linarith

/-- Lemma 1 (E form): E_k = 2P ⇒ a_k·qr ≥ k + rp + pq. -/
lemma dt_lemma1_two {p q r : ℕ} (h : DtTriple p q r) {k : ℤ}
    (hE : dtE p q r k = 2 * (p * q * r : ℕ)) :
    k + (r * p : ℕ) + (p * q : ℕ) ≤ (dtA p q r k : ℤ) * (q * r : ℕ) := by
  have : NeZero q := ⟨by have := h.hq; omega⟩
  have : NeZero r := ⟨by have := h.hr; omega⟩
  have b1 : (dtA q r p k : ℤ) ≤ q - 1 := by have := dtA_lt (p := q) r p k; omega
  have c1 : (dtA r p q k : ℤ) ≤ r - 1 := by have := dtA_lt (p := r) p q k; omega
  unfold dtE at hE
  push_cast at hE ⊢
  have hrp : (0:ℤ) ≤ (r:ℤ) * p := by positivity
  have hpq : (0:ℤ) ≤ (p:ℤ) * q := by positivity
  nlinarith [mul_le_mul_of_nonneg_right b1 hrp, mul_le_mul_of_nonneg_right c1 hpq]
/-- the pure arithmetic heart of Bzdęga's case table. -/
lemma dt_core (w x y z : ℤ) (a q' r' p : ℕ)
    (hw : 0 ≤ w ∧ w ≤ 2) (hx : 0 ≤ x ∧ x ≤ 2) (hy : 0 ≤ y ∧ y ≤ 2) (hz : 0 ≤ z ∧ z ≤ 2)
    -- Lemma 2, q-shift at k: w − x = 1 − [a < r'] − [c]
    (L2a : (w - x = -1 ∧ a < r') ∨ (w - x = 0) ∨ (w - x = 1 ∧ r' ≤ a))
    -- Lemma 2, r-shift at k
    (L2c : (w - y = -1 ∧ a < q') ∨ (w - y = 0) ∨ (w - y = 1 ∧ q' ≤ a))
    -- Lemma 2 at the other corners: only |·| ≤ 1
    (L2b : -1 ≤ y - z ∧ y - z ≤ 1) (L2d : -1 ≤ x - z ∧ x - z ≤ 1)
    -- Lemma 3
    (L3 : w - x - y + z = (if a + p < q' + r' then 1 else 0) - (if a < q' then 1 else 0)
          - (if a < r' then 1 else 0) + (if a < q' + r' then 1 else 0))
    (hq' : q' < p) (hr' : r' < p) :
    let D : ℤ := (if w = 0 then 1 else 0) - (if x = 0 then 1 else 0) - (if y = 0 then 1 else 0)
      + (if z = 0 then 1 else 0)
    D ≤ 1 ∧ (D = 1 → (a < q' ∧ a < r' ∧ q' + r' ≤ a + p)
      ∨ (w = 0 ∧ z = 2 ∧ a < q' ∧ a < r' ∧ a + p < q' + r')
      ∨ (w = 2 ∧ z = 0 ∧ q' ≤ a ∧ r' ≤ a ∧ q' + r' ≤ a)) := by
  intro D
  simp only [D]
  split_ifs at L3 ⊢ <;> omega

lemma dt_cancel2 {P u : ℤ} (hP : 0 < P) (c1 c2 : Prop) [Decidable c1] [Decidable c2]
    (h : P * u = P - (if c1 then P else 0) - (if c2 then P else 0)) :
    (u = -1 ∧ c1) ∨ u = 0 ∨ (u = 1 ∧ ¬ c1) := by
  have hP0 : P ≠ 0 := hP.ne'
  by_cases h1 : c1 <;> by_cases h2 : c2 <;> simp only [h1, h2, if_true, if_false] at h
  · left; refine ⟨mul_left_cancel₀ hP0 (by linarith), h1⟩
  · right; left; exact mul_left_cancel₀ hP0 (by linarith)
  · right; left; exact mul_left_cancel₀ hP0 (by linarith)
  · right; right; exact ⟨mul_left_cancel₀ hP0 (by linarith), h1⟩

lemma dt_fval {p q r : ℕ} (h : DtTriple p q r) {k : ℤ}
    (hk1 : -((q * r + r * p + p * q : ℕ) : ℤ) < k) (hk2 : k < (p * q * r : ℕ)) :
    ∃ w : ℤ, dtE p q r k = (p * q * r : ℕ) * w ∧ 0 ≤ w ∧ w ≤ 2 := by
  rcases dtE_cases h hk1 hk2 with e | e | e
  · exact ⟨0, by rw [e]; ring, le_refl _, by norm_num⟩
  · exact ⟨1, by rw [e]; ring, by norm_num, by norm_num⟩
  · exact ⟨2, by rw [e]; ring, by norm_num, le_refl _⟩

/-- Z_t = [E_t = 0], the representability indicator, and D_k (Bloom's summand). -/
def dtZ (p q r : ℕ) (t : ℤ) : ℤ := if dtE p q r t = 0 then 1 else 0

def dtD (p q r : ℕ) (k : ℤ) : ℤ :=
  dtZ p q r k - dtZ p q r (k - q) - dtZ p q r (k - r) + dtZ p q r (k - q - r)

/-- Bzdęga's case table, per k. -/
theorem dt_case_k {p q r : ℕ} (h : DtTriple p q r) {k : ℤ}
    (hk1 : -((q * r + r * p + p * q : ℕ) : ℤ) < k - q - r) (hk2 : k < (p * q * r : ℕ)) :
    dtD p q r k ≤ 1 ∧ (dtD p q r k = 1 →
      (dtA p q r k < dtA p q r r ∧ dtA p q r k < dtA p q r q ∧ dtA p q r r + dtA p q r q ≤ dtA p q r k + p)
      ∨ (dtE p q r k = 0 ∧ dtE p q r (k - q - r) = 2 * (p * q * r : ℕ) ∧ dtA p q r k < dtA p q r r ∧
          dtA p q r k < dtA p q r q ∧ dtA p q r k + p < dtA p q r r + dtA p q r q)
      ∨ (dtE p q r k = 2 * (p * q * r : ℕ) ∧ dtE p q r (k - q - r) = 0 ∧ dtA p q r r ≤ dtA p q r k ∧
          dtA p q r q ≤ dtA p q r k ∧ dtA p q r r + dtA p q r q ≤ dtA p q r k)) := by
  have : NeZero p := ⟨by have := h.hp; omega⟩
  have hP : (0 : ℤ) < (p * q * r : ℕ) := by
    have := h.hp; have := h.hq; have := h.hr; positivity
  have hq0 : (0:ℤ) ≤ q := by positivity
  have hr0 : (0:ℤ) ≤ r := by positivity
  obtain ⟨w, ew, hw⟩ := dt_fval h (k := k) (by omega) hk2
  obtain ⟨x, ex, hx⟩ := dt_fval h (k := k - q) (by omega) (by omega)
  obtain ⟨y, ey, hy⟩ := dt_fval h (k := k - r) (by omega) (by omega)
  obtain ⟨z, ez, hz⟩ := dt_fval h (k := k - q - r) hk1 (by omega)
  set P := ((p * q * r : ℕ) : ℤ) with hPdef
  have L2a := dtE_lemma2 h k
  have L2c := dtE_lemma2_r h k
  have L2b := dtE_lemma2 h (k - r)
  have L2d := dtE_lemma2_r h (k - q)
  have L3 := dtE_lemma3 h k
  rw [show k - r - q = k - q - r by ring] at L2b
  rw [← hPdef] at L2a L2b L2c L2d L3
  rw [ew, ex, ← mul_sub] at L2a
  rw [ew, ey, ← mul_sub] at L2c
  rw [ey, ez, ← mul_sub] at L2b
  rw [ex, ez, ← mul_sub] at L2d
  rw [ew, ex, ey, ez, show P * w - P * x - P * y + P * z = P * (w - x - y + z) by ring] at L3
  have L3' := mul_left_cancel₀ hP.ne' L3
  have A := dt_cancel2 hP _ _ L2a
  have C := dt_cancel2 hP _ _ L2c
  have B := dt_cancel2 hP _ _ L2b
  have D' := dt_cancel2 hP _ _ L2d
  have core := dt_core w x y z (dtA p q r k) (dtA p q r r) (dtA p q r q) p hw hx hy hz
    (by rcases A with ⟨h1, h2⟩ | h1 | ⟨h1, h2⟩
        · left; exact ⟨h1, h2⟩
        · right; left; exact h1
        · right; right; exact ⟨h1, by omega⟩)
    (by rcases C with ⟨h1, h2⟩ | h1 | ⟨h1, h2⟩
        · left; exact ⟨h1, h2⟩
        · right; left; exact h1
        · right; right; exact ⟨h1, by omega⟩)
    (by rcases B with ⟨h1, _⟩ | h1 | ⟨h1, _⟩ <;> omega)
    (by rcases D' with ⟨h1, _⟩ | h1 | ⟨h1, _⟩ <;> omega)
    L3' (dtA_lt _ _ _) (dtA_lt _ _ _)
  have hZ : ∀ (t : ℤ) (u : ℤ), dtE p q r t = P * u → dtZ p q r t = if u = 0 then 1 else 0 := by
    intro t u e
    unfold dtZ; rw [e]
    by_cases hu : u = 0 <;> simp [hu, hP.ne']
  unfold dtD
  rw [hZ _ _ ew, hZ _ _ ex, hZ _ _ ey, hZ _ _ ez]
  refine ⟨core.1, fun hD => ?_⟩
  rcases core.2 hD with c | ⟨h1, h2, c⟩ | ⟨h1, h2, c⟩
  · left; exact c
  · right; left; exact ⟨by rw [ew, h1]; ring, by rw [ez, h2]; ring, c⟩
  · right; right; exact ⟨by rw [ew, h1]; ring, by rw [ez, h2]; ring, c⟩

lemma dt_core_neg (w x y z : ℤ) (a q' r' p : ℕ)
    (hw : 0 ≤ w ∧ w ≤ 2) (hx : 0 ≤ x ∧ x ≤ 2) (hy : 0 ≤ y ∧ y ≤ 2) (hz : 0 ≤ z ∧ z ≤ 2)
    (L2a : (w - x = -1 ∧ a < r') ∨ (w - x = 0) ∨ (w - x = 1 ∧ r' ≤ a))
    (L2c : (w - y = -1 ∧ a < q') ∨ (w - y = 0) ∨ (w - y = 1 ∧ q' ≤ a))
    (L2b : -1 ≤ y - z ∧ y - z ≤ 1) (L2d : -1 ≤ x - z ∧ x - z ≤ 1)
    (L3 : w - x - y + z = (if a + p < q' + r' then 1 else 0) - (if a < q' then 1 else 0)
          - (if a < r' then 1 else 0) + (if a < q' + r' then 1 else 0))
    (hq' : q' < p) (hr' : r' < p) :
    let D : ℤ := ((if w = 0 then 1 else 0) - (if x = 0 then 1 else 0) - (if y = 0 then 1 else 0)
      + (if z = 0 then 1 else 0))
    D ≥ -1 ∧ (D = -1 → (q' ≤ a ∧ r' ≤ a ∧ a < q' + r')
      ∨ (x = 0 ∧ y = 2 ∧ r' ≤ a ∧ a < q' ∧ q' + r' ≤ a + p)
      ∨ (x = 2 ∧ y = 0 ∧ q' ≤ a ∧ a < r' ∧ q' + r' ≤ a + p)) := by
  intro D
  simp only [D]
  split_ifs at L3 ⊢ <;> omega

/-- Bzdęga's case table for D = −1, per k. -/
theorem dt_case_k_neg {p q r : ℕ} (h : DtTriple p q r) {k : ℤ}
    (hk1 : -((q * r + r * p + p * q : ℕ) : ℤ) < k - q - r) (hk2 : k < (p * q * r : ℕ)) :
    dtD p q r k ≥ -1 ∧ (dtD p q r k = -1 →
      (dtA p q r r ≤ dtA p q r k ∧ dtA p q r q ≤ dtA p q r k ∧ dtA p q r k < dtA p q r r + dtA p q r q)
      ∨ (dtE p q r (k - q) = 0 ∧ dtE p q r (k - r) = 2 * (p * q * r : ℕ) ∧ dtA p q r q ≤ dtA p q r k ∧
          dtA p q r k < dtA p q r r ∧ dtA p q r r + dtA p q r q ≤ dtA p q r k + p)
      ∨ (dtE p q r (k - q) = 2 * (p * q * r : ℕ) ∧ dtE p q r (k - r) = 0 ∧ dtA p q r r ≤ dtA p q r k ∧
          dtA p q r k < dtA p q r q ∧ dtA p q r r + dtA p q r q ≤ dtA p q r k + p)) := by
  have : NeZero p := ⟨by have := h.hp; omega⟩
  have hP : (0 : ℤ) < (p * q * r : ℕ) := by
    have := h.hp; have := h.hq; have := h.hr; positivity
  have hq0 : (0:ℤ) ≤ q := by positivity
  have hr0 : (0:ℤ) ≤ r := by positivity
  obtain ⟨w, ew, hw⟩ := dt_fval h (k := k) (by omega) hk2
  obtain ⟨x, ex, hx⟩ := dt_fval h (k := k - q) (by omega) (by omega)
  obtain ⟨y, ey, hy⟩ := dt_fval h (k := k - r) (by omega) (by omega)
  obtain ⟨z, ez, hz⟩ := dt_fval h (k := k - q - r) hk1 (by omega)
  set P := ((p * q * r : ℕ) : ℤ) with hPdef
  have L2a := dtE_lemma2 h k
  have L2c := dtE_lemma2_r h k
  have L2b := dtE_lemma2 h (k - r)
  have L2d := dtE_lemma2_r h (k - q)
  have L3 := dtE_lemma3 h k
  rw [show k - r - q = k - q - r by ring] at L2b
  rw [← hPdef] at L2a L2b L2c L2d L3
  rw [ew, ex, ← mul_sub] at L2a
  rw [ew, ey, ← mul_sub] at L2c
  rw [ey, ez, ← mul_sub] at L2b
  rw [ex, ez, ← mul_sub] at L2d
  rw [ew, ex, ey, ez, show P * w - P * x - P * y + P * z = P * (w - x - y + z) by ring] at L3
  have L3' := mul_left_cancel₀ hP.ne' L3
  have A := dt_cancel2 hP _ _ L2a
  have C := dt_cancel2 hP _ _ L2c
  have B := dt_cancel2 hP _ _ L2b
  have D' := dt_cancel2 hP _ _ L2d
  have core := dt_core_neg w x y z (dtA p q r k) (dtA p q r r) (dtA p q r q) p hw hx hy hz
    (by rcases A with ⟨h1, h2⟩ | h1 | ⟨h1, h2⟩
        · left; exact ⟨h1, h2⟩
        · right; left; exact h1
        · right; right; exact ⟨h1, by omega⟩)
    (by rcases C with ⟨h1, h2⟩ | h1 | ⟨h1, h2⟩
        · left; exact ⟨h1, h2⟩
        · right; left; exact h1
        · right; right; exact ⟨h1, by omega⟩)
    (by rcases B with ⟨h1, _⟩ | h1 | ⟨h1, _⟩ <;> omega)
    (by rcases D' with ⟨h1, _⟩ | h1 | ⟨h1, _⟩ <;> omega)
    L3' (dtA_lt _ _ _) (dtA_lt _ _ _)
  have hZ : ∀ (t : ℤ) (u : ℤ), dtE p q r t = P * u → dtZ p q r t = if u = 0 then 1 else 0 := by
    intro t u e
    unfold dtZ; rw [e]
    by_cases hu : u = 0 <;> simp [hu, hP.ne']
  unfold dtD
  rw [hZ _ _ ew, hZ _ _ ex, hZ _ _ ey, hZ _ _ ez]
  refine ⟨core.1, fun hD => ?_⟩
  rcases core.2 hD with c | ⟨h1, h2, c⟩ | ⟨h1, h2, c⟩
  · left; exact c
  · right; left; exact ⟨by rw [ex, h1]; ring, by rw [ey, h2]; ring, c⟩
  · right; right; exact ⟨by rw [ex, h1]; ring, by rw [ey, h2]; ring, c⟩

/-- Bloom's formula in terms of D: a_pqr(n) = Σ_{j<p} D(n − j) for n < pqr. -/
theorem dt_coeff_eq_sum_D {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hrp : r ≠ p) (hrq : r ≠ q) (h : DtTriple p q r) {n : ℕ} (hn : n < p * q * r) :
    (cyclotomic (p * q * r) ℤ).coeff n = ∑ j ∈ range p, dtD p q r ((n : ℤ) - j) := by
  rw [dt_bloom_coeff hp hq hr hpq hrp hrq hn]
  have hL : p ≤ p * q * r ∧ q ≤ p * q * r ∧ r ≤ p * q * r := by
    have := h.hp; have := h.hq; have := h.hr
    have e1 : p ≤ p * q := Nat.le_mul_of_pos_right p (by omega)
    have e2 : q ≤ p * q := Nat.le_mul_of_pos_left q (by omega)
    have e3 : p * q ≤ p * q * r := Nat.le_mul_of_pos_right _ (by omega)
    have e4 : r ≤ p * q * r := Nat.le_mul_of_pos_left r (by positivity)
    omega
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hnZ : (n : ℤ) < (p * q * r : ℕ) := by exact_mod_cast hn
  have hj0 : (0 : ℤ) ≤ j := by positivity
  have hq0 : (0 : ℤ) ≤ q := by positivity
  have hr0 : (0 : ℤ) ≤ r := by positivity
  unfold dtD dtZ
  rw [dtR_eq h hL.1 hL.2.1 hL.2.2 (by omega), dtR_eq h hL.1 hL.2.1 hL.2.2 (by omega),
    dtR_eq h hL.1 hL.2.1 hL.2.2 (by omega), dtR_eq h hL.1 hL.2.1 hL.2.2 (by omega)]

/-- k ↦ a_k is injective on a window of p consecutive integers. -/
lemma dtA_inj_window {p q r : ℕ} (h : DtTriple p q r) (n : ℤ) {i j : ℕ} (hi : i < p) (hj : j < p)
    (e : dtA p q r (n - i) = dtA p q r (n - j)) : i = j := by
  have : NeZero p := ⟨by have := h.hp; omega⟩
  have hu : IsUnit ((q * r : ℕ) : ZMod p) := (ZMod.isUnit_iff_coprime _ _).2 h.cop1.symm
  have h1 := dtA_spec h.cop1 (n - i)
  have h2 := dtA_spec h.cop1 (n - j)
  rw [e, h2] at h1
  push_cast at h1
  have : ((i : ℤ) : ZMod p) = ((j : ℤ) : ZMod p) := by
    have := congrArg (fun x => (n : ZMod p) - x) h1; simp at this; exact_mod_cast this.symm
  have := (ZMod.intCast_eq_intCast_iff' (i : ℤ) j p).1 this
  have hi' : ((i : ℤ) % p) = i := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hi)
  have hj' : ((j : ℤ) % p) = j := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hj)
  rw [hi', hj'] at this; exact_mod_cast this

lemma dt_gamma_lt {x n m : ℕ} (hm : 0 < m) {k : ℤ} (hk : k ≤ n) (h : (x : ℤ) * m ≤ k) :
    x < n / m + 1 := by
  have : x * m ≤ n := by exact_mod_cast h.trans hk
  have := (Nat.le_div_iff_mul_le hm).2 this
  omega

lemma dt_gamma_ge {x n m : ℕ} (hm : 0 < m) {k : ℤ} (hk : (n : ℤ) < k) (h : k ≤ (x : ℤ) * m) :
    n / m + 1 ≤ x := by
  have : n < x * m := by exact_mod_cast lt_of_lt_of_le hk h
  have := (Nat.div_lt_iff_lt_mul hm).2 this
  omega

/-- the residue sets of Bzdęga's cases 1, 3a, 3b. -/
def dtS1 (p q' r' : ℕ) : Finset ℕ := (range p).filter (fun a => a < q' ∧ a < r' ∧ q' + r' ≤ a + p)
def dtS3a (p q' r' γ : ℕ) : Finset ℕ :=
  (range p).filter (fun a => a < γ ∧ γ + q' + r' ≤ a + 2 * p ∧ a + p < q' + r')
def dtS3b (p q' r' γ : ℕ) : Finset ℕ :=
  (range p).filter (fun a => γ ≤ a ∧ a < γ + q' + r' ∧ q' + r' ≤ a)

/-- membership: if D(k) = 1 then a_k lies in S1 ∪ S3a ∪ S3b (window k ∈ [n−p+1, n]). -/
lemma dt_mem_S {p q r : ℕ} (h : DtTriple p q r) {n : ℕ} (hn : n < p * q * r) {j : ℕ} (hj : j < p)
    (hD : dtD p q r ((n : ℤ) - j) = 1) :
    dtA p q r ((n : ℤ) - j) ∈ dtS1 p (dtA p q r r) (dtA p q r q)
      ∪ dtS3a p (dtA p q r r) (dtA p q r q) (n / (q * r) + 1)
      ∪ dtS3b p (dtA p q r r) (dtA p q r q) (n / (q * r) + 1) := by
  have : NeZero p := ⟨by have := h.hp; omega⟩
  have hp2 := h.hp; have hq2 := h.hq; have hr2 := h.hr
  have hqr : 0 < q * r := by positivity
  set k : ℤ := (n : ℤ) - j with hk
  have hrange : -((q * r + r * p + p * q : ℕ) : ℤ) < k - q - r := by
    push_cast
    have : (0:ℤ) ≤ n := by positivity
    have : (j : ℤ) < p := by exact_mod_cast hj
    nlinarith
  have hk2 : k < (p * q * r : ℕ) := by
    have : (n : ℤ) < (p * q * r : ℕ) := by exact_mod_cast hn
    have : (0:ℤ) ≤ j := by positivity
    omega
  obtain ⟨_, hcase⟩ := dt_case_k h hrange hk2
  set a := dtA p q r k
  set q' := dtA p q r r
  set r' := dtA p q r q
  have ha : a < p := dtA_lt _ _ _
  have hknn : k ≤ n := by have : (0:ℤ) ≤ j := by positivity
                          omega
  have hkn : (n : ℤ) < k + p := by have : (j : ℤ) < p := by exact_mod_cast hj
                                   omega
  -- a_{k-q-r} via two subtraction steps
  have s1 := dtA_sub_int p q r k q
  have s2 := dtA_sub_int p q r (k - q) r
  have big : (p : ℤ) + q + r < (r * p : ℕ) + (p * q : ℕ) + 1 := by push_cast; nlinarith
  rcases hcase hD with c | ⟨e0, e2, c1, c2, c3⟩ | ⟨e2, e0, c1, c2, c3⟩
  · simp only [dtS1, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    left; left; exact ⟨ha, c⟩
  · -- case 3a
    have l0 := dt_lemma1_zero e0
    have l2 := dt_lemma1_two h e2
    have g1 : a < n / (q * r) + 1 := dt_gamma_lt hqr hknn l0
    rw [if_pos c2] at s1
    have hlt : dtA p q r (k - q) < q' := by
      have : (dtA p q r (k - q) : ℤ) = a - r' + p := s1
      omega
    rw [if_pos hlt, s1] at s2
    have g2 : n / (q * r) + 1 ≤ dtA p q r (k - q - r) :=
      dt_gamma_ge hqr (k := k - q - r + (r * p : ℕ) + (p * q : ℕ)) (by omega) l2
    simp only [dtS3a, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    left; right
    refine ⟨ha, g1, ?_, c3⟩
    have : (dtA p q r (k - q - r) : ℤ) = a - r' + p - q' + p := s2
    omega
  · -- case 3b
    have l0 := dt_lemma1_zero e0
    have l2 := dt_lemma1_two h e2
    have g1 : n / (q * r) + 1 ≤ a := dt_gamma_ge hqr (k := k + (r * p : ℕ) + (p * q : ℕ)) (by omega) l2
    rw [if_neg (by omega)] at s1
    have hge : ¬ dtA p q r (k - q) < q' := by
      have : (dtA p q r (k - q) : ℤ) = a - r' := by rw [s1]; ring
      omega
    rw [if_neg hge] at s2
    have g2 : dtA p q r (k - q - r) < n / (q * r) + 1 := dt_gamma_lt hqr (k := k - q - r) (by omega) l0
    simp only [dtS3b, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    right
    refine ⟨ha, g1, ?_, c3⟩
    have : (dtA p q r (k - q - r) : ℤ) = a - r' + 0 - q' + 0 := by rw [s2, s1]
    omega

lemma dt_card_S1 (p q' r' : ℕ) :
    (dtS1 p q' r').card ≤ min (min q' r') (min (p - q') (p - r')) := by
  have : dtS1 p q' r' ⊆ Ico (q' + r' - p) (min q' r') := by
    intro a ha; simp only [dtS1, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at ha ⊢
    omega
  have := Finset.card_le_card this
  rw [Nat.card_Ico] at this
  omega

lemma dt_card_S3a (p q' r' γ : ℕ) :
    (dtS3a p q' r' γ).card ≤ if p < q' + r' then min (q' + r' - p) (2 * p - q' - r') else 0 := by
  split_ifs with hc
  · have : dtS3a p q' r' γ ⊆ Ico (γ + q' + r' - 2 * p) (min γ (q' + r' - p)) := by
      intro a ha; simp only [dtS3a, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at ha ⊢
      omega
    have := Finset.card_le_card this
    rw [Nat.card_Ico] at this
    omega
  · have : dtS3a p q' r' γ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro a ha; simp only [dtS3a, Finset.mem_filter, Finset.mem_range] at ha
      omega
    rw [this]; simp

lemma dt_card_S3b (p q' r' γ : ℕ) :
    (dtS3b p q' r' γ).card ≤ if p < q' + r' then 0 else min (q' + r') (p - q' - r') := by
  split_ifs with hc
  · have : dtS3b p q' r' γ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro a ha; simp only [dtS3b, Finset.mem_filter, Finset.mem_range] at ha
      omega
    rw [this]; simp
  · have : dtS3b p q' r' γ ⊆ Ico (max γ (q' + r')) (min p (γ + q' + r')) := by
      intro a ha; simp only [dtS3b, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at ha ⊢
      omega
    have := Finset.card_le_card this
    rw [Nat.card_Ico] at this
    omega

/-- **Bzdęga's Theorem 1, upper half.** With q' = q⁻¹ mod p, r' = r⁻¹ mod p and
α = min(q', r', p−q', p−r'):
a_pqr(n) ≤ α + (if p < q'+r' then min(q'+r'−p, 2p−q'−r') else min(q'+r', p−q'−r')),
which equals Bzdęga's min(2α+β, p−β). -/
theorem dt_bzdega_upper {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hrp : r ≠ p) (hrq : r ≠ q) (n : ℕ) :
    (cyclotomic (p * q * r) ℤ).coeff n
      ≤ ((min (min (dtA p q r r) (dtA p q r q)) (min (p - dtA p q r r) (p - dtA p q r q))
          + (if p < dtA p q r r + dtA p q r q
              then min (dtA p q r r + dtA p q r q - p) (2 * p - dtA p q r r - dtA p q r q)
              else min (dtA p q r r + dtA p q r q) (p - dtA p q r r - dtA p q r q)) : ℕ) : ℤ) := by
  have h : DtTriple p q r :=
    ⟨hp.two_le, hq.two_le, hr.two_le, (Nat.coprime_primes hp hq).2 hpq,
      (Nat.coprime_primes hq hr).2 (Ne.symm hrq), (Nat.coprime_primes hr hp).2 hrp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  by_cases hn : n < p * q * r
  swap
  · rw [coeff_eq_zero_of_natDegree_lt]
    · positivity
    · rw [natDegree_cyclotomic]
      have h8 := Nat.mul_le_mul (Nat.mul_le_mul hp.two_le hq.two_le) hr.two_le
      have : (p * q * r).totient < p * q * r := Nat.totient_lt _ (by omega)
      omega
  rw [dt_coeff_eq_sum_D hp hq hr hpq hrp hrq h hn]
  set q' := dtA p q r r
  set r' := dtA p q r q
  set γ := n / (q * r) + 1
  have step1 : ∑ j ∈ range p, dtD p q r ((n : ℤ) - j)
      ≤ ∑ j ∈ range p, (if dtD p q r ((n : ℤ) - j) = 1 then (1 : ℤ) else 0) := by
    apply Finset.sum_le_sum
    intro j hj
    have hj' : j < p := Finset.mem_range.1 hj
    have hrange : -((q * r + r * p + p * q : ℕ) : ℤ) < (n : ℤ) - j - q - r := by
      push_cast
      have : (0:ℤ) ≤ n := by positivity
      have : (j : ℤ) < p := by exact_mod_cast hj'
      have := hp.two_le; have := hq.two_le; have := hr.two_le
      nlinarith
    have hk2 : (n : ℤ) - j < (p * q * r : ℕ) := by
      have : (n : ℤ) < (p * q * r : ℕ) := by exact_mod_cast hn
      have : (0:ℤ) ≤ j := by positivity
      omega
    have := (dt_case_k h hrange hk2).1
    split_ifs with hc <;> omega
  rw [Finset.sum_boole] at step1
  have step2 : ((range p).filter (fun j : ℕ => dtD p q r ((n : ℤ) - j) = 1)).card
      ≤ (dtS1 p q' r' ∪ dtS3a p q' r' γ ∪ dtS3b p q' r' γ).card := by
    apply Finset.card_le_card_of_injOn (fun j : ℕ => dtA p q r ((n : ℤ) - j))
    · intro j hj
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hj
      exact dt_mem_S h hn hj.1 hj.2
    · intro i hi j hj e
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hi hj
      exact dtA_inj_window h n hi.1 hj.1 e
  have step3 : (dtS1 p q' r' ∪ dtS3a p q' r' γ ∪ dtS3b p q' r' γ).card
      ≤ (dtS1 p q' r').card + (dtS3a p q' r' γ).card + (dtS3b p q' r' γ).card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
  have c1 := dt_card_S1 p q' r'
  have c2 := dt_card_S3a p q' r' γ
  have c3 := dt_card_S3b p q' r' γ
  have total : ((range p).filter (fun j : ℕ => dtD p q r ((n : ℤ) - j) = 1)).card
      ≤ min (min q' r') (min (p - q') (p - r'))
        + (if p < q' + r' then min (q' + r' - p) (2 * p - q' - r')
           else min (q' + r') (p - q' - r')) := by
    split_ifs at c2 c3 ⊢ <;> omega
  calc ∑ j ∈ range p, dtD p q r ((n : ℤ) - j)
      ≤ (((range p).filter (fun j : ℕ => dtD p q r ((n : ℤ) - j) = 1)).card : ℤ) := by
        simpa using step1
    _ ≤ _ := by exact_mod_cast total

/-- the residue sets of Bzdęga's cases 2, 4a, 4b (where D = −1). -/
def dtS2 (p q' r' : ℕ) : Finset ℕ := (range p).filter (fun a => q' ≤ a ∧ r' ≤ a ∧ a < q' + r')
def dtS4a (p q' r' γ : ℕ) : Finset ℕ :=
  (range p).filter (fun a => r' ≤ a ∧ a < q' ∧ a < γ + r' ∧ γ + q' ≤ a + p)
def dtS4b (p q' r' γ : ℕ) : Finset ℕ :=
  (range p).filter (fun a => q' ≤ a ∧ a < r' ∧ a < γ + q' ∧ γ + r' ≤ a + p)

lemma dt_mem_S_neg {p q r : ℕ} (h : DtTriple p q r) {n : ℕ} (hn : n < p * q * r) {j : ℕ}
    (hj : j < p) (hD : dtD p q r ((n : ℤ) - j) = -1) :
    dtA p q r ((n : ℤ) - j) ∈ dtS2 p (dtA p q r r) (dtA p q r q)
      ∪ dtS4a p (dtA p q r r) (dtA p q r q) (n / (q * r) + 1)
      ∪ dtS4b p (dtA p q r r) (dtA p q r q) (n / (q * r) + 1) := by
  have : NeZero p := ⟨by have := h.hp; omega⟩
  have hp2 := h.hp; have hq2 := h.hq; have hr2 := h.hr
  have hqr : 0 < q * r := by positivity
  set k : ℤ := (n : ℤ) - j with hk
  have hrange : -((q * r + r * p + p * q : ℕ) : ℤ) < k - q - r := by
    push_cast
    have : (0:ℤ) ≤ n := by positivity
    have : (j : ℤ) < p := by exact_mod_cast hj
    nlinarith
  have hk2 : k < (p * q * r : ℕ) := by
    have : (n : ℤ) < (p * q * r : ℕ) := by exact_mod_cast hn
    have : (0:ℤ) ≤ j := by positivity
    omega
  obtain ⟨_, hcase⟩ := dt_case_k_neg h hrange hk2
  set a := dtA p q r k
  set q' := dtA p q r r
  set r' := dtA p q r q
  have ha : a < p := dtA_lt _ _ _
  have hknn : k ≤ n := by have : (0:ℤ) ≤ j := by positivity
                          omega
  have hkn : (n : ℤ) < k + p := by have : (j : ℤ) < p := by exact_mod_cast hj
                                   omega
  have sq := dtA_sub_int p q r k q
  have sr := dtA_sub_int p q r k r
  have bigq : (p : ℤ) + q ≤ (r * p : ℕ) + (p * q : ℕ) := by push_cast; nlinarith
  have bigr : (p : ℤ) + r ≤ (r * p : ℕ) + (p * q : ℕ) := by push_cast; nlinarith
  rcases hcase hD with c | ⟨e0, e2, c1, c2, c3⟩ | ⟨e2, e0, c1, c2, c3⟩
  · simp only [dtS2, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    left; left; exact ⟨ha, c⟩
  · -- case 4a: E(k−q) = 0, E(k−r) = 2P, r' ≤ a < q'
    have l0 := dt_lemma1_zero e0
    have l2 := dt_lemma1_two h e2
    rw [if_neg (by omega)] at sq
    rw [if_pos c2] at sr
    have g1 : dtA p q r (k - q) < n / (q * r) + 1 :=
      dt_gamma_lt hqr (k := k - q) (by have : (0:ℤ) ≤ q := by positivity
                                       omega) l0
    have g2 : n / (q * r) + 1 ≤ dtA p q r (k - r) :=
      dt_gamma_ge hqr (k := k - r + (r * p : ℕ) + (p * q : ℕ)) (by omega) l2
    simp only [dtS4a, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    left; right
    refine ⟨ha, c1, c2, ?_, ?_⟩
    · have : (dtA p q r (k - q) : ℤ) = a - r' := by rw [sq]; ring
      omega
    · have : (dtA p q r (k - r) : ℤ) = a - q' + p := sr
      omega
  · -- case 4b: E(k−q) = 2P, E(k−r) = 0, q' ≤ a < r'
    have l0 := dt_lemma1_zero e0
    have l2 := dt_lemma1_two h e2
    rw [if_neg (by omega)] at sr
    rw [if_pos c2] at sq
    have g1 : dtA p q r (k - r) < n / (q * r) + 1 :=
      dt_gamma_lt hqr (k := k - r) (by have : (0:ℤ) ≤ r := by positivity
                                       omega) l0
    have g2 : n / (q * r) + 1 ≤ dtA p q r (k - q) :=
      dt_gamma_ge hqr (k := k - q + (r * p : ℕ) + (p * q : ℕ)) (by omega) l2
    simp only [dtS4b, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    right
    refine ⟨ha, c1, c2, ?_, ?_⟩
    · have : (dtA p q r (k - r) : ℤ) = a - q' := by rw [sr]; ring
      omega
    · have : (dtA p q r (k - q) : ℤ) = a - r' + p := sq
      omega

lemma dt_card_S2 (p q' r' : ℕ) :
    (dtS2 p q' r').card ≤ min (min q' r') (min (p - q') (p - r')) := by
  have : dtS2 p q' r' ⊆ Ico (max q' r') (min p (q' + r')) := by
    intro a ha; simp only [dtS2, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at ha ⊢
    omega
  have := Finset.card_le_card this
  rw [Nat.card_Ico] at this
  omega

lemma dt_card_S4a (p q' r' γ : ℕ) :
    (dtS4a p q' r' γ).card ≤ if r' ≤ q' then min (q' - r') (p + r' - q') else 0 := by
  split_ifs with hc
  · have : dtS4a p q' r' γ ⊆ Ico (max r' (γ + q' - p)) (min q' (γ + r')) := by
      intro a ha; simp only [dtS4a, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at ha ⊢
      omega
    have := Finset.card_le_card this
    rw [Nat.card_Ico] at this
    omega
  · have : dtS4a p q' r' γ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro a ha; simp only [dtS4a, Finset.mem_filter, Finset.mem_range] at ha
      omega
    rw [this]; simp

lemma dt_card_S4b (p q' r' γ : ℕ) :
    (dtS4b p q' r' γ).card ≤ if r' ≤ q' then 0 else min (r' - q') (p + q' - r') := by
  split_ifs with hc
  · have : dtS4b p q' r' γ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro a ha; simp only [dtS4b, Finset.mem_filter, Finset.mem_range] at ha
      omega
    rw [this]; simp
  · have : dtS4b p q' r' γ ⊆ Ico (max q' (γ + r' - p)) (min r' (γ + q')) := by
      intro a ha; simp only [dtS4b, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at ha ⊢
      omega
    have := Finset.card_le_card this
    rw [Nat.card_Ico] at this
    omega

/-- **Bzdęga's Theorem 1, lower half.** With q', r', α as in `dt_bzdega_upper`:
−a_pqr(n) ≤ α + min(|q'−r'|, p−|q'−r'|). -/
theorem dt_bzdega_lower {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hrp : r ≠ p) (hrq : r ≠ q) (n : ℕ) :
    -(cyclotomic (p * q * r) ℤ).coeff n
      ≤ ((min (min (dtA p q r r) (dtA p q r q)) (min (p - dtA p q r r) (p - dtA p q r q))
          + (if dtA p q r q ≤ dtA p q r r
              then min (dtA p q r r - dtA p q r q) (p + dtA p q r q - dtA p q r r)
              else min (dtA p q r q - dtA p q r r) (p + dtA p q r r - dtA p q r q)) : ℕ) : ℤ) := by
  have h : DtTriple p q r :=
    ⟨hp.two_le, hq.two_le, hr.two_le, (Nat.coprime_primes hp hq).2 hpq,
      (Nat.coprime_primes hq hr).2 (Ne.symm hrq), (Nat.coprime_primes hr hp).2 hrp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  by_cases hn : n < p * q * r
  swap
  · rw [coeff_eq_zero_of_natDegree_lt]
    · simp only [neg_zero]; positivity
    · rw [natDegree_cyclotomic]
      have h8 := Nat.mul_le_mul (Nat.mul_le_mul hp.two_le hq.two_le) hr.two_le
      have : (p * q * r).totient < p * q * r := Nat.totient_lt _ (by omega)
      omega
  rw [dt_coeff_eq_sum_D hp hq hr hpq hrp hrq h hn, ← Finset.sum_neg_distrib]
  set q' := dtA p q r r
  set r' := dtA p q r q
  set γ := n / (q * r) + 1
  have step1 : ∑ j ∈ range p, -dtD p q r ((n : ℤ) - j)
      ≤ ∑ j ∈ range p, (if dtD p q r ((n : ℤ) - j) = -1 then (1 : ℤ) else 0) := by
    apply Finset.sum_le_sum
    intro j hj
    have hj' : j < p := Finset.mem_range.1 hj
    have hrange : -((q * r + r * p + p * q : ℕ) : ℤ) < (n : ℤ) - j - q - r := by
      push_cast
      have : (0:ℤ) ≤ n := by positivity
      have : (j : ℤ) < p := by exact_mod_cast hj'
      have := hp.two_le; have := hq.two_le; have := hr.two_le
      nlinarith
    have hk2 : (n : ℤ) - j < (p * q * r : ℕ) := by
      have : (n : ℤ) < (p * q * r : ℕ) := by exact_mod_cast hn
      have : (0:ℤ) ≤ j := by positivity
      omega
    have := (dt_case_k_neg h hrange hk2).1
    split_ifs with hc <;> omega
  rw [Finset.sum_boole] at step1
  have step2 : ((range p).filter (fun j : ℕ => dtD p q r ((n : ℤ) - j) = -1)).card
      ≤ (dtS2 p q' r' ∪ dtS4a p q' r' γ ∪ dtS4b p q' r' γ).card := by
    apply Finset.card_le_card_of_injOn (fun j : ℕ => dtA p q r ((n : ℤ) - j))
    · intro j hj
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hj
      exact dt_mem_S_neg h hn hj.1 hj.2
    · intro i hi j hj e
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hi hj
      exact dtA_inj_window h n hi.1 hj.1 e
  have step3 : (dtS2 p q' r' ∪ dtS4a p q' r' γ ∪ dtS4b p q' r' γ).card
      ≤ (dtS2 p q' r').card + (dtS4a p q' r' γ).card + (dtS4b p q' r' γ).card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
  have c1 := dt_card_S2 p q' r'
  have c2 := dt_card_S4a p q' r' γ
  have c3 := dt_card_S4b p q' r' γ
  have total : ((range p).filter (fun j : ℕ => dtD p q r ((n : ℤ) - j) = -1)).card
      ≤ min (min q' r') (min (p - q') (p - r'))
        + (if r' ≤ q' then min (q' - r') (p + r' - q')
           else min (r' - q') (p + q' - r')) := by
    split_ifs at c2 c3 ⊢ <;> omega
  calc ∑ j ∈ range p, -dtD p q r ((n : ℤ) - j)
      ≤ (((range p).filter (fun j : ℕ => dtD p q r ((n : ℤ) - j) = -1)).card : ℤ) := by
        simpa using step1
    _ ≤ _ := by exact_mod_cast total

/-! ## Brick 5: the Zhao–Zhang form of the ternary coefficients -/

/-- χ_k(m) in Zhao–Zhang's notation, with t = k − m r:
+1 if (t − q) mod pq < p, −1 if t mod pq < p, else 0. -/
def dtχ (p q r : ℕ) (k m : ℤ) : ℤ :=
  (if (k - m * r - q) % ((p * q : ℕ) : ℤ) < p then 1 else 0)
    - (if (k - m * r) % ((p * q : ℕ) : ℤ) < p then 1 else 0)

lemma dt_N_diff {n p : ℕ} (hp1 : 1 ≤ p) (hp : p ≤ n) {u : ℤ} (hu : (p : ℤ) - n ≤ u) :
    dtN n u - dtN n (u - p) = if u % (n : ℤ) < p then 1 else 0 := by
  have hn : (0 : ℤ) < n := by omega
  have hmod := Int.emod_add_mul_ediv u n
  have h0 := Int.emod_nonneg u hn.ne'
  have h1 := Int.emod_lt_of_pos u hn
  set c := u % (n : ℤ)
  set a := u / (n : ℤ)
  unfold dtN
  by_cases hc : c < p
  · rw [if_pos hc]
    have e : (u - p) / n = a - 1 := by
      have : u - p = (c - p + n) + n * (a - 1) := by linarith
      rw [this, Int.add_mul_ediv_left _ _ hn.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega)]
      ring
    rw [e]
    by_cases hu0 : u < 0
    · exfalso
      have : c = u + n := by
        rw [show c = u % n from rfl, ← Int.add_emod_right u n]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      omega
    · rw [if_neg hu0]
      by_cases hup : u - p < 0
      · rw [if_pos hup]
        have : u / (n : ℤ) = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
        rw [this]; ring
      · rw [if_neg hup]; ring
  · rw [if_neg hc]
    have e : (u - p) / n = a := by
      have : u - p = (c - p) + n * a := by linarith
      rw [this, Int.add_mul_ediv_left _ _ hn.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega)]
      ring
    rw [e]
    by_cases hu0 : u < 0
    · have hup : u - p < 0 := by omega
      rw [if_pos hu0, if_pos hup]; ring
    · have hup : ¬ u - p < 0 := by
        intro h
        -- 0 ≤ u < p ≤ n ⇒ c = u < p
        have : c = u := Int.emod_eq_of_lt (by omega) (by omega)
        omega
      rw [if_neg hu0, if_neg hup]; ring

lemma dtw_chi {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) {t : ℤ} (ht : 0 ≤ t) :
    dtw p q t = (if t % ((p * q : ℕ) : ℤ) < p then 1 else 0)
      - (if (t - q) % ((p * q : ℕ) : ℤ) < p then 1 else 0) := by
  have hpq : p ≤ p * q := Nat.le_mul_of_pos_right p (by omega)
  have hpq2 : p + q ≤ p * q := by nlinarith
  have e1 := dt_N_diff (n := p * q) (p := p) (by omega) hpq (u := t) (by push_cast at *; omega)
  have e2 := dt_N_diff (n := p * q) (p := p) (by omega) hpq (u := t - q)
    (by have : ((p + q : ℕ) : ℤ) ≤ ((p * q : ℕ) : ℤ) := by exact_mod_cast hpq2
        push_cast at *; omega)
  unfold dtw
  rw [show t - p - q = t - q - p by ring]
  linear_combination e1 - e2

/-- Zhao–Zhang form: a_pqr(k) = −Σ_{m r ≤ k} a_pq(m) χ_k(m). -/
theorem dt_zz {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hrp : r ≠ p) (hrq : r ≠ q) (k : ℕ) :
    (cyclotomic (p * q * r) ℤ).coeff k
      = -∑ m ∈ range ((cyclotomic (p * q) ℤ).natDegree + 1),
          (cyclotomic (p * q) ℤ).coeff m * (if m * r ≤ k then dtχ p q r k m else 0) := by
  rw [dt_ternary_coeff hp hq hr hpq hrp hrq, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  split_ifs with h
  · rw [dtw_chi hp.two_le hq.two_le (by push_cast; omega)]
    unfold dtχ
    push_cast
    rw [show (k : ℤ) - m * r - q = k - m * r - q from rfl]
    ring
  · rw [dtw_neg p q (by push_cast; omega)]; ring

lemma dtχ_periodic (p q r : ℕ) (k m : ℤ) (T : ℤ) :
    dtχ p q r (k + T * ((p * q : ℕ) : ℤ)) m = dtχ p q r k m := by
  unfold dtχ
  rw [show k + T * ((p * q : ℕ) : ℤ) - m * r - q = (k - m * r - q) + T * ((p * q : ℕ) : ℤ) by ring,
    show k + T * ((p * q : ℕ) : ℤ) - m * r = (k - m * r) + T * ((p * q : ℕ) : ℤ) by ring,
    Int.add_mul_emod_self_right, Int.add_mul_emod_self_right]

lemma dt_natDegree_lt {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) :
    (cyclotomic (p * q * r) ℤ).natDegree < p * q * r := by
  rw [natDegree_cyclotomic]
  have h8 := Nat.mul_le_mul (Nat.mul_le_mul hp.two_le hq.two_le) hr.two_le
  exact Nat.totient_lt _ (by omega)

/-- Zhao–Zhang's Theorem 2.17: Σ_m a_pq(m) χ_k(m) = 0 for every k. -/
theorem dt_zz0 {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hrp : r ≠ p) (hrq : r ≠ q) (k : ℤ) :
    ∑ m ∈ range ((cyclotomic (p * q) ℤ).natDegree + 1),
      (cyclotomic (p * q) ℤ).coeff m * dtχ p q r k m = 0 := by
  set M := (cyclotomic (p * q) ℤ).natDegree + 1
  set T : ℕ := k.natAbs + M * r + p * q * r
  have hpq1 : 1 ≤ p * q := Nat.mul_pos hp.pos hq.pos
  have hK : 0 ≤ k + (T : ℤ) * ((p * q : ℕ) : ℤ) := by
    have : (T : ℤ) ≤ (T : ℤ) * ((p * q : ℕ) : ℤ) := by
      have : (1 : ℤ) ≤ ((p * q : ℕ) : ℤ) := by exact_mod_cast hpq1
      nlinarith
    have h1 : k.natAbs ≤ T := by simp only [T]; omega
    have h2 : (k.natAbs : ℤ) ≤ T := by exact_mod_cast h1
    have h3 : -k ≤ (k.natAbs : ℤ) := by rw [Int.natCast_natAbs]; exact neg_le_abs k
    omega
  set K : ℕ := (k + (T : ℤ) * ((p * q : ℕ) : ℤ)).toNat
  have hKe : (K : ℤ) = k + (T : ℤ) * ((p * q : ℕ) : ℤ) := Int.toNat_of_nonneg hK
  have hTK : (T : ℤ) - k.natAbs ≤ K := by
    rw [hKe]
    have : (T : ℤ) ≤ (T : ℤ) * ((p * q : ℕ) : ℤ) := by
      have : (1 : ℤ) ≤ ((p * q : ℕ) : ℤ) := by exact_mod_cast hpq1
      nlinarith
    have : -(k.natAbs : ℤ) ≤ k := by rw [Int.natCast_natAbs]; exact neg_abs_le k
    omega
  have hTK' : M * r + p * q * r ≤ K := by
    have e : (T : ℤ) - k.natAbs = ((M * r + p * q * r : ℕ) : ℤ) := by
      simp only [T]; push_cast; ring
    have : ((M * r + p * q * r : ℕ) : ℤ) ≤ K := by rw [← e]; exact hTK
    exact_mod_cast this
  have h0 : (cyclotomic (p * q * r) ℤ).coeff K = 0 :=
    coeff_eq_zero_of_natDegree_lt (by have := dt_natDegree_lt hp hq hr; omega)
  rw [dt_zz hp hq hr hpq hrp hrq K, neg_eq_zero] at h0
  rw [← h0]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  have hm' : m < M := Finset.mem_range.1 hm
  have : m * r ≤ K := by
    have : m * r ≤ M * r := Nat.mul_le_mul_right r hm'.le
    omega
  rw [if_pos this, hKe, dtχ_periodic]

/-- Zhao–Zhang form, upper version: a_pqr(k) = Σ_{m r > k} a_pq(m) χ_k(m). -/
theorem dt_zz_upper {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hrp : r ≠ p) (hrq : r ≠ q) (k : ℕ) :
    (cyclotomic (p * q * r) ℤ).coeff k
      = ∑ m ∈ range ((cyclotomic (p * q) ℤ).natDegree + 1),
          (cyclotomic (p * q) ℤ).coeff m * (if k < m * r then dtχ p q r k m else 0) := by
  have h0 := dt_zz0 hp hq hr hpq hrp hrq k
  have split : ∑ m ∈ range ((cyclotomic (p * q) ℤ).natDegree + 1),
      (cyclotomic (p * q) ℤ).coeff m * dtχ p q r k m
      = ∑ m ∈ range ((cyclotomic (p * q) ℤ).natDegree + 1),
          (cyclotomic (p * q) ℤ).coeff m * (if m * r ≤ k then dtχ p q r k m else 0)
        + ∑ m ∈ range ((cyclotomic (p * q) ℤ).natDegree + 1),
          (cyclotomic (p * q) ℤ).coeff m * (if k < m * r then dtχ p q r k m else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    by_cases h1 : m * r ≤ k
    · rw [if_pos h1, if_neg (by omega)]; ring
    · rw [if_neg h1, if_pos (by omega)]; ring
  rw [dt_zz hp hq hr hpq hrp hrq k]
  linarith

lemma dtχ_congr (p q r : ℕ) {k k' : ℤ} (h : k ≡ k' [ZMOD ((p * q : ℕ) : ℤ)]) (m : ℤ) :
    dtχ p q r k m = dtχ p q r k' m := by
  obtain ⟨t, ht⟩ := (Int.ModEq.dvd h)
  rw [show k' = k + t * ((p * q : ℕ) : ℤ) by linarith, dtχ_periodic]

lemma dtχ_r_congr (p q : ℕ) {r r' : ℕ} (h : r ≡ r' [MOD p * q]) (k m : ℤ) :
    dtχ p q r k m = dtχ p q r' k m := by
  have h' : (r : ℤ) ≡ r' [ZMOD ((p * q : ℕ) : ℤ)] := by exact_mod_cast (Int.natCast_modEq_iff.2 h)
  obtain ⟨t, ht⟩ := (Int.ModEq.dvd h')
  have e : k - m * r' = (k - m * r) + (-(m * t)) * ((p * q : ℕ) : ℤ) := by
    rw [show (r' : ℤ) = r + ((p * q : ℕ) : ℤ) * t by linarith]; ring
  unfold dtχ
  rw [e, show (k - m * r) + -(m * t) * ((p * q : ℕ) : ℤ) - q
      = (k - m * r - q) + -(m * t) * ((p * q : ℕ) : ℤ) by ring,
    Int.add_mul_emod_self_right, Int.add_mul_emod_self_right]

/-- The Zhao–Zhang partial sums PS(i, j) = Σ_{m ≥ j} a_pq(m) χ_i(m). -/
noncomputable def dtPS (p q r : ℕ) (i : ℤ) (j : ℕ) : ℤ :=
  ∑ m ∈ range ((cyclotomic (p * q) ℤ).natDegree + 1),
    (cyclotomic (p * q) ℤ).coeff m * (if j ≤ m then dtχ p q r i m else 0)

/-- Every coefficient is a partial sum (Corollary 2.16). -/
theorem dt_coeff_eq_PS {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hrp : r ≠ p) (hrq : r ≠ q) (k : ℕ) :
    (cyclotomic (p * q * r) ℤ).coeff k = dtPS p q r k (k / r + 1) := by
  rw [dt_zz_upper hp hq hr hpq hrp hrq k]
  unfold dtPS
  refine Finset.sum_congr rfl (fun m _ => ?_)
  have hr0 := hr.pos
  have : k < m * r ↔ k / r + 1 ≤ m := by
    rw [Nat.add_one_le_iff, Nat.div_lt_iff_lt_mul hr0]
  by_cases h : k < m * r
  · rw [if_pos h, if_pos (this.1 h)]
  · rw [if_neg h, if_neg (fun h' => h (this.2 h'))]

/-- Every partial sum is a coefficient of Φ_{pqr'} for a prime r' ≡ r (mod pq) with r' ≥ pq. -/
theorem dt_PS_realize {p q r r' : ℕ} (hp : p.Prime) (hq : q.Prime) (hr' : r'.Prime)
    (hpq : p ≠ q) (hcong : r ≡ r' [MOD p * q]) (hbig : p * q ≤ r') (i : ℤ) (j : ℕ) :
    ∃ K : ℕ, (cyclotomic (p * q * r') ℤ).coeff K = dtPS p q r i j := by
  have hp2 := hp.two_le; have hq2 := hq.two_le
  have hpq2 : p + q ≤ p * q := by nlinarith
  have hrp : r' ≠ p := by
    intro h; rw [h] at hbig; have : p * 2 ≤ p * q := Nat.mul_le_mul_left p hq2; omega
  have hrq : r' ≠ q := by
    intro h; rw [h] at hbig; have : 2 * q ≤ p * q := Nat.mul_le_mul_right q hp2; omega
  have hPS : dtPS p q r i j = dtPS p q r' i j := by
    unfold dtPS; refine Finset.sum_congr rfl (fun m _ => ?_); rw [dtχ_r_congr p q hcong]
  rw [hPS]
  rcases Nat.eq_zero_or_pos j with hj | hj
  · -- j = 0: the full sum vanishes; take K beyond the degree
    refine ⟨p * q * r', ?_⟩
    rw [coeff_eq_zero_of_natDegree_lt (dt_natDegree_lt hp hq hr')]
    unfold dtPS; subst hj
    simp only [Nat.zero_le, if_true]
    exact (dt_zz0 hp hq hr' hpq hrp hrq i).symm
  · have hn : (0 : ℤ) < ((p * q : ℕ) : ℤ) := by positivity
    set c : ℤ := (i - ((j - 1) * r' : ℕ)) % ((p * q : ℕ) : ℤ)
    have c0 : 0 ≤ c := Int.emod_nonneg _ hn.ne'
    have c1 : c < ((p * q : ℕ) : ℤ) := Int.emod_lt_of_pos _ hn
    set K : ℕ := (j - 1) * r' + c.toNat
    have hKc : (K : ℤ) = ((j - 1) * r' : ℕ) + c := by
      simp only [K]; push_cast; rw [Int.toNat_of_nonneg c0]
    have hKmod : (K : ℤ) ≡ i [ZMOD ((p * q : ℕ) : ℤ)] := by
      rw [hKc]
      have := Int.emod_emod_of_dvd (i - ((j - 1) * r' : ℕ)) (dvd_refl ((p * q : ℕ) : ℤ))
      show (((j - 1) * r' : ℕ) + c) % _ = i % _
      rw [Int.add_emod, show c % ((p * q : ℕ) : ℤ) = c from Int.emod_eq_of_lt c0 c1]
      simp only [c]
      rw [← Int.add_emod, show (((j - 1) * r' : ℕ) : ℤ) + (i - ((j - 1) * r' : ℕ)) = i by ring]
    have hKlo : (j - 1) * r' ≤ K := Nat.le_add_right _ _
    have hKhi : K < j * r' := by
      have : c.toNat < p * q := by omega
      have : j * r' = (j - 1) * r' + r' := by
        conv_lhs => rw [show j = (j - 1) + 1 by omega]
        ring
      omega
    refine ⟨K, ?_⟩
    rw [dt_zz_upper hp hq hr' hpq hrp hrq K]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [dtχ_congr p q r' hKmod]
    by_cases hm : j ≤ m
    · have : K < m * r' := lt_of_lt_of_le hKhi (Nat.mul_le_mul_right r' hm)
      rw [if_pos this, if_pos hm]
    · have : m * r' ≤ (j - 1) * r' := Nat.mul_le_mul_right r' (by omega)
      rw [if_neg (by omega), if_neg hm]

lemma dt_reverse_X_pow_sub_one (n : ℕ) (hn : 1 ≤ n) :
    reverse ((X : ℤ[X]) ^ n - 1) = -((X : ℤ[X]) ^ n - 1) := by
  rw [sub_eq_add_neg, ← C_1, ← C_neg, reverse_add_C, natDegree_X_pow]
  have : reverse ((X : ℤ[X]) ^ n) = 1 := by
    rw [show (X : ℤ[X]) ^ n = 1 * X ^ n by ring, reverse_mul_X_pow]
    simpa using reverse_C (1 : ℤ)
  rw [this]; simp only [C_neg, C_1]; ring

/-- Φ_pq is palindromic. -/
theorem dt_cyclotomic_pq_reverse {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    reverse (cyclotomic (p * q) ℤ) = cyclotomic (p * q) ℤ := by
  have h := dt_cyclotomic_pq_mul hp hq hpq ℤ
  have h2 := congrArg reverse h
  rw [reverse_mul_of_domain, reverse_mul_of_domain, reverse_mul_of_domain,
    dt_reverse_X_pow_sub_one _ hp.one_lt.le, dt_reverse_X_pow_sub_one _ hq.one_lt.le,
    dt_reverse_X_pow_sub_one _ (Nat.mul_pos hp.pos hq.pos),
    show (X : ℤ[X]) - 1 = X ^ 1 - 1 by ring, dt_reverse_X_pow_sub_one _ le_rfl, ← pow_one X] at h2
  rw [pow_one] at h2
  have hV : ((X : ℤ[X]) ^ p - 1) * (X ^ q - 1) ≠ 0 := by
    apply mul_ne_zero <;> exact X_pow_sub_C_ne_zero (by first | exact hp.pos | exact hq.pos) 1
  apply mul_right_cancel₀ hV
  rw [h]
  linear_combination h2

lemma dt_cyclotomic_pq_symm {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {m : ℕ}
    (hm : m ≤ (cyclotomic (p * q) ℤ).natDegree) :
    (cyclotomic (p * q) ℤ).coeff m
      = (cyclotomic (p * q) ℤ).coeff ((cyclotomic (p * q) ℤ).natDegree - m) := by
  conv_lhs => rw [← dt_cyclotomic_pq_reverse hp hq hpq]
  rw [coeff_reverse, revAt_le hm]

lemma dtχ_reflect (p q : ℕ) {r r2 : ℕ} (h : p * q ∣ r + r2) (i : ℤ) (N m : ℕ) (hm : m ≤ N) :
    dtχ p q r2 i m = dtχ p q r (i + (N : ℤ) * r) ((N - m : ℕ) : ℤ) := by
  obtain ⟨c, hc⟩ := h
  have hc' : (r2 : ℤ) = -r + ((p * q : ℕ) : ℤ) * c := by
    have : ((r + r2 : ℕ) : ℤ) = ((p * q * c : ℕ) : ℤ) := by rw [hc]
    push_cast at this ⊢; linarith
  have e1 : i - (m : ℤ) * r2 = (i + N * r - ((N - m : ℕ) : ℤ) * r) + (-(m * c : ℤ)) * ((p * q : ℕ) : ℤ) := by
    rw [hc']; push_cast [hm]; ring
  unfold dtχ
  rw [e1, show (i + N * r - ((N - m : ℕ) : ℤ) * r) + (-(m * c : ℤ)) * ((p * q : ℕ) : ℤ) - q
      = (i + N * r - ((N - m : ℕ) : ℤ) * r - q) + (-(m * c : ℤ)) * ((p * q : ℕ) : ℤ) by ring,
    Int.add_mul_emod_self_right, Int.add_mul_emod_self_right]

/-- r ↦ −r (mod pq) symmetry of the partial sums. -/
theorem dt_PS_reflect {p q r r2 : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hrp : r ≠ p) (hrq : r ≠ q) (h : p * q ∣ r + r2) (i : ℤ) {j : ℕ}
    (hj : j ≤ (cyclotomic (p * q) ℤ).natDegree + 1) :
    dtPS p q r2 i j
      = -dtPS p q r (i + ((cyclotomic (p * q) ℤ).natDegree : ℤ) * r)
          ((cyclotomic (p * q) ℤ).natDegree + 1 - j) := by
  set N := (cyclotomic (p * q) ℤ).natDegree
  set a := fun m => (cyclotomic (p * q) ℤ).coeff m
  set i' := i + (N : ℤ) * r
  have h0 := dt_zz0 hp hq hr hpq hrp hrq i'
  unfold dtPS
  rw [← Finset.sum_range_reflect]
  have step : ∀ m ∈ range (N + 1),
      (cyclotomic (p * q) ℤ).coeff (N + 1 - 1 - m)
        * (if j ≤ N + 1 - 1 - m then dtχ p q r2 i ((N + 1 - 1 - m : ℕ) : ℤ) else 0)
      = (cyclotomic (p * q) ℤ).coeff m * dtχ p q r i' m
        - (cyclotomic (p * q) ℤ).coeff m * (if N + 1 - j ≤ m then dtχ p q r i' m else 0) := by
    intro m hm
    have hm' : m ≤ N := by have := Finset.mem_range.1 hm; omega
    have e1 : N + 1 - 1 - m = N - m := by omega
    rw [e1, ← dt_cyclotomic_pq_symm hp hq hpq hm', dtχ_reflect p q h i N (N - m) (by omega),
      show N - (N - m) = m by omega]
    by_cases hc : j ≤ N - m
    · rw [if_pos hc, if_neg (by omega)]; ring
    · rw [if_neg hc, if_pos (by omega)]; ring
  rw [Finset.sum_congr rfl step, Finset.sum_sub_distrib, h0]
  ring

/-- c occurs as a coefficient of Φ_pqr. -/
def dtCV (p q r : ℕ) (c : ℤ) : Prop := ∃ n, (cyclotomic (p * q * r) ℤ).coeff n = c

lemma dtCV_swap {p q r : ℕ} {c : ℤ} (h : dtCV p q r c) : dtCV p r q c := by
  obtain ⟨n, hn⟩ := h; exact ⟨n, by rw [mul_right_comm]; exact hn⟩

lemma dtCV_zero {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) : dtCV p q r 0 :=
  ⟨p * q * r, coeff_eq_zero_of_natDegree_lt (dt_natDegree_lt hp hq hr)⟩

lemma dt_PS_big {p q r : ℕ} (i : ℤ) {j : ℕ} (hj : (cyclotomic (p * q) ℤ).natDegree + 1 < j) :
    dtPS p q r i j = 0 := by
  unfold dtPS
  refine Finset.sum_eq_zero (fun m hm => ?_)
  have := Finset.mem_range.1 hm
  rw [if_neg (by omega), mul_zero]

/-- Kaplan-type transfer: r ↦ r' ≡ r (mod pq). -/
theorem dtCV_congr {p q r r' : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hr' : r'.Prime)
    (hpq : p ≠ q) (hrp : r ≠ p) (hrq : r ≠ q) (hcong : r ≡ r' [MOD p * q]) (hbig : p * q ≤ r')
    {c : ℤ} (h : dtCV p q r c) : dtCV p q r' c := by
  obtain ⟨n, hn⟩ := h
  rw [dt_coeff_eq_PS hp hq hr hpq hrp hrq] at hn
  obtain ⟨K, hK⟩ := dt_PS_realize hp hq hr' hpq hcong hbig n (n / r + 1)
  exact ⟨K, hK.trans hn⟩

/-- Kaplan-type transfer: r ↦ r2 ≡ −r (mod pq) flips the sign. -/
theorem dtCV_neg {p q r r2 : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hr2 : r2.Prime)
    (hpq : p ≠ q) (hrp : r ≠ p) (hrq : r ≠ q) (hdiv : p * q ∣ r + r2) (hbig : p * q ≤ r2)
    {c : ℤ} (h : dtCV p q r c) : dtCV p q r2 (-c) := by
  have hp2 := hp.two_le; have hq2 := hq.two_le
  have hpq2 : p + q ≤ p * q := by nlinarith
  have hrp2 : r2 ≠ p := by
    intro h; rw [h] at hbig; have : p * 2 ≤ p * q := Nat.mul_le_mul_left p hq2; omega
  have hrq2 : r2 ≠ q := by
    intro h; rw [h] at hbig; have : 2 * q ≤ p * q := Nat.mul_le_mul_right q hp2; omega
  obtain ⟨n, hn⟩ := h
  rw [dt_coeff_eq_PS hp hq hr hpq hrp hrq] at hn
  set N := (cyclotomic (p * q) ℤ).natDegree
  by_cases hj : n / r + 1 ≤ N + 1
  · rw [dt_PS_reflect hp hq hr2 hpq hrp2 hrq2 (by rw [add_comm]; exact hdiv) n hj] at hn
    obtain ⟨K, hK⟩ := dt_PS_realize hp hq hr2 hpq (Nat.ModEq.refl r2) hbig
      ((n : ℤ) + (N : ℤ) * r2) (N + 1 - (n / r + 1))
    exact ⟨K, by rw [hK, ← hn, neg_neg]⟩
  · rw [dt_PS_big _ (by omega)] at hn
    rw [← hn, neg_zero]; exact dtCV_zero hp hq hr2

/-- Dirichlet: a large prime ≡ r (mod pq). -/
lemma dt_dirichlet_pos {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hrp : r ≠ p) (hrq : r ≠ q) (B : ℕ) :
    ∃ r', B < r' ∧ r'.Prime ∧ r ≡ r' [MOD p * q] := by
  have hcop : r.Coprime (p * q) :=
    Nat.Coprime.mul_right ((Nat.coprime_primes hr hp).2 hrp) ((Nat.coprime_primes hr hq).2 hrq)
  obtain ⟨r', h1, h2, h3⟩ :=
    Nat.forall_exists_prime_gt_and_modEq B (Nat.mul_ne_zero hp.ne_zero hq.ne_zero) hcop
  exact ⟨r', h1, h2, h3.symm⟩

/-- Dirichlet: a large prime ≡ −r (mod pq). -/
lemma dt_dirichlet_neg {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hrp : r ≠ p) (hrq : r ≠ q) (B : ℕ) :
    ∃ r2, B < r2 ∧ r2.Prime ∧ p * q ∣ r + r2 := by
  have hcop : r.Coprime (p * q) :=
    Nat.Coprime.mul_right ((Nat.coprime_primes hr hp).2 hrp) ((Nat.coprime_primes hr hq).2 hrq)
  have hc : IsCoprime (-(r : ℤ)) ((p * q : ℕ) : ℤ) := by
    rw [IsCoprime.neg_left_iff]; exact Nat.isCoprime_iff_coprime.2 hcop
  obtain ⟨r2, h1, h2, h3⟩ :=
    Nat.forall_exists_prime_gt_and_zmodEq B (Nat.mul_ne_zero hp.ne_zero hq.ne_zero) hc
  refine ⟨r2, h1, h2, ?_⟩
  have := (Int.ModEq.dvd h3.symm)
  rw [sub_neg_eq_add] at this
  exact_mod_cast (show ((p * q : ℕ) : ℤ) ∣ ((r + r2 : ℕ) : ℤ) by push_cast; rwa [add_comm])

/-! ## Brick 6: reduction to the chain (7) -/

/-- x⁻¹ mod p, as a natural number in [0, p). -/
def dtinv (p x : ℕ) : ℕ := ((x : ZMod p)⁻¹).val

lemma dt_not_dvd {p x : ℕ} (hp : p.Prime) (hx : x.Prime) (hne : x ≠ p) : ¬ p ∣ x := by
  intro h
  rcases (Nat.prime_dvd_prime_iff_eq hp hx).1 h with e
  exact hne e.symm

lemma dtinv_range {p x : ℕ} (hp : p.Prime) (hx : ¬ p ∣ x) : 1 ≤ dtinv p x ∧ dtinv p x ≤ p - 1 := by
  haveI := Fact.mk hp
  have h0 : (x : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  have h1 : ((x : ZMod p)⁻¹) ≠ 0 := inv_ne_zero h0
  have := ZMod.val_lt ((x : ZMod p)⁻¹)
  have := (ZMod.val_pos (n := p)).2 h1
  unfold dtinv; omega

lemma dtinv_neg {p x y : ℕ} (hp : p.Prime) (hx : ¬ p ∣ x) (h : p ∣ x + y) :
    dtinv p y = p - dtinv p x := by
  haveI := Fact.mk hp
  have h0 : (x : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hy : (y : ZMod p) = -(x : ZMod p) := by
    have : ((x + y : ℕ) : ZMod p) = 0 := by rwa [ZMod.natCast_eq_zero_iff]
    push_cast at this; linear_combination this
  haveI : NeZero ((x : ZMod p)⁻¹) := ⟨inv_ne_zero h0⟩
  unfold dtinv; rw [hy, inv_neg, ZMod.val_neg_of_ne_zero]

lemma dtinv_congr {p x y : ℕ} (h : x ≡ y [MOD p]) : dtinv p x = dtinv p y := by
  unfold dtinv; rw [(ZMod.natCast_eq_natCast_iff _ _ _).2 h]

/-- The working state: q, r primes above p, distinct, and c a coefficient of Φ_pqr. -/
def dtGood (p q r : ℕ) (c : ℤ) : Prop :=
  q.Prime ∧ r.Prime ∧ p < q ∧ p < r ∧ q ≠ r ∧ dtCV p q r c

lemma dtGood_swap {p q r : ℕ} {c : ℤ} (h : dtGood p q r c) : dtGood p r q c :=
  ⟨h.2.1, h.1, h.2.2.2.1, h.2.2.1, h.2.2.2.2.1.symm, dtCV_swap h.2.2.2.2.2⟩

lemma dtGood_posR {p q r : ℕ} (hp : p.Prime) {c : ℤ} (h : dtGood p q r c) (B : ℕ) :
    ∃ r2, dtGood p q r2 c ∧ dtinv p r2 = dtinv p r ∧ B < r2 := by
  obtain ⟨hq, hr, hpq, hpr, hqr, hc⟩ := h
  obtain ⟨r2, h1, h2, h3⟩ := dt_dirichlet_pos hp hq hr (by omega) hqr.symm (B + q + p * q)
  have hc2 := dtCV_congr hp hq hr h2 (by omega) (by omega) hqr.symm h3 (by omega) hc
  refine ⟨r2, ⟨hq, h2, hpq, by omega, by omega, hc2⟩, ?_, by omega⟩
  exact (dtinv_congr (Nat.ModEq.of_mul_right q h3)).symm

lemma dtGood_negR {p q r : ℕ} (hp : p.Prime) {c : ℤ} (h : dtGood p q r c) (B : ℕ) :
    ∃ r2, dtGood p q r2 (-c) ∧ dtinv p r2 = p - dtinv p r ∧ B < r2 := by
  obtain ⟨hq, hr, hpq, hpr, hqr, hc⟩ := h
  obtain ⟨r2, h1, h2, h3⟩ := dt_dirichlet_neg hp hq hr (by omega) hqr.symm (B + q + p * q)
  have hc2 := dtCV_neg hp hq hr h2 (by omega) (by omega) hqr.symm h3 (by omega) hc
  refine ⟨r2, ⟨hq, h2, hpq, by omega, by omega, hc2⟩, ?_, by omega⟩
  exact dtinv_neg hp (dt_not_dvd hp hr (by omega)) (dvd_trans (dvd_mul_right p q) h3)

lemma dtGood_negQ {p q r : ℕ} (hp : p.Prime) {c : ℤ} (h : dtGood p q r c) :
    ∃ q2, dtGood p q2 r (-c) ∧ dtinv p q2 = p - dtinv p q := by
  obtain ⟨q2, h1, h2, _⟩ := dtGood_negR hp (dtGood_swap h) 0
  exact ⟨q2, dtGood_swap h1, h2⟩

/-- the chain (7): 1 ≤ p − q* ≤ r* < p − r* ≤ q* ≤ p − 1. -/
def dtChain (p a b : ℕ) : Prop := 1 ≤ p - a ∧ p - a ≤ b ∧ b < p - b ∧ p - b ≤ a ∧ a ≤ p - 1

lemma dt_odd_ne {p a : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) : 2 * a ≠ p := by
  intro h
  have : 2 ∣ p := ⟨a, h.symm⟩
  rcases (Nat.dvd_prime hp).1 this with h2 | h2 <;> omega

/-- **Lemma 2.12** (without Bachman–Moree): any coefficient value of a ternary Φ_pqr
reappears, up to sign, for a triple p < q2 < r2 satisfying the chain (7). -/
theorem dt_reduction {p q r : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) {c : ℤ} (h : dtGood p q r c) :
    ∃ q2 r2 c2, dtGood p q2 r2 c2 ∧ q2 < r2 ∧ |c2| = |c| ∧ dtChain p (dtinv p q2) (dtinv p r2) := by
  -- step 1: make min(q*, p−q*) ≤ min(r*, p−r*)
  have step1 : ∃ q1 r1, dtGood p q1 r1 c ∧
      min (dtinv p q1) (p - dtinv p q1) ≤ min (dtinv p r1) (p - dtinv p r1) := by
    by_cases hc : min (dtinv p q) (p - dtinv p q) ≤ min (dtinv p r) (p - dtinv p r)
    · exact ⟨q, r, h, hc⟩
    · exact ⟨r, q, dtGood_swap h, by omega⟩
  obtain ⟨q1, r1, h1, hm1⟩ := step1
  -- step 2: make q* > p/2
  have step2 : ∃ q2 c2, dtGood p q2 r1 c2 ∧ |c2| = |c| ∧ p < 2 * dtinv p q2 ∧
      min (dtinv p q2) (p - dtinv p q2) ≤ min (dtinv p r1) (p - dtinv p r1) := by
    have hq1 := dtinv_range hp (dt_not_dvd hp h1.1 (by have := h1.2.2.1; omega))
    have hne := dt_odd_ne (a := dtinv p q1) hp hp3
    by_cases hc : p < 2 * dtinv p q1
    · exact ⟨q1, c, h1, rfl, hc, hm1⟩
    · obtain ⟨q2, h2, e2⟩ := dtGood_negQ hp h1
      refine ⟨q2, -c, h2, abs_neg c, by omega, ?_⟩
      rw [e2]; omega
  obtain ⟨q2, c2, h2, habs2, hq2big, hm2⟩ := step2
  -- step 3: make r* < p/2
  have step3 : ∃ r3 c3, dtGood p q2 r3 c3 ∧ |c3| = |c| ∧ 2 * dtinv p r3 < p ∧
      min (dtinv p q2) (p - dtinv p q2) ≤ min (dtinv p r3) (p - dtinv p r3) := by
    have hr1 := dtinv_range hp (dt_not_dvd hp h2.2.1 (by have := h2.2.2.2.1; omega))
    have hne := dt_odd_ne (a := dtinv p r1) hp hp3
    by_cases hc : 2 * dtinv p r1 < p
    · exact ⟨r1, c2, h2, habs2, hc, hm2⟩
    · obtain ⟨r3, h3, e3, _⟩ := dtGood_negR hp h2 0
      refine ⟨r3, -c2, h3, by rw [abs_neg, habs2], by omega, ?_⟩
      rw [e3]; omega
  obtain ⟨r3, c3, h3, habs3, hr3small, hm3⟩ := step3
  -- step 4: make r larger than q
  obtain ⟨r4, h4, e4, hbig⟩ := dtGood_posR hp h3 q2
  refine ⟨q2, r4, c3, h4, hbig, habs3, ?_⟩
  rw [e4]
  have hq2 := dtinv_range hp (dt_not_dvd hp h3.1 (by have := h3.2.2.1; omega))
  have hr3 := dtinv_range hp (dt_not_dvd hp h3.2.1 (by have := h3.2.2.2.1; omega))
  unfold dtChain; omega

/-! ## Brick 7a: the integers [v] of Definition 3.1 -/

/-- the unique u ∈ [0, q) with (x − u p r) mod pq < p. -/
def dtU (p q r : ℕ) (x : ℤ) : ℕ :=
  ((((x - x % (p : ℤ)) : ℤ) : ZMod q) * ((p * r : ℕ) : ZMod q)⁻¹).val

lemma dtU_lt {p q : ℕ} [NeZero q] (r : ℕ) (x : ℤ) : dtU p q r x < q := ZMod.val_lt _

lemma dt_dvd_sub_emod (x n : ℤ) : n ∣ x - x % n :=
  ⟨x / n, by have := Int.emod_add_mul_ediv x n; linarith⟩

lemma dtU_char {p q r : ℕ} (hq : q.Prime) (hpr : ((p * r : ℕ) : ZMod q) ≠ 0) (x : ℤ) {u : ℕ}
    (hu' : u < q) :
    u = dtU p q r x ↔ (q : ℤ) ∣ x - (u * p * r : ℕ) - x % p := by
  haveI := Fact.mk hq
  rw [show x - (u * p * r : ℕ) - x % p = (x - x % p) - ((u * p * r : ℕ) : ℤ) by ring,
    ← ZMod.intCast_eq_intCast_iff_dvd_sub]
  have hval : ((u : ZMod q)).val = u := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hu']
  constructor
  · intro h
    have : (u : ZMod q) = (((x - x % (p : ℤ)) : ℤ) : ZMod q) * ((p * r : ℕ) : ZMod q)⁻¹ := by
      rw [h]; unfold dtU; rw [ZMod.natCast_zmod_val]
    push_cast at this hpr ⊢
    rw [this, mul_assoc _ (p : ZMod q) (r : ZMod q), inv_mul_cancel_right₀ hpr]
  · intro h
    have : (u : ZMod q) = (((x - x % (p : ℤ)) : ℤ) : ZMod q) * ((p * r : ℕ) : ZMod q)⁻¹ := by
      push_cast at h hpr ⊢
      rw [← h, mul_assoc, mul_assoc, ← mul_assoc (p : ZMod q), mul_inv_cancel₀ hpr, mul_one]
    unfold dtU; rw [← this, hval]

lemma dtU_spec {p q r : ℕ} (hp : 1 ≤ p) (hq : q.Prime) (hcop : Nat.Coprime p q)
    (hpr : ((p * r : ℕ) : ZMod q) ≠ 0) (x : ℤ) {u : ℕ} (hu' : u < q) :
    (x - (u * p * r : ℕ)) % ((p * q : ℕ) : ℤ) < p ↔ u = dtU p q r x := by
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp
  have hq0 : (0 : ℤ) < q := by exact_mod_cast hq.pos
  have hpq0 : (0 : ℤ) < ((p * q : ℕ) : ℤ) := by push_cast; positivity
  have hIC : IsCoprime (p : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.2 hcop
  have hxp0 := Int.emod_nonneg x hp0.ne'
  have hxp1 := Int.emod_lt_of_pos x hp0
  have hpdvd : (p : ℤ) ∣ x - (u * p * r : ℕ) - x % p := by
    have h1 : (p : ℤ) ∣ x - x % p := dt_dvd_sub_emod _ _
    have h2 : (p : ℤ) ∣ ((u * p * r : ℕ) : ℤ) := ⟨u * r, by push_cast; ring⟩
    rw [show x - (u * p * r : ℕ) - x % p = (x - x % p) - ((u * p * r : ℕ) : ℤ) by ring]
    exact dvd_sub h1 h2
  rw [dtU_char hq hpr x hu']
  set y := x - ((u * p * r : ℕ) : ℤ)
  set k := y % ((p * q : ℕ) : ℤ)
  have hk0 : 0 ≤ k := Int.emod_nonneg _ hpq0.ne'
  have hpq_le : (p : ℤ) ≤ ((p * q : ℕ) : ℤ) := by
    push_cast; nlinarith
  constructor
  · intro hk
    -- k ≡ y (mod pq), so k ≡ x (mod p), so k = x % p
    have hdk : ((p * q : ℕ) : ℤ) ∣ y - k := dt_dvd_sub_emod _ _
    have hdp : (p : ℤ) ∣ y - k := dvd_trans ⟨q, by push_cast; ring⟩ hdk
    have hdq : (q : ℤ) ∣ y - k := dvd_trans ⟨p, by push_cast; ring⟩ hdk
    have hkx : k = x % p := by
      have h3 : (p : ℤ) ∣ k - x % p := by
        have := dvd_sub hpdvd hdp
        rw [show y - x % p - (y - k) = k - x % p by ring] at this; exact this
      obtain ⟨t, ht⟩ := h3
      have : t = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · have : p * t ≤ -(p : ℤ) := by nlinarith
          omega
        · have : (p : ℤ) ≤ p * t := by nlinarith
          omega
      rw [this, mul_zero] at ht; omega
    rw [hkx] at hdq; exact hdq
  · intro hdq
    have hdpq : ((p * q : ℕ) : ℤ) ∣ y - x % p := by
      push_cast; exact hIC.mul_dvd hpdvd hdq
    have : k = x % p := by
      have h1 := (Int.modEq_iff_dvd.2 hdpq)
      unfold Int.ModEq at h1
      rw [show k = y % ((p * q : ℕ) : ℤ) from rfl, ← h1]
      exact Int.emod_eq_of_lt hxp0 (by omega)
    omega

lemma dtU_congr {p q r : ℕ} {x y : ℤ} (h : ((p * q : ℕ) : ℤ) ∣ x - y) : dtU p q r x = dtU p q r y := by
  have hp : (p : ℤ) ∣ x - y := dvd_trans ⟨q, by push_cast; ring⟩ h
  have hq : (q : ℤ) ∣ x - y := dvd_trans ⟨p, by push_cast; ring⟩ h
  have e1 : x % (p : ℤ) = y % p :=
    Int.modEq_iff_dvd.2 (by rw [← neg_sub]; exact (dvd_neg).2 hp)
  unfold dtU
  congr 2
  rw [e1, ZMod.intCast_eq_intCast_iff_dvd_sub]
  rw [show y - y % ↑p - (x - y % ↑p) = -(x - y) by ring]; exact (dvd_neg).2 hq

/-- [v] of Definition 3.1 (v ∈ ℤ). -/
def dtbr (p q r : ℕ) (i v : ℤ) : ℕ := dtU p q r (i - v * q * r - q)

/-- Lemma 3.2: χ(up + vq) = [u = [v]] − [u = [v − r*]] for 0 ≤ u < q. -/
lemma dtχ_at {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hrq : r ≠ q)
    (hrp : r ≠ p) (i v : ℤ) {u : ℕ} (hu : u < q) :
    dtχ p q r i ((u * p : ℕ) + v * q)
      = (if u = dtbr p q r i v then 1 else 0)
        - (if u = dtbr p q r i (v - dtinv p r) then 1 else 0) := by
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 hpq
  have hpr : ((p * r : ℕ) : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    rcases (Nat.Prime.dvd_mul hq).1 h with h | h
    · exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).1 h).symm
    · exact hrq ((Nat.prime_dvd_prime_iff_eq hq hr).1 h).symm
  have s1 := dtU_spec hp.one_lt.le hq hcop hpr (i - v * q * r - q) hu
  have s2 := dtU_spec hp.one_lt.le hq hcop hpr (i - v * q * r) hu
  -- [v − r*] equals dtU (i − v q r)
  have hR : dtbr p q r i (v - dtinv p r) = dtU p q r (i - v * q * r) := by
    unfold dtbr
    apply dtU_congr
    -- (i − (v − R) q r − q) − (i − v q r) = q (R r − 1)
    haveI := Fact.mk hp
    have hRr : (p : ℤ) ∣ (dtinv p r : ℤ) * r - 1 := by
      have h0 : (r : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        exact dt_not_dvd hp hr hrp
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      unfold dtinv
      rw [ZMod.natCast_zmod_val, inv_mul_cancel₀ h0, sub_self]
    obtain ⟨t, ht⟩ := hRr
    refine ⟨t, ?_⟩
    push_cast
    linear_combination (q : ℤ) * ht
  unfold dtχ
  rw [hR]
  have e1 : i - (((u * p : ℕ) : ℤ) + v * q) * r - q = (i - v * q * r - q) - ((u * p * r : ℕ) : ℤ) := by
    push_cast; ring
  have e2 : i - (((u * p : ℕ) : ℤ) + v * q) * r = (i - v * q * r) - ((u * p * r : ℕ) : ℤ) := by
    push_cast; ring
  rw [e1, e2]
  unfold dtbr
  by_cases c1 : u = dtU p q r (i - v * q * r - q)
  · rw [if_pos (s1.2 c1), if_pos c1]
    by_cases c2 : u = dtU p q r (i - v * q * r)
    · rw [if_pos (s2.2 c2), if_pos c2]
    · rw [if_neg (fun h => c2 (s2.1 h)), if_neg c2]
  · rw [if_neg (fun h => c1 (s1.1 h)), if_neg c1]
    by_cases c2 : u = dtU p q r (i - v * q * r)
    · rw [if_pos (s2.2 c2), if_pos c2]
    · rw [if_neg (fun h => c2 (s2.1 h)), if_neg c2]
/-- Lam–Leung, polynomial form. If r*p + s*q = p*q + 1 with r ≤ q, s ≤ p, then
 (A·X^{pq} − B)·(X^p − 1)(X^q − 1) = X^{pq}·(X^{pq} − 1)(X − 1), where
 A = (Σ_{i<r} X^{ip})(Σ_{j<s} X^{jq}) and B = (Σ_{r≤i<q} X^{ip})(Σ_{s≤j<p} X^{jq}). -/
lemma dt_lamleung_identity {R : Type*} [CommRing R] {p q r s : ℕ} (hrq : r ≤ q) (hsp : s ≤ p)
    (h : r * p + s * q = p * q + 1) :
    ((∑ i ∈ range r, (X : R[X]) ^ (i * p)) * (∑ j ∈ range s, (X : R[X]) ^ (j * q)) * X ^ (p * q)
      - (∑ i ∈ Ico r q, (X : R[X]) ^ (i * p)) * (∑ j ∈ Ico s p, (X : R[X]) ^ (j * q)))
      * ((X ^ p - 1) * (X ^ q - 1))
      = X ^ (p * q) * ((X ^ (p * q) - 1) * (X - 1)) := by
  have gA : (∑ i ∈ range r, (X : R[X]) ^ (i * p)) * (X ^ p - 1) = X ^ (r * p) - 1 := by
    have := geom_sum_mul ((X : R[X]) ^ p) r
    simpa [← pow_mul, mul_comm] using this
  have gB : (∑ j ∈ range s, (X : R[X]) ^ (j * q)) * (X ^ q - 1) = X ^ (s * q) - 1 := by
    have := geom_sum_mul ((X : R[X]) ^ q) s
    simpa [← pow_mul, mul_comm] using this
  have gC : (∑ i ∈ Ico r q, (X : R[X]) ^ (i * p)) * (X ^ p - 1) = X ^ (q * p) - X ^ (r * p) := by
    have := geom_sum_Ico_mul ((X : R[X]) ^ p) hrq
    simpa [← pow_mul, mul_comm] using this
  have gD : (∑ j ∈ Ico s p, (X : R[X]) ^ (j * q)) * (X ^ q - 1) = X ^ (p * q) - X ^ (s * q) := by
    have := geom_sum_Ico_mul ((X : R[X]) ^ q) hsp
    simpa [← pow_mul, mul_comm] using this
  have hx : (X : R[X]) ^ (r * p) * X ^ (s * q) = X ^ (p * q) * X := by
    rw [← pow_add, h, pow_succ]
  have e : ((∑ i ∈ range r, (X : R[X]) ^ (i * p)) * (∑ j ∈ range s, (X : R[X]) ^ (j * q)) * X ^ (p * q)
      - (∑ i ∈ Ico r q, (X : R[X]) ^ (i * p)) * (∑ j ∈ Ico s p, (X : R[X]) ^ (j * q)))
      * ((X ^ p - 1) * (X ^ q - 1))
      = ((∑ i ∈ range r, (X : R[X]) ^ (i * p)) * (X ^ p - 1)) *
          ((∑ j ∈ range s, (X : R[X]) ^ (j * q)) * (X ^ q - 1)) * X ^ (p * q)
        - ((∑ i ∈ Ico r q, (X : R[X]) ^ (i * p)) * (X ^ p - 1)) *
          ((∑ j ∈ Ico s p, (X : R[X]) ^ (j * q)) * (X ^ q - 1)) := by ring
  rw [e, gA, gB, gC, gD, mul_comm q p]
  linear_combination (X ^ (p * q) - 1 : R[X]) * hx

/-- coefficient of a product of two geometric-type sums. -/
lemma dt_coeff_double_sum (I J : Finset ℕ) (p q k : ℕ) :
    ((∑ i ∈ I, (X : ℤ[X]) ^ (i * p)) * (∑ j ∈ J, (X : ℤ[X]) ^ (j * q))).coeff k
      = ((I ×ˢ J).filter (fun ij => ij.1 * p + ij.2 * q = k)).card := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product', finsetSum_coeff]
  simp_rw [← pow_add, coeff_X_pow]
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl (fun ij _ => ?_)
  split_ifs <;> simp_all [eq_comm]

/-- uniqueness: two representations i p + j q with i, i' < q coincide (p, q coprime). -/
lemma dt_rep_unique {p q i j i' j' : ℕ} (hcop : Nat.Coprime p q) (hi : i < q) (hi' : i' < q)
    (h : i * p + j * q = i' * p + j' * q) : i = i' ∧ j = j' := by
  have hq : 0 < q := by omega
  have hmod : i * p % q = i' * p % q := by
    have := congrArg (· % q) h; simpa [Nat.add_mul_mod_self_right] using this
  have hii : i % q = i' % q := by
    have h1 : (i : ZMod q) * p = (i' : ZMod q) * p := by
      have := (ZMod.natCast_eq_natCast_iff' (i * p) (i' * p) q).2 hmod
      push_cast at this; exact this
    have hu : IsUnit ((p : ZMod q)) := (ZMod.isUnit_iff_coprime p q).2 hcop
    have := hu.mul_left_inj.1 h1
    exact (ZMod.natCast_eq_natCast_iff' i i' q).1 this
  rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hi'] at hii
  subst hii
  refine ⟨rfl, ?_⟩
  have : j * q = j' * q := by omega
  exact Nat.eq_of_mul_eq_mul_right hq this

lemma dt_card_filter_le_one {p q k : ℕ} (hcop : Nat.Coprime p q) (I J : Finset ℕ)
    (hI : ∀ i ∈ I, i < q) :
    ((I ×ˢ J).filter (fun ij => ij.1 * p + ij.2 * q = k)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [Finset.mem_filter, Finset.mem_product] at ha hb
  obtain ⟨h1, h2⟩ := dt_rep_unique hcop (hI _ ha.1.1) (hI _ hb.1.1) (ha.2.trans hb.2.symm)
  exact Prod.ext h1 h2

/-- Brick 2 (Lam–Leung). With r p + s q = p q + 1, r ≤ q, s ≤ p, the k-th coefficient of Φ_pq is
#{i<r, j<s : ip + jq = k} − #{r≤i<q, s≤j<p : ip + jq = k + pq}; each count is 0 or 1. -/
theorem dt_lamleung_coeff {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hrq : r ≤ q) (hsp : s ≤ p) (h : r * p + s * q = p * q + 1) (k : ℕ) :
    (cyclotomic (p * q) ℤ).coeff k
      = (((range r ×ˢ range s).filter (fun ij => ij.1 * p + ij.2 * q = k)).card : ℤ)
        - (((Ico r q ×ˢ Ico s p).filter (fun ij => ij.1 * p + ij.2 * q = k + p * q)).card : ℤ) := by
  set A := (∑ i ∈ range r, (X : ℤ[X]) ^ (i * p)) * (∑ j ∈ range s, (X : ℤ[X]) ^ (j * q))
  set B := (∑ i ∈ Ico r q, (X : ℤ[X]) ^ (i * p)) * (∑ j ∈ Ico s p, (X : ℤ[X]) ^ (j * q))
  have hne : ((X : ℤ[X]) ^ p - 1) * (X ^ q - 1) ≠ 0 := by
    refine mul_ne_zero ?_ ?_
    · exact X_pow_sub_C_ne_zero hp.pos 1
    · exact X_pow_sub_C_ne_zero hq.pos 1
  have key : cyclotomic (p * q) ℤ * X ^ (p * q) = A * X ^ (p * q) - B := by
    apply mul_right_cancel₀ hne
    rw [dt_lamleung_identity hrq hsp h, mul_comm (cyclotomic (p * q) ℤ), mul_assoc,
      dt_cyclotomic_pq_mul hp hq hpq ℤ]
  have := congrArg (fun f => f.coeff (k + p * q)) key
  simp only [coeff_sub, coeff_mul_X_pow] at this
  rw [this, dt_coeff_double_sum, dt_coeff_double_sum]
/-- Paper Lemma 2.4: inverses r = p⁻¹ mod q, s = q⁻¹ mod p satisfy r p + s q = p q + 1. -/
lemma dt_bezout_pq {p q : ℕ} (hcop : Nat.Coprime p q) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    ∃ r s, 1 ≤ r ∧ r < q ∧ 1 ≤ s ∧ s < p ∧ r * p + s * q = p * q + 1 := by
  have : NeZero q := ⟨by omega⟩
  have : NeZero p := ⟨by omega⟩
  have hu : IsUnit (p : ZMod q) := (ZMod.isUnit_iff_coprime p q).2 hcop
  have hv : IsUnit (q : ZMod p) := (ZMod.isUnit_iff_coprime q p).2 hcop.symm
  set r := ((p : ZMod q)⁻¹).val with hr
  set s := ((q : ZMod p)⁻¹).val with hs
  have hrq : r < q := ZMod.val_lt _
  have hsp : s < p := ZMod.val_lt _
  have h1 : ((r * p + s * q : ℕ) : ZMod q) = 1 := by
    push_cast; rw [hr, ZMod.natCast_zmod_val, ZMod.natCast_self, mul_zero, add_zero,
      ZMod.inv_mul_of_unit _ hu]
  have h2 : ((r * p + s * q : ℕ) : ZMod p) = 1 := by
    push_cast; rw [hs, ZMod.natCast_zmod_val, ZMod.natCast_self, mul_zero, zero_add,
      ZMod.inv_mul_of_unit _ hv]
  have m1 : r * p + s * q ≡ 1 [MOD q] := by
    rw [← ZMod.natCast_eq_natCast_iff]; simpa using h1
  have m2 : r * p + s * q ≡ 1 [MOD p] := by
    rw [← ZMod.natCast_eq_natCast_iff]; simpa using h2
  have m : r * p + s * q ≡ 1 [MOD p * q] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).1 ⟨m2, m1⟩
  have r1 : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · exfalso
      have : s * q ≡ 1 [MOD q] := by simpa [h0] using m1
      have := this.symm.trans (Nat.modEq_zero_iff_dvd.2 (dvd_mul_left q s))
      have := Nat.ModEq.dvd this.symm
      simp at this
      have : (q : ℤ) ∣ 1 := by simpa using this
      have := Int.eq_one_of_dvd_one (by omega) this; omega
    · exact h0
  have s1 : 1 ≤ s := by
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · exfalso
      have : r * p ≡ 1 [MOD p] := by simpa [h0] using m2
      have := this.symm.trans (Nat.modEq_zero_iff_dvd.2 (dvd_mul_left p r))
      have := Nat.ModEq.dvd this.symm
      have : (p : ℤ) ∣ 1 := by simpa using this
      have := Int.eq_one_of_dvd_one (by omega) this; omega
    · exact h0
  refine ⟨r, s, r1, hrq, s1, hsp, ?_⟩
  have hlt : r * p + s * q < 2 * (p * q) := by nlinarith
  have hgt : 1 < r * p + s * q := by nlinarith
  have hmod := m
  unfold Nat.ModEq at hmod
  have hpq1 : 1 < p * q := by nlinarith
  rw [Nat.mod_eq_of_lt hpq1] at hmod
  have := Nat.div_add_mod (r * p + s * q) (p * q)
  rw [hmod] at this
  have hd : (r * p + s * q) / (p * q) = 1 := by
    have h3 : (r * p + s * q) / (p * q) < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; linarith
    have h4 : 0 < (r * p + s * q) / (p * q) := by
      rcases Nat.eq_zero_or_pos ((r * p + s * q) / (p * q)) with h | h
      · rw [h] at this; omega
      · exact h
    omega
  rw [hd] at this; linarith

/-- p*_q = p⁻¹ mod q. -/
def dtPP (p q : ℕ) : ℕ := ((p : ZMod q)⁻¹).val

lemma dt_bezout_PQ {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    dtPP p q * p + dtinv p q * q = p * q + 1 ∧ dtPP p q ≤ q ∧ dtinv p q ≤ p := by
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 hpq
  obtain ⟨r0, s0, h1, h2, h3, h4, h5⟩ := dt_bezout_pq hcop hp.two_le hq.two_le
  haveI := Fact.mk hp; haveI := Fact.mk hq
  have hr0 : r0 = dtPP p q := by
    have hp0 : (p : ZMod q) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]; exact dt_not_dvd hq hp hpq
    have : (r0 : ZMod q) * p = 1 := by
      have := congrArg (fun n : ℕ => (n : ZMod q)) h5
      push_cast at this; simpa [ZMod.natCast_self] using this
    unfold dtPP
    rw [show ((p : ZMod q)⁻¹) = (r0 : ZMod q) from (eq_inv_of_mul_eq_one_left this).symm,
      ZMod.val_natCast, Nat.mod_eq_of_lt h2]
  have hs0 : s0 = dtinv p q := by
    have hq0 : (q : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]; exact dt_not_dvd hp hq (Ne.symm hpq)
    have : (s0 : ZMod p) * q = 1 := by
      have := congrArg (fun n : ℕ => (n : ZMod p)) h5
      push_cast at this; simpa [ZMod.natCast_self] using this
    unfold dtinv
    rw [show ((q : ZMod p)⁻¹) = (s0 : ZMod p) from (eq_inv_of_mul_eq_one_left this).symm,
      ZMod.val_natCast, Nat.mod_eq_of_lt h4]
  subst hr0; subst hs0
  exact ⟨h5, h2.le, h4.le⟩

lemma dtχ_m_periodic (p q r : ℕ) (i m t : ℤ) :
    dtχ p q r i (m + t * ((p * q : ℕ) : ℤ)) = dtχ p q r i m := by
  unfold dtχ
  rw [show i - (m + t * ((p * q : ℕ) : ℤ)) * r - q = (i - m * r - q) + (-(t * r)) * ((p * q : ℕ) : ℤ) by ring,
    show i - (m + t * ((p * q : ℕ) : ℤ)) * r = (i - m * r) + (-(t * r)) * ((p * q : ℕ) : ℤ) by ring,
    Int.add_mul_emod_self_right, Int.add_mul_emod_self_right]

lemma dt_fiber_sum {α : Type*} [DecidableEq α] (A : Finset α) (f : α → ℕ) (L : ℕ)
    (hf : ∀ x ∈ A, f x < L) (G : ℕ → ℤ) :
    ∑ m ∈ range L, ((A.filter (fun x => f x = m)).card : ℤ) * G m = ∑ x ∈ A, G (f x) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := range L)
    (fun x hx => Finset.mem_range.2 (hf x hx))]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.1 hx).2]), Finset.sum_const,
    nsmul_eq_mul]

lemma dt_sum_ind (s : Finset ℕ) (b : ℕ) (H : ℕ → ℤ) :
    ∑ u ∈ s, (if u = b then H u else 0) = if b ∈ s then H b else 0 := by
  rw [Finset.sum_ite_eq']

/-- Decomposition of Σ_m a_pq(m) F(m) χ_i(m) into the contributions of v ∈ [0, p)
(Lemma 3.3 in sum form). -/
theorem dt_decomp {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q)
    (hrq : r ≠ q) (hrp : r ≠ p) (i : ℤ) (F : ℤ → ℤ) :
    ∑ m ∈ range (p * q), (cyclotomic (p * q) ℤ).coeff m * (F m * dtχ p q r i m)
      = ∑ v ∈ range (dtinv p q),
          ((if dtbr p q r i v < dtPP p q then F ((dtbr p q r i v * p : ℕ) + (v : ℤ) * q) else 0)
            - (if dtbr p q r i (v - dtinv p r) < dtPP p q
                then F ((dtbr p q r i (v - dtinv p r) * p : ℕ) + (v : ℤ) * q) else 0))
        - ∑ v ∈ Ico (dtinv p q) p,
          ((if dtPP p q ≤ dtbr p q r i v
              then F ((dtbr p q r i v * p : ℕ) + (v : ℤ) * q - ((p * q : ℕ) : ℤ)) else 0)
            - (if dtPP p q ≤ dtbr p q r i (v - dtinv p r)
                then F ((dtbr p q r i (v - dtinv p r) * p : ℕ) + (v : ℤ) * q - ((p * q : ℕ) : ℤ))
                else 0)) := by
  obtain ⟨hB, hPq, hQp⟩ := dt_bezout_PQ hp hq hpq
  set P := dtPP p q
  set Q := dtinv p q
  set G : ℕ → ℤ := fun m => F m * dtχ p q r i m
  have hp2 := hp.two_le; have hq2 := hq.two_le
  have hlam := dt_lamleung_coeff hp hq hpq hPq hQp hB
  simp_rw [hlam, sub_mul]
  rw [Finset.sum_sub_distrib]
  -- part A
  have hA : ∑ m ∈ range (p * q),
      (((range P ×ˢ range Q).filter (fun ij => ij.1 * p + ij.2 * q = m)).card : ℤ) * G m
      = ∑ x ∈ range P ×ˢ range Q, G (x.1 * p + x.2 * q) := by
    apply dt_fiber_sum
    intro x hx
    simp only [Finset.mem_product, Finset.mem_range] at hx
    have h1 : x.1 * p ≤ (P - 1) * p := Nat.mul_le_mul_right p (by omega)
    have h2 : x.2 * q ≤ (Q - 1) * q := Nat.mul_le_mul_right q (by omega)
    have h3 : (P - 1) * p + (Q - 1) * q + p + q = P * p + Q * q := by
      have : P = (P - 1) + 1 := by omega
      have : Q = (Q - 1) + 1 := by omega
      nlinarith
    omega
  -- part B
  have hB' : ∀ m, ((Ico P q ×ˢ Ico Q p).filter (fun ij => ij.1 * p + ij.2 * q = m + p * q))
      = (Ico P q ×ˢ Ico Q p).filter (fun ij => ij.1 * p + ij.2 * q - p * q = m) := by
    intro m
    apply Finset.filter_congr
    intro x hx
    simp only [Finset.mem_product, Finset.mem_Ico] at hx
    have h1 : P * p ≤ x.1 * p := Nat.mul_le_mul_right p hx.1.1
    have h2 : Q * q ≤ x.2 * q := Nat.mul_le_mul_right q hx.2.1
    omega
  have hBs : ∑ m ∈ range (p * q),
      (((Ico P q ×ˢ Ico Q p).filter (fun ij => ij.1 * p + ij.2 * q = m + p * q)).card : ℤ) * G m
      = ∑ x ∈ Ico P q ×ˢ Ico Q p, G (x.1 * p + x.2 * q - p * q) := by
    simp_rw [hB']
    apply dt_fiber_sum
    intro x hx
    simp only [Finset.mem_product, Finset.mem_Ico] at hx
    have h1 : x.1 * p ≤ (q - 1) * p := Nat.mul_le_mul_right p (by omega)
    have h2 : x.2 * q ≤ (p - 1) * q := Nat.mul_le_mul_right q (by omega)
    have h3 : (q - 1) * p + p = q * p := by
      have : q = (q - 1) + 1 := by omega
      nlinarith
    have h4 : (p - 1) * q + q = p * q := by
      have : p = (p - 1) + 1 := by omega
      nlinarith
    have : q * p = p * q := mul_comm q p
    omega
  rw [hA, hBs, Finset.sum_product, Finset.sum_product, Finset.sum_comm,
    Finset.sum_comm (s := Ico P q)]
  congr 1
  · refine Finset.sum_congr rfl (fun v hv => ?_)
    have hu : ∀ u ∈ range P, G (u * p + v * q)
        = (if u = dtbr p q r i v then F ((dtbr p q r i v * p : ℕ) + (v : ℤ) * q) else 0)
          - (if u = dtbr p q r i (v - dtinv p r)
              then F ((dtbr p q r i (v - dtinv p r) * p : ℕ) + (v : ℤ) * q) else 0) := by
      intro u hu
      have hu' : u < q := by have := Finset.mem_range.1 hu; omega
      simp only [G]
      have e : (((u * p + v * q : ℕ)) : ℤ) = ((u * p : ℕ) : ℤ) + (v : ℤ) * q := by push_cast; ring
      rw [e, dtχ_at hp hq hr hpq hrq hrp i v hu']
      split_ifs with h1 h2 h2
      · rw [← h1, ← h2]; ring
      all_goals (subst_vars; ring)
    rw [Finset.sum_congr rfl hu, Finset.sum_sub_distrib, dt_sum_ind, dt_sum_ind]
    simp only [Finset.mem_range]
  · refine Finset.sum_congr rfl (fun v hv => ?_)
    have hv' := Finset.mem_Ico.1 hv
    haveI : NeZero q := ⟨hq.ne_zero⟩
    have hu : ∀ u ∈ Ico P q, G (u * p + v * q - p * q)
        = (if u = dtbr p q r i v
            then F ((dtbr p q r i v * p : ℕ) + (v : ℤ) * q - ((p * q : ℕ) : ℤ)) else 0)
          - (if u = dtbr p q r i (v - dtinv p r)
              then F ((dtbr p q r i (v - dtinv p r) * p : ℕ) + (v : ℤ) * q - ((p * q : ℕ) : ℤ))
              else 0) := by
      intro u hu
      have hu2 := Finset.mem_Ico.1 hu
      simp only [G]
      have h1 : P * p ≤ u * p := Nat.mul_le_mul_right p hu2.1
      have h2 : Q * q ≤ v * q := Nat.mul_le_mul_right q hv'.1
      have e : (((u * p + v * q - p * q : ℕ)) : ℤ)
          = (((u * p : ℕ) : ℤ) + (v : ℤ) * q) + (-1) * ((p * q : ℕ) : ℤ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [e, dtχ_m_periodic, dtχ_at hp hq hr hpq hrq hrp i v hu2.2]
      split_ifs with h1 h2 h2
      · rw [← h1, ← h2]; push_cast; ring
      all_goals (subst_vars; push_cast; ring)
    rw [Finset.sum_congr rfl hu, Finset.sum_sub_distrib, dt_sum_ind, dt_sum_ind]
    simp only [Finset.mem_Ico, dtU_lt, dtbr, and_true]
    rfl

/-! ## Brick 7c: the sets S, P±, N and Lemma 3.8 -/

section Sets
variable (p q r : ℕ) (i : ℤ) (j : ℕ)

/-- [v] and [v − r*]. -/
def dtb0 (v : ℕ) : ℕ := dtbr p q r i v
def dtb1 (v : ℕ) : ℕ := dtbr p q r i ((v : ℤ) - dtinv p r)

/-- U_v = −1: v contributes an uncancelled −1 to Σ_{m ≥ j}. -/
def dtUm (v : ℕ) : Prop :=
  (v < dtinv p q ∧ dtb1 p q r i v < dtPP p q ∧ (j : ℤ) ≤ (dtb1 p q r i v * p : ℕ) + (v : ℤ) * q ∧
      ¬ (dtb0 p q r i v < dtPP p q ∧ (j : ℤ) ≤ (dtb0 p q r i v * p : ℕ) + (v : ℤ) * q))
  ∨ (dtinv p q ≤ v ∧ dtPP p q ≤ dtb0 p q r i v ∧
      (j : ℤ) ≤ (dtb0 p q r i v * p : ℕ) + (v : ℤ) * q - ((p * q : ℕ) : ℤ) ∧
      ¬ (dtPP p q ≤ dtb1 p q r i v ∧
        (j : ℤ) ≤ (dtb1 p q r i v * p : ℕ) + (v : ℤ) * q - ((p * q : ℕ) : ℤ)))

/-- L_v = +1: v contributes an uncancelled +1 to Σ_{m < j}. -/
def dtLp (v : ℕ) : Prop :=
  (v < dtinv p q ∧ dtb0 p q r i v < dtPP p q ∧ (dtb0 p q r i v * p : ℕ) + (v : ℤ) * q < j ∧
      ¬ (dtb1 p q r i v < dtPP p q ∧ (dtb1 p q r i v * p : ℕ) + (v : ℤ) * q < j))
  ∨ (dtinv p q ≤ v ∧ dtPP p q ≤ dtb1 p q r i v ∧
      (dtb1 p q r i v * p : ℕ) + (v : ℤ) * q - ((p * q : ℕ) : ℤ) < j ∧
      ¬ (dtPP p q ≤ dtb0 p q r i v ∧
        (dtb0 p q r i v * p : ℕ) + (v : ℤ) * q - ((p * q : ℕ) : ℤ) < j))

end Sets

open Classical in
theorem dt_upper_sum_ge {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q)
    (hrq : r ≠ q) (hrp : r ≠ p) (i : ℤ) (j : ℕ) :
    -(((range p).filter (dtUm p q r i j)).card : ℤ)
      ≤ ∑ m ∈ range (p * q), (cyclotomic (p * q) ℤ).coeff m
          * ((if (j : ℤ) ≤ (m : ℤ) then 1 else 0) * dtχ p q r i m) := by
  rw [dt_decomp hp hq hr hpq hrq hrp i (fun x => if (j : ℤ) ≤ x then 1 else 0)]
  obtain ⟨_, _, hQp⟩ := dt_bezout_PQ hp hq hpq
  rw [Finset.card_filter, Nat.cast_sum, ← Finset.sum_range_add_sum_Ico _ hQp, neg_add,
    ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  apply add_le_add
  · apply Finset.sum_le_sum
    intro v hv
    have hv' := Finset.mem_range.1 hv
    unfold dtUm dtb0 dtb1
    split_ifs <;> push_cast <;> omega
  · apply Finset.sum_le_sum
    intro v hv
    have hv' := Finset.mem_Ico.1 hv
    unfold dtUm dtb0 dtb1
    split_ifs <;> push_cast <;> omega

open Classical in
theorem dt_lower_sum_le {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q)
    (hrq : r ≠ q) (hrp : r ≠ p) (i : ℤ) (j : ℕ) :
    ∑ m ∈ range (p * q), (cyclotomic (p * q) ℤ).coeff m
          * ((if (m : ℤ) < (j : ℤ) then 1 else 0) * dtχ p q r i m)
      ≤ (((range p).filter (dtLp p q r i j)).card : ℤ) := by
  rw [dt_decomp hp hq hr hpq hrq hrp i (fun x => if x < (j : ℤ) then 1 else 0)]
  obtain ⟨_, _, hQp⟩ := dt_bezout_PQ hp hq hpq
  rw [Finset.card_filter, Nat.cast_sum, ← Finset.sum_range_add_sum_Ico _ hQp,
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  apply add_le_add
  · apply Finset.sum_le_sum
    intro v hv
    have hv' := Finset.mem_range.1 hv
    unfold dtLp dtb0 dtb1
    split_ifs <;> push_cast <;> omega
  · apply Finset.sum_le_sum
    intro v hv
    have hv' := Finset.mem_Ico.1 hv
    unfold dtLp dtb0 dtb1
    split_ifs <;> push_cast <;> omega

lemma dt_sum_extend {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (g : ℕ → ℤ) :
    ∑ m ∈ range ((cyclotomic (p * q) ℤ).natDegree + 1), (cyclotomic (p * q) ℤ).coeff m * g m
      = ∑ m ∈ range (p * q), (cyclotomic (p * q) ℤ).coeff m * g m := by
  have hlt : (cyclotomic (p * q) ℤ).natDegree < p * q := by
    rw [natDegree_cyclotomic]
    exact Nat.totient_lt _ (by have := Nat.mul_le_mul hp.two_le hq.two_le; omega)
  apply Finset.sum_subset
  · intro m hm; simp only [Finset.mem_range] at hm ⊢; omega
  · intro m _ hm
    simp only [Finset.mem_range, not_lt] at hm
    rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]

open Classical in
/-- **Lemma 3.8.** If a coefficient a_pqr(k) < −2p/3, then |S| − |N| > p/3. -/
theorem dt_lemma38 {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q)
    (hrq : r ≠ q) (hrp : r ≠ p) (k : ℕ)
    (hk : 3 * (cyclotomic (p * q * r) ℤ).coeff k + 2 * p < 0) :
    (p : ℤ) < 3 * ((((range p).filter (fun v => dtUm p q r k (k / r + 1) v ∧ dtLp p q r k (k / r + 1) v)).card : ℤ)
      - (((range p).filter (fun v => ¬ dtUm p q r k (k / r + 1) v ∧ ¬ dtLp p q r k (k / r + 1) v)).card : ℤ)) := by
  set j := k / r + 1
  set U := (range p).filter (dtUm p q r k j)
  set L := (range p).filter (dtLp p q r k j)
  have hc := dt_coeff_eq_PS hp hq hr hpq hrp hrq k
  rw [hc] at hk
  unfold dtPS at hk
  rw [dt_sum_extend hp hq] at hk
  have hup := dt_upper_sum_ge hp hq hr hpq hrq hrp k j
  have hlo := dt_lower_sum_le hp hq hr hpq hrq hrp k j
  have h0 := dt_zz0 hp hq hr hpq hrp hrq k
  rw [dt_sum_extend hp hq (fun m => dtχ p q r k m)] at h0
  have e1 : ∑ m ∈ range (p * q), (cyclotomic (p * q) ℤ).coeff m
        * ((if (j : ℤ) ≤ (m : ℤ) then 1 else 0) * dtχ p q r k m)
      = ∑ m ∈ range (p * q), (cyclotomic (p * q) ℤ).coeff m
        * (if j ≤ m then dtχ p q r k m else 0) := by
    refine Finset.sum_congr rfl (fun m _ => ?_)
    by_cases h : j ≤ m
    · rw [if_pos (by exact_mod_cast h), if_pos h]; ring
    · rw [if_neg (by exact_mod_cast h), if_neg h]; ring
  have e2 : ∑ m ∈ range (p * q), (cyclotomic (p * q) ℤ).coeff m
        * ((if (m : ℤ) < (j : ℤ) then 1 else 0) * dtχ p q r k m)
      + ∑ m ∈ range (p * q), (cyclotomic (p * q) ℤ).coeff m
        * (if j ≤ m then dtχ p q r k m else 0) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Eq.trans (Finset.sum_congr rfl (fun m _ => ?_)) h0
    by_cases h : j ≤ m
    · rw [if_neg (by push_cast; omega), if_pos h]; ring
    · rw [if_pos (by push_cast; omega), if_neg h]; ring
  rw [e1] at hup
  have hU : 2 * (p : ℤ) < 3 * U.card := by linarith
  have hL : 2 * (p : ℤ) < 3 * L.card := by linarith
  -- inclusion–exclusion
  have hS : (range p).filter (fun v => dtUm p q r k j v ∧ dtLp p q r k j v) = U ∩ L := by
    rw [Finset.filter_and]
  have hO : (range p).filter (fun v => ¬ dtUm p q r k j v ∧ ¬ dtLp p q r k j v)
      = (range p).filter (fun v => ¬ (dtUm p q r k j v ∨ dtLp p q r k j v)) := by
    apply Finset.filter_congr; intro v _; tauto
  have hUL : U ∪ L = (range p).filter (fun v => dtUm p q r k j v ∨ dtLp p q r k j v) := by
    rw [Finset.filter_or]
  have i1 := Finset.card_union_add_card_inter U L
  have i2 := Finset.card_filter_add_card_filter_not
    (s := range p) (fun v => dtUm p q r k j v ∨ dtLp p q r k j v)
  rw [hS, hO]
  rw [← hUL] at i2
  rw [Finset.card_range] at i2
  have : ((U ∩ L).card : ℤ) + (U ∪ L).card = U.card + L.card := by exact_mod_cast (by omega : (U ∩ L).card + (U ∪ L).card = U.card + L.card)
  have : ((U ∪ L).card : ℤ) + ((range p).filter (fun v => ¬ (dtUm p q r k j v ∨ dtLp p q r k j v))).card = p := by
    exact_mod_cast i2
  linarith
