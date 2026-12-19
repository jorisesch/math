import Math.NumberTheory.Cyclotomic.QuaternaryBound.Basic
import Math.NumberTheory.Cyclotomic.TernaryTwoThirds.Main

/-!
# A general bound for quaternary cyclotomic coefficients

Main result: `quaternary_bound`. For primes p < q < r < s, every coefficient a of Φ_pqrs
satisfies 3·|a| ≤ 2·p³·q.

The argument is Bzdęga's reduction (following Bateman–Pomerance–Vaughan) combined with
the 2p/3 bound `dt_two_thirds` for Φ_pqr:

* `quaternary_identity`: Φ_pqrs·(1 − X^pqr) = Φ_pqr(X^s)·Φ_pq·Φ_p(X^r)·(1 − X^qr);
* `coeff_expand_geom`: every coefficient of Φ_pqr(X^s)·(1 + X^pqr + X^2pqr + ⋯) is a single
  coefficient of Φ_pqr, since s is prime to pqr and pqr exceeds the degree of Φ_pqr;
* `lam_leung`: Φ_pq = A(a)·B(b) − X·A(q−a)·B(p−b) with A, B geometric sums in X^p, X^q
  and ap + bq = pq + 1, so the coefficients of Φ_pq have absolute sum 2ab − 1 ≤ pq/2.
-/

open Polynomial Finset

namespace QuaternaryBound

/-- The geometric sum 1 + X^d + X^2d + ⋯ + X^(d(m−1)). -/
noncomputable def geomP (d m : ℕ) : ℤ[X] := ∑ i ∈ range m, (X ^ d) ^ i

lemma geomP_mul (d m : ℕ) : geomP d m * (X ^ d - 1) = X ^ (d * m) - 1 := by
  rw [geomP, geom_sum_mul, ← pow_mul]

lemma nonneg_geomP (d m : ℕ) : Nonneg (geomP d m) :=
  nonneg_sum _ _ fun i _ => by rw [← pow_mul]; exact nonneg_X_pow _

lemma eval_geomP (d m : ℕ) : (geomP d m).eval 1 = m := by
  simp [geomP, eval_finsetSum]

lemma X_pow_sub_one_ne_zero' {d : ℕ} (hd : d ≠ 0) : (X : ℤ[X]) ^ d - 1 ≠ 0 := by
  intro h
  have := congrArg natDegree h
  rw [natDegree_sub_eq_left_of_natDegree_lt (by simpa using Nat.pos_of_ne_zero hd)] at this
  simp at this
  exact hd this

/-! ## The Lam–Leung form of Φ_pq -/

theorem lam_leung {p q a b a' b' : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : a + a' = q) (hb : b + b' = p) (h : a * p + b * q = p * q + 1) :
    cyclotomic (p * q) ℤ = geomP p a * geomP q b - X * (geomP p a' * geomP q b') := by
  have e1 : p * a = q * b' + 1 := by subst ha hb; nlinarith
  have e2 : q * b = p * a' + 1 := by subst ha hb; nlinarith
  have e3 : p * q = p * a' + q * b' + 1 := by subst ha hb; nlinarith
  have hD : ((X : ℤ[X]) ^ p - 1) * (X ^ q - 1) ≠ 0 :=
    mul_ne_zero (X_pow_sub_one_ne_zero' hp.ne_zero) (X_pow_sub_one_ne_zero' hq.ne_zero)
  refine mul_right_cancel₀ hD ?_
  rw [dt_cyclotomic_pq_mul hp hq hpq]
  calc ((X : ℤ[X]) ^ (p * q) - 1) * (X - 1)
      = (X ^ (p * a) - 1) * (X ^ (q * b) - 1) - X * ((X ^ (p * a') - 1) * (X ^ (q * b') - 1)) := by
        rw [e1, e2, e3, pow_add, pow_add, pow_add, pow_add]; ring
    _ = (geomP p a * (X ^ p - 1)) * (geomP q b * (X ^ q - 1))
          - X * ((geomP p a' * (X ^ p - 1)) * (geomP q b' * (X ^ q - 1))) := by
        rw [geomP_mul, geomP_mul, geomP_mul, geomP_mul]
    _ = _ := by ring

/-- Bézout numbers for the Lam–Leung form. -/
lemma exists_lam_leung {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    ∃ a b a' b' : ℕ, a + a' = q ∧ b + b' = p ∧ a * p + b * q = p * q + 1 := by
  have := Fact.mk hq
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 hpq
  set a := ((p : ZMod q)⁻¹).val with ha
  have haq : a < q := ZMod.val_lt _
  have hmod : a * p % q = 1 := by
    have hu : (p : ZMod q) * (p : ZMod q)⁻¹ = 1 :=
      ZMod.mul_inv_of_unit _ (ZMod.unitOfCoprime p hcop).isUnit
    have : ((a * p : ℕ) : ZMod q) = 1 := by
      push_cast; rw [ha, ZMod.natCast_zmod_val, mul_comm, hu]
    rw [← ZMod.val_natCast, this, ZMod.val_one]
  set c := a * p / q
  have hdiv : q * c + 1 = a * p := by
    have := Nat.div_add_mod (a * p) q; rw [hmod] at this; exact this
  have hcp : c < p := by
    by_contra hc
    push Not at hc
    have : q * p ≤ q * c := Nat.mul_le_mul_left q hc
    have : a * p < q * p := Nat.mul_lt_mul_of_pos_right haq hp.pos
    omega
  refine ⟨a, p - c, q - a, c, by omega, by omega, ?_⟩
  have hpc : (p - c) * q + c * q = p * q := by
    rw [← add_mul, Nat.sub_add_cancel hcp.le]
  nlinarith

/-- The absolute coefficient sum 2ab − 1 of Φ_pq is at most pq/2. -/
lemma lam_leung_count {p q a b a' b' : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ha : a + a' = q) (hb : b + b' = p) (h : a * p + b * q = p * q + 1) :
    2 * ((a * b : ℕ) + (a' * b' : ℕ) : ℤ) ≤ p * q := by
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  subst ha hb
  have h' : (a : ℤ) * (b + b') + b * (a + a') = (b + b') * (a + a') + 1 := by exact_mod_cast h
  push_cast
  have hsq : 0 ≤ ((a : ℤ) * (b + b') - b * (a + a')) ^ 2 := sq_nonneg _
  set P : ℤ := (b + b') * (a + a') with hP
  have hP4 : 4 ≤ P := by
    have : (2 : ℤ) ≤ b + b' := by exact_mod_cast hp2
    have : (2 : ℤ) ≤ a + a' := by exact_mod_cast hq2
    nlinarith
  -- (ap + bq)² − 4ab·pq = (ap − bq)², so 4ab·P ≤ (P + 1)²
  have key : 4 * (a * b) * P ≤ (P + 1) ^ 2 := by nlinarith
  have hab : (a : ℤ) * b + a' * b' = 2 * (a * b) - 1 := by nlinarith
  rw [hab]
  by_contra hc
  push Not at hc
  have : P + 3 ≤ 4 * (a * b) := by linarith
  nlinarith

/-! ## The four-prime identity -/

lemma expand_cyclotomic_prime {p : ℕ} (hp : p.Prime) (r : ℕ) :
    expand ℤ r (cyclotomic p ℤ) = geomP r p := by
  have := Fact.mk hp
  rw [cyclotomic_prime, geomP, map_sum]
  simp [expand_X]

theorem quaternary_identity {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (hpq : p < q) (hqr : q < r) (hrs : r < s) :
    cyclotomic (p * q * r * s) ℤ * (1 - X ^ (p * q * r)) =
      expand ℤ s (cyclotomic (p * q * r) ℤ) * cyclotomic (p * q) ℤ * geomP r p *
        (1 - X ^ (q * r)) := by
  have := Fact.mk hp
  have nq : ¬ q ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq hq hp).1 h; omega
  have nr : ¬ r ∣ p * q := fun h => by
    rcases (Nat.Prime.dvd_mul hr).1 h with h | h
    · have := (Nat.prime_dvd_prime_iff_eq hr hp).1 h; omega
    · have := (Nat.prime_dvd_prime_iff_eq hr hq).1 h; omega
  have ns : ¬ s ∣ p * q * r := fun h => by
    rcases (Nat.Prime.dvd_mul hs).1 h with h | h
    · rcases (Nat.Prime.dvd_mul hs).1 h with h | h
      · have := (Nat.prime_dvd_prime_iff_eq hs hp).1 h; omega
      · have := (Nat.prime_dvd_prime_iff_eq hs hq).1 h; omega
    · have := (Nat.prime_dvd_prime_iff_eq hs hr).1 h; omega
  have hS := cyclotomic_expand_eq_cyclotomic_mul hs ns ℤ
  have hR := cyclotomic_expand_eq_cyclotomic_mul hr nr ℤ
  have hQ := cyclotomic_expand_eq_cyclotomic_mul hq nq ℤ
  have hP := cyclotomic_prime_mul_X_sub_one ℤ p
  -- Φ_pqr·Φ_pq·Φ_p(X^r) = Φ_p(X^(qr))
  have h1 : cyclotomic (p * q * r) ℤ * cyclotomic (p * q) ℤ * geomP r p =
      expand ℤ (r * q) (cyclotomic p ℤ) := by
    rw [← expand_cyclotomic_prime hp, ← hR, ← map_mul, ← hQ, expand_expand]
  have h2 : expand ℤ (r * q) (cyclotomic p ℤ) * (X ^ (r * q) - 1) = X ^ (p * q * r) - 1 := by
    have := congrArg (expand ℤ (r * q)) hP
    simp only [map_mul, map_sub, expand_X, map_one, map_pow] at this
    rw [this, ← pow_mul]
    ring_nf
  rw [hS]
  linear_combination (-(cyclotomic (p * q * r * s) ℤ) * (1 - X ^ (q * r))) * h1
    + cyclotomic (p * q * r * s) ℤ * h2

/-! ## Coefficients of Φ_pqr(X^s)·(1 + X^pqr + ⋯) -/

/-- Each coefficient of f(X^s)·(1 + X^m + ⋯ + X^(m(L−1))) is 0 or one coefficient of f,
when s is prime to m and deg f < m. -/
theorem coeff_expand_geom_eq {m s : ℕ} (hs : 0 < s) (hcop : Nat.Coprime s m) {f : ℤ[X]}
    (hdeg : f.natDegree < m) (L t : ℕ) :
    (expand ℤ s f * geomP m L).coeff t = 0 ∨ ∃ j, (expand ℤ s f * geomP m L).coeff t = f.coeff j := by
  set E := expand ℤ s f
  rw [geomP, mul_sum, finsetSum_coeff]
  simp_rw [← pow_mul, coeff_mul_X_pow']
  refine sum_eq_zero_or_term _ _ (fun k _ => ?_) ?_
  · split_ifs
    · simp only [E, coeff_expand hs]
      split_ifs
      · exact Or.inr ⟨_, rfl⟩
      · exact Or.inl rfl
    · exact Or.inl rfl
  · -- two nonzero terms come from the same k
    have key : ∀ k1 k2, k1 ≤ k2 →
        (if m * k1 ≤ t then E.coeff (t - m * k1) else 0) ≠ 0 →
        (if m * k2 ≤ t then E.coeff (t - m * k2) else 0) ≠ 0 → k1 = k2 := by
      intro k1 k2 hk h1 h2
      split_ifs at h1 h2 with t1 t2 t2
      · simp only [E, coeff_expand hs] at h1 h2
        split_ifs at h1 h2 with d1 d2
        · obtain ⟨e, he⟩ : ∃ e, k2 = k1 + e := ⟨k2 - k1, by omega⟩
          subst he
          have hdiff : t - m * k1 = (t - m * (k1 + e)) + m * e := by
            rw [mul_add] at t2 ⊢; omega
          have hse : s ∣ e := by
            have : s ∣ m * e := by
              have := Nat.dvd_sub d1 d2
              rwa [hdiff, Nat.add_sub_cancel_left] at this
            exact hcop.dvd_of_dvd_mul_left this
          rcases Nat.eq_zero_or_pos e with he0 | he0
          · omega
          · exfalso
            have hle : s ≤ e := Nat.le_of_dvd he0 hse
            have : m ≤ (t - m * k1) / s := by
              rw [Nat.le_div_iff_mul_le hs]
              have : m * s ≤ m * e := Nat.mul_le_mul_left m hle
              omega
            exact h1 (coeff_eq_zero_of_natDegree_lt (by omega))
        all_goals simp_all
      all_goals simp_all
    intro i _ j _ hi hj
    rcases le_total i j with h | h
    · exact key i j h hi hj
    · exact (key j i h hj hi).symm

/-- Bound form of `coeff_expand_geom_eq`. -/
theorem coeff_expand_geom {m s : ℕ} (hs : 0 < s) (hcop : Nat.Coprime s m) {f : ℤ[X]}
    (hdeg : f.natDegree < m) {C : ℤ} (hC : ∀ j, |f.coeff j| ≤ C) (L t : ℕ) :
    |(expand ℤ s f * geomP m L).coeff t| ≤ C := by
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hC 0)
  rcases coeff_expand_geom_eq hs hcop hdeg L t with h | ⟨j, h⟩
  · rw [h]; simpa using hC0
  · rw [h]; exact hC j

/-! ## The bound -/

/-- **A general bound for four primes.** For primes p < q < r < s, every coefficient a of
Φ_pqrs satisfies 3·|a| ≤ 2·p³·q, i.e. A(pqrs) ≤ (2/3)·p³·q. -/
theorem quaternary_bound {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (hpq : p < q) (hqr : q < r) (hrs : r < s) (n : ℕ) :
    3 * |(cyclotomic (p * q * r * s) ℤ).coeff n| ≤ 2 * p ^ 3 * q := by
  set Φ := cyclotomic (p * q * r * s) ℤ
  set M := p * q * r with hM
  have hM1 : 1 < M := by
    have := Nat.mul_le_mul (Nat.mul_le_mul hp.two_le hq.two_le) hr.two_le
    rw [hM]; omega
  set L := n + 1
  -- Φ agrees with Φ·(1 − X^M)·(1 + X^M + ⋯) below degree M·L
  have hcoef : Φ.coeff n = (Φ * (1 - X ^ M) * geomP M L).coeff n := by
    have : Φ * (1 - X ^ M) * geomP M L = Φ - X ^ (M * L) * Φ := by
      linear_combination (-Φ) * geomP_mul M L
    have hL : ¬ M * L ≤ n := by
      have := Nat.le_mul_of_pos_left L (show 0 < M by omega); omega
    rw [this, coeff_sub, coeff_X_pow_mul']
    simp [hL]
  -- s is prime to pqr
  have hcop : Nat.Coprime s M := by
    rw [hM]
    refine Nat.Coprime.mul_right (Nat.Coprime.mul_right ?_ ?_) ?_
    all_goals exact (Nat.coprime_primes hs (by assumption)).2 (by omega)
  -- the bounded factor G
  set G := expand ℤ s (C 3 * cyclotomic M ℤ) * geomP M L with hGdef
  have hG : ∀ j, |G.coeff j| ≤ 2 * p := by
    intro j
    refine coeff_expand_geom hs.pos hcop ?_ (fun i => ?_) L j
    · calc (C 3 * cyclotomic M ℤ).natDegree ≤ (cyclotomic M ℤ).natDegree := natDegree_C_mul_le _ _
        _ < M := by rw [natDegree_cyclotomic]; exact Nat.totient_lt M hM1
    · rw [coeff_C_mul, abs_mul]
      simpa using dt_two_thirds hp hq hr hpq hqr i
  obtain ⟨a, b, a', b', ha, hb, hab⟩ := exists_lam_leung hp hq (by omega)
  set U := geomP p a * geomP q b
  set V := X * (geomP p a' * geomP q b')
  set Er := geomP r p
  have hU : Nonneg U := (nonneg_geomP _ _).mul (nonneg_geomP _ _)
  have hV : Nonneg V := by
    have := (nonneg_X_pow 1).mul ((nonneg_geomP p a').mul (nonneg_geomP q b'))
    simpa using this
  have hEr : Nonneg Er := nonneg_geomP _ _
  have hEr' : Nonneg ((X : ℤ[X]) ^ (q * r) * Er) := (nonneg_X_pow _).mul hEr
  have eU : U.eval 1 = (a * b : ℕ) := by simp [U, eval_geomP]
  have eV : V.eval 1 = (a' * b' : ℕ) := by simp [V, eval_geomP]
  have eEr : Er.eval 1 = p := eval_geomP _ _
  have eEr' : ((X : ℤ[X]) ^ (q * r) * Er).eval 1 = p := by simp [Er, eval_geomP]
  -- the decomposition
  have hdec : C 3 * (Φ * (1 - X ^ M) * geomP M L) =
      G * (U - V) * Er - G * (U - V) * (X ^ (q * r) * Er) := by
    rw [quaternary_identity hp hq hr hs hpq hqr hrs, lam_leung hp hq (by omega) ha hb hab]
    simp only [hGdef, map_mul, expand_C, U, V, Er]
    ring
  set K := G * (U - V)
  have hK : ∀ j, |K.coeff j| ≤ 2 * p * (a * b : ℕ) + 2 * p * (a' * b' : ℕ) := by
    intro j
    simp only [K, mul_sub, coeff_sub]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · simpa [eU] using coeff_mul_le hG hU j
    · simpa [eV] using coeff_mul_le hG hV j
  have h3 : 3 * Φ.coeff n = (K * Er).coeff n - (K * (X ^ (q * r) * Er)).coeff n := by
    rw [hcoef, ← coeff_C_mul, hdec, coeff_sub]
  have b1 := coeff_mul_le hK hEr n
  have b2 := coeff_mul_le hK hEr' n
  rw [eEr] at b1
  rw [eEr'] at b2
  have hcount := lam_leung_count hp hq ha hb hab
  have hp0 : (0 : ℤ) ≤ p := by positivity
  calc 3 * |Φ.coeff n| = |3 * Φ.coeff n| := by rw [abs_mul]; norm_num
    _ ≤ |(K * Er).coeff n| + |(K * (X ^ (q * r) * Er)).coeff n| := by
        rw [h3]; exact abs_sub _ _
    _ ≤ 2 * ((2 * p * (a * b : ℕ) + 2 * p * (a' * b' : ℕ)) * p) := by linarith
    _ = 2 * p ^ 2 * (2 * ((a * b : ℕ) + (a' * b' : ℕ) : ℤ)) := by ring
    _ ≤ 2 * p ^ 2 * (p * q) := by gcongr
    _ = 2 * p ^ 3 * q := by ring

end QuaternaryBound
