import Math.NumberTheory.Cyclotomic.QuaternaryBound.Main

/-!
# The constant 1/2 for four primes

Main result: `quaternary_bound_half`. For primes p < q < r < s, every coefficient a of Φ_pqrs
satisfies 2·|a| ≤ p³·q.

`quaternary_bound` bounds the factor Φ_pqr(X^s)/(1 − X^pqr) by the height 2p/3 of Φ_pqr and
then pays a factor 2 for 1 − X^qr. Here the two are taken together: a coefficient of
Φ_pqr(X^s)·(1 − X^qr)/(1 − X^pqr) is a difference of two numbers, each 0 or a coefficient of
Φ_pqr, so it is bounded by the diameter of Φ_pqr (largest minus smallest coefficient), which
is at most p (`ternary_diameter`, from Bzdęga's bounds `dt_bzdega_upper`, `dt_bzdega_lower`;
the statement is Bachman's).
-/

open Polynomial Finset

namespace QuaternaryBound

/-- Bachman's diameter bound: the coefficients of Φ_pqr lie in an interval [−lo, up] with
up + lo ≤ p. -/
theorem ternary_diameter {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hrp : r ≠ p) (hrq : r ≠ q) :
    ∃ up lo : ℕ, up + lo ≤ p ∧ ∀ n, (cyclotomic (p * q * r) ℤ).coeff n ≤ up ∧
      -(lo : ℤ) ≤ (cyclotomic (p * q * r) ℤ).coeff n := by
  have := Fact.mk hp
  have ha : dtA p q r r < p := dtA_lt q r _
  have hb : dtA p q r q < p := dtA_lt q r _
  have hU := dt_bzdega_upper hp hq hr hpq hrp hrq
  have hL := dt_bzdega_lower hp hq hr hpq hrp hrq
  refine ⟨_, _, ?_, fun n => ⟨hU n, neg_le.mp (hL n)⟩⟩
  clear hU hL
  generalize dtA p q r r = a at ha ⊢
  generalize dtA p q r q = b at hb ⊢
  split_ifs <;> omega

/-- **The constant 1/2 for four primes.** For primes p < q < r < s, every coefficient a of
Φ_pqrs satisfies 2·|a| ≤ p³·q, i.e. A(pqrs) ≤ p³·q/2. -/
theorem quaternary_bound_half {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (hpq : p < q) (hqr : q < r) (hrs : r < s) (n : ℕ) :
    2 * |(cyclotomic (p * q * r * s) ℤ).coeff n| ≤ p ^ 3 * q := by
  set Φ := cyclotomic (p * q * r * s) ℤ
  set M := p * q * r with hM
  have hM1 : 1 < M := by
    have := Nat.mul_le_mul (Nat.mul_le_mul hp.two_le hq.two_le) hr.two_le
    rw [hM]; omega
  set L := n + 1
  have hcoef : Φ.coeff n = (Φ * (1 - X ^ M) * geomP M L).coeff n := by
    have : Φ * (1 - X ^ M) * geomP M L = Φ - X ^ (M * L) * Φ := by
      linear_combination (-Φ) * geomP_mul M L
    have hL : ¬ M * L ≤ n := by
      have := Nat.le_mul_of_pos_left L (show 0 < M by omega); omega
    rw [this, coeff_sub, coeff_X_pow_mul']
    simp [hL]
  have hcop : Nat.Coprime s M := by
    rw [hM]
    refine Nat.Coprime.mul_right (Nat.Coprime.mul_right ?_ ?_) ?_
    all_goals exact (Nat.coprime_primes hs (by assumption)).2 (by omega)
  obtain ⟨up, lo, hul, hrange⟩ := ternary_diameter hp hq hr (by omega) (by omega) (by omega)
  -- G: each coefficient is 0 or a coefficient of Φ_pqr, so it lies in [−lo, up]
  set G := expand ℤ s (cyclotomic M ℤ) * geomP M L with hGdef
  have hG : ∀ j, G.coeff j ≤ up ∧ -(lo : ℤ) ≤ G.coeff j := by
    intro j
    have hdeg : (cyclotomic M ℤ).natDegree < M := by
      rw [natDegree_cyclotomic]; exact Nat.totient_lt M hM1
    rcases coeff_expand_geom_eq hs.pos hcop hdeg L j with h | ⟨i, h⟩
    · rw [hGdef, h]; exact ⟨by positivity, by simp⟩
    · rw [hGdef, h]; exact hrange i
  -- H = G·(1 − X^qr): differences of two coefficients of G
  set H := G * (1 - X ^ (q * r)) with hHdef
  have hH : ∀ j, |H.coeff j| ≤ p := by
    intro j
    have e : H.coeff j = G.coeff j - (if q * r ≤ j then G.coeff (j - q * r) else 0) := by
      rw [hHdef, mul_sub, mul_one, coeff_sub, coeff_mul_X_pow']
    have hul' : (up : ℤ) + lo ≤ p := by exact_mod_cast hul
    have h1 := hG j
    rw [e, abs_le]
    split_ifs
    · have h2 := hG (j - q * r)
      constructor <;> linarith
    · have : (0 : ℤ) ≤ up := by positivity
      have : (0 : ℤ) ≤ lo := by positivity
      constructor <;> linarith
  obtain ⟨a, b, a', b', ha, hb, hab⟩ := exists_lam_leung hp hq (by omega)
  set U := geomP p a * geomP q b
  set V := X * (geomP p a' * geomP q b')
  set Er := geomP r p
  have hU : Nonneg U := (nonneg_geomP _ _).mul (nonneg_geomP _ _)
  have hV : Nonneg V := by
    have := (nonneg_X_pow 1).mul ((nonneg_geomP p a').mul (nonneg_geomP q b'))
    simpa using this
  have hEr : Nonneg Er := nonneg_geomP _ _
  have eU : U.eval 1 = (a * b : ℕ) := by simp [U, eval_geomP]
  have eV : V.eval 1 = (a' * b' : ℕ) := by simp [V, eval_geomP]
  have eEr : Er.eval 1 = p := eval_geomP _ _
  have hdec : Φ * (1 - X ^ M) * geomP M L = H * (U - V) * Er := by
    rw [quaternary_identity hp hq hr hs hpq hqr hrs, lam_leung hp hq (by omega) ha hb hab]
    simp only [hHdef, hGdef, U, V, Er]
    ring
  set K := H * (U - V)
  have hK : ∀ j, |K.coeff j| ≤ p * (a * b : ℕ) + p * (a' * b' : ℕ) := by
    intro j
    simp only [K, mul_sub, coeff_sub]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · simpa [eU] using coeff_mul_le hH hU j
    · simpa [eV] using coeff_mul_le hH hV j
  have b1 := coeff_mul_le hK hEr n
  rw [eEr] at b1
  have hcount := lam_leung_count hp hq ha hb hab
  have hp0 : (0 : ℤ) ≤ p := by positivity
  calc 2 * |Φ.coeff n| = 2 * |(K * Er).coeff n| := by rw [hcoef, hdec]
    _ ≤ 2 * ((p * (a * b : ℕ) + p * (a' * b' : ℕ)) * p) := by linarith
    _ = p ^ 2 * (2 * ((a * b : ℕ) + (a' * b' : ℕ) : ℤ)) := by ring
    _ ≤ p ^ 2 * (p * q) := by gcongr
    _ = p ^ 3 * q := by ring

end QuaternaryBound
