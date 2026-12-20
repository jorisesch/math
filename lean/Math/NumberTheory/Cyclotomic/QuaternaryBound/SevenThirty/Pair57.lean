import Math.NumberTheory.Cyclotomic.QuaternaryBound.SevenThirty.Large
import Math.NumberTheory.Cyclotomic.Quaternary.Coeffs
import Math.NumberTheory.Cyclotomic.M17.Kaplan

/-!
# The pair (p, q) = (5, 7)

The finite inequality (1) fails for (5, 7) (its value is 0.2371 > 7/30), so this pair is treated
as in the draft: the split pairs T(k) + T(k + dQ) of the pairing formula of the constant 1/4 are
computed exactly. By Kaplan's formula a coefficient T(k) of Φ_{35r} depends only on
R = r⁻¹ mod 35, R·k mod 35 and ⌊k/r⌋ (`tern57`), so `STC.check57` covers every prime r. In the
lower half of the indices the split pairs lie in [−4, 5] or [−5, 4], the other pairs in
[−2d, 2d] ⊆ [−4, 4], and the pairing formula gives 2·|a| ≤ 5·(9·5 + 8·4) = 385.
-/

open Polynomial Finset

namespace QuaternaryBound

/-! ## The coefficients of Φ₃₅ -/

noncomputable def E35 : ℤ[X] :=
  1 - X + X ^ 5 - X ^ 6 + X ^ 7 - X ^ 8 + X ^ 10 - X ^ 11 + X ^ 12 - X ^ 13 + X ^ 14 - X ^ 16
    + X ^ 17 - X ^ 18 + X ^ 19 - X ^ 23 + X ^ 24

lemma phi35 : cyclotomic (5 * 7) ℤ = E35 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have h1 := Quaternary.f_mul_g 5 7 (by norm_num)
  have h2 : E35 * Quaternary.gpoly 5 7 = 1 - X ^ (5 * 7) := by
    unfold E35 Quaternary.gpoly; simp only [sum_range_succ, sum_range_zero]; ring
  exact mul_right_cancel₀ (Quaternary.gpoly_ne_zero 5 7 (by norm_num) (by norm_num))
    (h1.trans h2.symm)

lemma fl35_eq (t : ℕ) : STC.fl35.getD t 0 = (cyclotomic (5 * 7) ℤ).coeff t := by
  rcases lt_or_ge t 25 with h | h
  · rw [phi35]
    unfold E35
    simp only [coeff_add, coeff_sub, coeff_one, coeff_X, coeff_X_pow]
    interval_cases t <;> decide
  · have h0 : STC.fl35.getD t 0 = 0 := by
      simp [STC.fl35, Array.getD, show ¬ t < 25 by omega]
    rw [h0, coeff_eq_zero_of_natDegree_lt]
    rw [natDegree_cyclotomic, Nat.totient_mul (by norm_num), Nat.totient_prime (by norm_num),
      Nat.totient_prime (by norm_num)]
    omega

/-! ## Kaplan's formula for Φ₃₅ᵣ -/

lemma tv57_eq (R z κ : ℕ) : STC.tv57 R z κ = ∑ m ∈ range 5,
    (STC.g57 ((z + 35 - R * m % 35) % 35) κ - STC.g57 ((z + 35 - R * (m + 7) % 35) % 35) κ) := by
  simp only [STC.tv57, Finset.sum_range_succ, Finset.sum_range_zero]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
    List.foldr_cons, List.foldr_nil]
  ring

lemma mod_shift (A Bt R : ℕ) (h : Bt ≤ A + 35 * R) :
    (A + 35 * R - Bt) % 35 = (A % 35 + 35 - Bt % 35) % 35 := by omega

/-- A coefficient of Φ₃₅ᵣ as a function of R = r⁻¹ mod 35, R·k mod 35 and ⌊k/r⌋. -/
theorem tern57 {r : ℕ} (hr : r.Prime) (hr5 : r ≠ 5) (hr7 : r ≠ 7) {R : ℕ} (hR : R * r % 35 = 1)
    (k : ℕ) : (cyclotomic (5 * 7 * r) ℤ).coeff k = STC.tv57 R (R * k % 35) (k / r) := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have : Fact r.Prime := ⟨hr⟩
  have hr0 := hr.pos
  set f : ℕ → ℕ := fun n => R * n % 35 with hf
  have hfp : ∀ n, f n < 5 * 7 ∧ r * f n ≡ n [MOD 5 * 7] := by
    intro n
    refine ⟨Nat.mod_lt _ (by norm_num), ?_⟩
    show r * (R * n % 35) % 35 = n % 35
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← mul_assoc, Nat.mul_mod, mul_comm r R, hR,
      one_mul, Nat.mod_mod]
  have hc : Nat.Coprime r (5 * 7) :=
    Nat.Coprime.mul_right ((Nat.coprime_primes hr (by norm_num)).2 hr5)
      ((Nat.coprime_primes hr (by norm_num)).2 hr7)
  rw [M17.kaplan_formula 5 7 r (by norm_num) (Ne.symm hr5) (Ne.symm hr7) f hfp k, tv57_eq]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  rw [Finset.mem_range] at hm
  have key : ∀ t, t < 35 → M17.kaplanB 5 7 r f k t = STC.g57 ((R * k % 35 + 35 - R * t % 35) % 35) (k / r) := by
    intro t ht
    rw [M17.kaplanB_alt 5 7 r hc f hfp k t (by norm_num; omega)]
    have hft : f (k + 5 * 7 - t) = (R * k % 35 + 35 - R * t % 35) % 35 := by
      simp only [hf]
      have e : R * (k + 5 * 7 - t) = R * k + 35 * R - R * t := by
        rw [Nat.mul_sub, mul_add]; ring_nf
      rw [e]
      apply mod_shift
      have : R * t ≤ R * (k + 35) := Nat.mul_le_mul_left R (by omega)
      linarith
    rw [hft]
    unfold STC.g57
    have hiff : r * ((R * k % 35 + 35 - R * t % 35) % 35) ≤ k
        ↔ (R * k % 35 + 35 - R * t % 35) % 35 ≤ k / r := by
      rw [Nat.le_div_iff_mul_le hr0, mul_comm]
    by_cases h : (R * k % 35 + 35 - R * t % 35) % 35 ≤ k / r
    · rw [if_pos (hiff.2 h), if_pos h, fl35_eq]
    · rw [if_neg (fun h' => h (hiff.1 h')), if_neg h]
  rw [key m (by omega), key (m + 7) (by omega)]

/-! ## Pairs with exact split bounds -/

/-- The pairing formula with a given bound for the split pairs in the lower half. -/
lemma pair_lam_split {p Q M s t d : ℕ} (hMQ : M = p * Q) (hQ : 0 < Q) (hcop : Nat.Coprime s M)
    (hs : 0 < s) {f : ℤ[X]} (hdeg : f.natDegree < M) (hp2 : 2 ≤ p) (ht1 : 1 ≤ t) (htp : t < p)
    (hst : s * t ≡ 1 [MOD p])
    (hlow : ∀ N k, k < N * Q → |f.coeff k| ≤ 2 * N)
    (hhigh : ∀ N k, M ≤ k + (N + 1) * Q → |f.coeff k| ≤ 2 * N)
    (hdiff : ∀ N k, |f.coeff (k + N * Q) - f.coeff k| ≤ 2 * N)
    {Dg : ℕ} {Xs Ys : ℤ} (hX : 2 * (d : ℤ) ≤ Xs) (hY : 2 * (d : ℤ) ≤ Ys)
    (hsplit : ∀ lo, 2 * lo ≤ Dg →
      -Ys ≤ f.coeff lo + f.coeff (lo + d * Q) ∧ f.coeff lo + f.coeff (lo + d * Q) ≤ Xs)
    {X1 Y1 : ℤ} (hcase : (d = t ∧ X1 = Ys ∧ Y1 = Xs) ∨ (d = p - t ∧ X1 = Xs ∧ Y1 = Ys))
    (n K e : ℕ) (hK : s * M + (e + Q) ≤ M * K) (hn : 2 * n ≤ Dg * s) :
    -Y1 ≤ lam M K (n + 1) (n + M * K) (expand ℤ s f * (1 - X ^ Q) * X ^ e) ∧
      lam M K (n + 1) (n + M * K) (expand ℤ s f * (1 - X ^ Q) * X ^ e) ≤ X1 := by
  obtain ⟨f0, g0, hf0, hg0, -, -, hrel, hlam⟩ := lam_pair hMQ hQ hcop hdeg hp2 hst n K e hK
  rw [hlam]
  have hlowidx : ∀ x, s * x ≤ n → 2 * x ≤ Dg := by
    intro x hx
    have : s * (2 * x) ≤ s * Dg := by nlinarith
    exact Nat.le_of_mul_le_mul_left this hs
  have htQ : t * Q < M := by rw [hMQ]; exact Nat.mul_lt_mul_of_pos_right htp hQ
  have hσ : ∀ c : Prop, [Decidable c] → ((if c then (1 : ℤ) else -1) = 1 ∨
      (if c then (1 : ℤ) else -1) = -1) := by
    intro c _; split_ifs <;> simp
  have hM : 0 < M := by omega
  rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · -- d = t: lo = g0, hi = f0
    rcases modEq_two_cases hf0 (by omega) hrel.symm with h | h
    · by_cases hsp : s * g0 + (e + Q) ≤ n ∧ ¬ (s * f0 + e ≤ n)
      · rw [if_neg hsp.2, if_pos hsp.1]
        have := hsplit g0 (hlowidx g0 (by omega))
        rw [← h] at this
        constructor <;> linarith [this.1, this.2]
      · have hsame : (if s * g0 + (e + Q) ≤ n then (1 : ℤ) else -1)
            = (if s * f0 + e ≤ n then (1 : ℤ) else -1) := by
          by_cases h1 : s * g0 + (e + Q) ≤ n
          · have h2 : s * f0 + e ≤ n := by
              by_contra h2; exact hsp ⟨h1, h2⟩
            rw [if_pos h1, if_pos h2]
          · have h2 : ¬ (s * f0 + e ≤ n) := by
              intro h2
              apply h1
              have a1 : s * f0 = s * g0 + s * (d * Q) := by rw [h]; ring
              have a2 : Q ≤ d * Q := Nat.le_mul_of_pos_left Q ht1
              have a3 : d * Q ≤ s * (d * Q) := Nat.le_mul_of_pos_left _ hs
              omega
            rw [if_neg h1, if_neg h2]
        have := pair_nonsplit (T := f.coeff) hQ hlow hhigh hdiff hg0 (hσ _) (hσ _)
          (Or.inl ⟨h, hsame⟩)
        rw [abs_le] at this
        constructor <;> linarith [this.1, this.2]
    · have := pair_nonsplit (T := f.coeff) hQ hlow hhigh hdiff hg0 (hσ (s * g0 + (e + Q) ≤ n))
        (hσ (s * f0 + e ≤ n)) (Or.inr h)
      rw [abs_le] at this
      constructor <;> linarith [this.1, this.2]
  · -- d = p − t: lo = f0, hi = g0
    have hrel2 : g0 ≡ f0 + (p - t) * Q [MOD M] := by
      have h1 := hrel.add_right ((p - t) * Q)
      have e2 : g0 + t * Q + (p - t) * Q = g0 + M * 1 := by
        have : t + (p - t) = p := by omega
        calc g0 + t * Q + (p - t) * Q = g0 + (t + (p - t)) * Q := by ring
          _ = g0 + M * 1 := by rw [this, hMQ, mul_one]
      rw [e2] at h1
      have h0 : g0 ≡ g0 + M * 1 [MOD M] := by
        show g0 % M = (g0 + M * 1) % M
        exact (Nat.add_mul_mod_self_left _ _ _).symm
      exact h0.trans h1
    have hdQ : (p - t) * Q < M := by
      rw [hMQ]; exact Nat.mul_lt_mul_of_pos_right (by omega) hQ
    rcases modEq_two_cases hg0 (by omega) hrel2 with h | h
    · by_cases hsp : s * f0 + e ≤ n ∧ ¬ (s * g0 + (e + Q) ≤ n)
      · rw [if_pos hsp.1, if_neg hsp.2]
        have := hsplit f0 (hlowidx f0 (by omega))
        rw [← h] at this
        constructor <;> linarith [this.1, this.2]
      · have hsame : (if s * f0 + e ≤ n then (1 : ℤ) else -1)
            = (if s * g0 + (e + Q) ≤ n then (1 : ℤ) else -1) := by
          by_cases h1 : s * f0 + e ≤ n
          · have h2 : s * g0 + (e + Q) ≤ n := by
              by_contra h2; exact hsp ⟨h1, h2⟩
            rw [if_pos h1, if_pos h2]
          · have h2 : ¬ (s * g0 + (e + Q) ≤ n) := by
              intro h2
              apply h1
              have a1 : s * f0 ≤ s * g0 := Nat.mul_le_mul_left s (by omega)
              omega
            rw [if_neg h1, if_neg h2]
        have := pair_nonsplit (T := f.coeff) hQ hlow hhigh hdiff hf0 (hσ _) (hσ _)
          (Or.inl ⟨h, hsame⟩)
        rw [abs_le] at this
        constructor <;> linarith [this.1, this.2]
    · have := pair_nonsplit (T := f.coeff) hQ hlow hhigh hdiff hf0 (hσ (s * f0 + e ≤ n))
        (hσ (s * g0 + (e + Q) ≤ n)) (Or.inr h)
      rw [abs_le] at this
      constructor <;> linarith [this.1, this.2]

/-! ## The bound for (5, 7) -/

lemma check57_spec (hchk : STC.check57 = true) {R d : ℕ} (hR : Nat.gcd R 35 = 1) (hR35 : R < 35)
    (hd1 : 1 ≤ d) (hdB : d ≤ min (R % 5) (5 - R % 5)) :
    ∃ Xs Ys : ℤ, Xs ≤ 5 ∧ Ys ≤ 5 ∧ Xs + Ys ≤ 9 ∧ 4 ≤ Xs ∧ 4 ≤ Ys ∧
      ∀ z κ, z < 35 → κ < 12 → -Ys ≤ STC.sp57 R d z κ ∧ STC.sp57 R d z κ ≤ Xs := by
  have h := (allB_iff _ _).1 hchk R hR35
  simp only [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at h
  rcases h with h | h
  · exact absurd hR h
  have h2 := (allB_iff _ _).1 h (d - 1) (by omega)
  rw [show d - 1 + 1 = d by omega, Bool.or_eq_true] at h2
  have ok : ∀ X Y : ℤ, STC.pairOK57 R d X Y = true →
      ∀ z κ, z < 35 → κ < 12 → -Y ≤ STC.sp57 R d z κ ∧ STC.sp57 R d z κ ≤ X := by
    intro X Y hXY z κ hz hκ
    have := (allB_iff _ _).1 ((allB_iff _ _).1 hXY z hz) κ hκ
    simpa using this
  rcases h2 with h2 | h2
  · exact ⟨5, 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ok 5 4 h2⟩
  · exact ⟨4, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ok 4 5 h2⟩

/-- The bound for (5, 7) for indices in the lower half, when ‖s⁻¹‖ ≤ ‖r⁻¹‖ modulo 5. -/
theorem core57 (hchk : STC.check57 = true) {r s : ℕ} (hr : r.Prime) (hs : s.Prime)
    (hr5 : r ≠ 5) (hr7 : r ≠ 7) (hs5 : s ≠ 5) (hs7 : s ≠ 7) (hsr : s ≠ r)
    (hd : min (dtA 5 7 s 7) (5 - dtA 5 7 s 7) ≤ min (dtA 5 7 r 7) (5 - dtA 5 7 r 7))
    (n : ℕ) (hn : 2 * n ≤ (5 - 1) * (7 - 1) * (r - 1) * s) :
    2 * |(cyclotomic (5 * 7 * r * s) ℤ).coeff n| ≤ 385 := by
  have hp : Nat.Prime 5 := by norm_num
  have hq : Nat.Prime 7 := by norm_num
  have := Fact.mk hp
  have cpq : Nat.Coprime 5 7 := by norm_num
  have cqr : Nat.Coprime 7 r := (Nat.coprime_primes hq hr).2 (Ne.symm hr7)
  have crp : Nat.Coprime r 5 := (Nat.coprime_primes hr hp).2 hr5
  have cqs : Nat.Coprime 7 s := (Nat.coprime_primes hq hs).2 (Ne.symm hs7)
  have csp : Nat.Coprime s 5 := (Nat.coprime_primes hs hp).2 hs5
  have csr : Nat.Coprime s r := (Nat.coprime_primes hs hr).2 hsr
  have tr : DtTriple 5 7 r := ⟨hp.two_le, hq.two_le, hr.two_le, cpq, cqr, crp⟩
  have ts : DtTriple 5 7 s := ⟨hp.two_le, hq.two_le, hs.two_le, cpq, cqs, csp⟩
  have hwr : dtA 5 7 r 7 * r ≡ 1 [MOD 5] := dtA_inv tr
  have hts : dtA 5 7 s 7 * s ≡ 1 [MOD 5] := dtA_inv ts
  have huq : dtA 5 7 r r * 7 ≡ 1 [MOD 5] := by
    have := dtA_inv tr.swap
    rwa [dtA_swap] at this
  have ht1 := pos_of_mul_modEq_one (by norm_num) hts
  have hup : dtA 5 7 r r < 5 := dtA_lt 7 r _
  have hwp : dtA 5 7 r 7 < 5 := dtA_lt 7 r _
  have htp : dtA 5 7 s 7 < 5 := dtA_lt 7 s _
  generalize dtA 5 7 r r = u at *
  generalize dtA 5 7 r 7 = w at *
  generalize dtA 5 7 s 7 = t at *
  have hu3 : u = 3 := by
    have : u * 7 % 5 = 1 := huq
    omega
  subst hu3
  -- R = r⁻¹ mod 35
  have cr35 : Nat.Coprime r 35 := Nat.Coprime.mul_right crp (Nat.Coprime.symm cqr)
  obtain ⟨R0, hR0⟩ := Nat.exists_mul_mod_eq_one_of_coprime cr35 (by norm_num)
  set R := R0 % 35 with hRdef
  have hR35 : R < 35 := Nat.mod_lt _ (by norm_num)
  have hRr : R * r % 35 = 1 := by
    rw [hRdef, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, mul_comm]; exact hR0.2
  have hRg : Nat.gcd R 35 = 1 := by
    have : Nat.Coprime (R * r) 35 := by
      show Nat.gcd (R * r) 35 = 1
      rw [Nat.gcd_comm, Nat.gcd_rec, hRr]; rfl
    exact Nat.Coprime.coprime_mul_right this
  have hwR : w = R % 5 := by
    have h1 : w * r % 5 = 1 := hwr
    have h2 : R * r % 5 = 1 := by
      have : R * r % 35 % 5 = R * r % 5 := Nat.mod_mod_of_dvd _ (by norm_num)
      rw [← this, hRr]
    have h3 : w ≡ R [MOD 5] := Nat.ModEq.cancel_right_of_coprime (Nat.Coprime.symm crp)
      ((h1.trans h2.symm : w * r % 5 = R * r % 5))
    have : w % 5 = R % 5 := h3
    omega
  -- the orientation and the split bounds
  have hdt1 : 1 ≤ min t (5 - t) := by omega
  have hdB : min t (5 - t) ≤ min (R % 5) (5 - R % 5) := by rw [← hwR]; exact hd
  obtain ⟨Xs, Ys, hX5, hY5, hXY, hX4, hY4, hsp⟩ := check57_spec hchk hRg hR35 hdt1 hdB
  set d := min t (5 - t) with hdd
  have hd2 : d ≤ 2 := by omega
  -- sizes and the step facts for Φ₃₅ᵣ
  have hQpos : 0 < 7 * r := Nat.mul_pos (by norm_num) hr.pos
  have hMQ : 5 * 7 * r = 5 * (7 * r) := by ring
  have hM1 : 1 < 5 * 7 * r := by have := hr.two_le; omega
  have hcop : Nat.Coprime s (5 * 7 * r) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right csp cqs.symm) csr
  have hdeg : (cyclotomic (5 * 7 * r) ℤ).natDegree < 5 * 7 * r := by
    rw [natDegree_cyclotomic]; exact Nat.totient_lt _ hM1
  have hstep := ternary_step hp hq hr (by norm_num) hr5 hr7
  have h0 : ∀ k, k < 7 * r → |(cyclotomic (5 * 7 * r) ℤ).coeff k| ≤ 2 := by
    intro k hk
    have h := hstep k
    rwa [mul_sub, mul_one, coeff_sub, coeff_mul_X_pow', if_neg (by omega), sub_zero] at h
  have hs1 : ∀ k, |(cyclotomic (5 * 7 * r) ℤ).coeff (k + 7 * r)
      - (cyclotomic (5 * 7 * r) ℤ).coeff k| ≤ 2 := by
    intro k
    have h := hstep (k + 7 * r)
    rwa [mul_sub, mul_one, coeff_sub, coeff_mul_X_pow', if_pos (by omega),
      Nat.add_sub_cancel] at h
  have hz : ∀ k, 5 * 7 * r ≤ k + 7 * r → (cyclotomic (5 * 7 * r) ℤ).coeff k = 0 := by
    intro k hk
    apply coeff_eq_zero_of_natDegree_lt
    rw [natDegree_cyclotomic, hMQ,
      Nat.totient_mul (Nat.Coprime.mul_right cpq crp.symm), Nat.totient_prime hp]
    have hqr1 : 1 < 7 * r := by have := hr.two_le; omega
    have h1 : Nat.totient (7 * r) < 7 * r := Nat.totient_lt _ hqr1
    omega
  have hlow := step_low h0 hs1
  have hhigh := step_high hz hs1
  have hdiff := step_diff hs1
  -- the split pairs, from Kaplan's formula
  have hsplit : ∀ lo, 2 * lo ≤ (5 - 1) * (7 - 1) * (r - 1) →
      -Ys ≤ (cyclotomic (5 * 7 * r) ℤ).coeff lo + (cyclotomic (5 * 7 * r) ℤ).coeff (lo + d * (7 * r))
      ∧ (cyclotomic (5 * 7 * r) ℤ).coeff lo + (cyclotomic (5 * 7 * r) ℤ).coeff (lo + d * (7 * r))
        ≤ Xs := by
    intro lo hlo
    rw [tern57 hr hr5 hr7 hRr, tern57 hr hr5 hr7 hRr]
    have hdiv : (lo + d * (7 * r)) / r = lo / r + 7 * d := by
      rw [show lo + d * (7 * r) = lo + 7 * d * r by ring, Nat.add_mul_div_right _ _ hr.pos]
    have hmod : R * (lo + d * (7 * r)) % 35 = (R * lo % 35 + 7 * d) % 35 := by
      rw [show R * (lo + d * (7 * r)) = R * lo + 7 * d * (R * r) by ring]
      generalize R * r = RR at hRr
      generalize R * lo = A
      interval_cases d <;> omega
    have hκ : lo / r < 12 := by
      rw [Nat.div_lt_iff_lt_mul hr.pos]
      have := hr.two_le
      have : (5 - 1) * (7 - 1) * (r - 1) = 24 * r - 24 := by omega
      omega
    rw [hdiv, hmod]
    exact hsp _ _ (Nat.mod_lt _ (by norm_num)) hκ
  -- orientation
  obtain ⟨X1, Y1, hcase⟩ : ∃ X1 Y1 : ℤ,
      (d = t ∧ X1 = Ys ∧ Y1 = Xs) ∨ (d = 5 - t ∧ X1 = Xs ∧ Y1 = Ys) := by
    rcases le_total t (5 - t) with h | h
    · exact ⟨Ys, Xs, Or.inl ⟨min_eq_left h, rfl, rfl⟩⟩
    · exact ⟨Xs, Ys, Or.inr ⟨min_eq_right h, rfl, rfl⟩⟩
  have hX1 : X1 ≤ 5 ∧ Y1 ≤ 5 ∧ X1 + Y1 ≤ 9 := by
    rcases hcase with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> linarith
  have hd2z : 2 * (d : ℤ) ≤ 4 := by exact_mod_cast (by omega : 2 * d ≤ 4)
  -- the polynomials
  set Φ := cyclotomic (5 * 7 * r * s) ℤ
  set U := geomP 5 3 * geomP 7 3
  set V := X * (geomP 5 4 * geomP 7 2)
  set Er := geomP r 5
  have hUn : Nonneg U := (nonneg_geomP _ _).mul (nonneg_geomP _ _)
  have hVn : Nonneg V := by
    have := (nonneg_X_pow 1).mul ((nonneg_geomP 5 4).mul (nonneg_geomP 7 2))
    simpa using this
  have hEr : Nonneg Er := nonneg_geomP _ _
  have hWp : Nonneg (U * Er) := hUn.mul hEr
  have hWn : Nonneg (V * Er) := hVn.mul hEr
  have eWp : (U * Er).eval 1 = 45 := by simp [U, Er, eval_geomP]
  have eWn : (V * Er).eval 1 = 40 := by simp [V, Er, eval_geomP]
  set G := expand ℤ s (cyclotomic (5 * 7 * r) ℤ) * (1 - X ^ (7 * r))
  have hid : Φ * (1 - X ^ (5 * 7 * r)) = G * (U * Er) - G * (V * Er) := by
    rw [quaternary_identity' hp hq hr hs (by norm_num) hr5 hr7 hs5 hs7 hsr,
      lam_leung hp hq (by norm_num) (a := 3) (b := 3) (a' := 4) (b' := 2) rfl rfl rfl]
    simp only [G, U, V, Er]
    ring
  set K := Φ.natDegree + 1 + s * (5 * 7 * r) + (U * Er).natDegree + (V * Er).natDegree + 7 * r
  have hKK : K ≤ 5 * 7 * r * K := Nat.le_mul_of_pos_left K (by omega)
  have hlam := lam_half (M := 5 * 7 * r) (by omega) Φ n K (by omega)
  rw [hid, lam_sub] at hlam
  have hmono : ∀ e, e ≤ (U * Er).natDegree + (V * Er).natDegree →
      -Y1 ≤ lam (5 * 7 * r) K (n + 1) (n + 5 * 7 * r * K) (G * X ^ e) ∧
        lam (5 * 7 * r) K (n + 1) (n + 5 * 7 * r * K) (G * X ^ e) ≤ X1 := fun e he =>
    pair_lam_split hMQ hQpos hcop hs.pos hdeg (by norm_num) ht1 htp
      (by rw [mul_comm]; exact hts) hlow hhigh hdiff (by linarith) (by linarith) hsplit hcase
      n K e (by omega) hn
  have bp := lam_mul_bounds (5 * 7 * r) K (n + 1) (n + 5 * 7 * r * K) G hWp
    (fun e he => hmono e (by omega))
  have bn := lam_mul_bounds (5 * 7 * r) K (n + 1) (n + 5 * 7 * r * K) G hWn
    (fun e he => hmono e (by omega))
  rw [eWp] at bp
  rw [eWn] at bn
  obtain ⟨x1, x2, x3⟩ := hX1
  rcases abs_cases (Φ.coeff n) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;>
    linarith [bp.1, bp.2, bn.1, bn.2]

/-- The bound for (5, 7), all indices: 2·|a| ≤ 385, when ‖s⁻¹‖ ≤ ‖r⁻¹‖ modulo 5. -/
theorem main57 (hchk : STC.check57 = true) {r s : ℕ} (hr : r.Prime) (hs : s.Prime)
    (hr5 : r ≠ 5) (hr7 : r ≠ 7) (hs5 : s ≠ 5) (hs7 : s ≠ 7) (hsr : s ≠ r)
    (hd : min (dtA 5 7 s 7) (5 - dtA 5 7 s 7) ≤ min (dtA 5 7 r 7) (5 - dtA 5 7 r 7))
    (n : ℕ) : 2 * |(cyclotomic (5 * 7 * r * s) ℤ).coeff n| ≤ 385 := by
  have core := core57 hchk hr hs hr5 hr7 hs5 hs7 hsr hd
  have hp : Nat.Prime 5 := by norm_num
  have hq : Nat.Prime 7 := by norm_num
  have cpq : Nat.Coprime 5 7 := by norm_num
  have cqr : Nat.Coprime 7 r := (Nat.coprime_primes hq hr).2 (Ne.symm hr7)
  have crp : Nat.Coprime r 5 := (Nat.coprime_primes hr hp).2 hr5
  have cqs : Nat.Coprime 7 s := (Nat.coprime_primes hq hs).2 (Ne.symm hs7)
  have csp : Nat.Coprime s 5 := (Nat.coprime_primes hs hp).2 hs5
  have csr : Nat.Coprime s r := (Nat.coprime_primes hs hr).2 hsr
  have htot : Nat.totient (5 * 7 * r * s) = (5 - 1) * (7 - 1) * (r - 1) * (s - 1) := by
    rw [Nat.totient_mul (Nat.Coprime.mul_left (Nat.Coprime.mul_left csp.symm cqs) csr.symm),
      Nat.totient_mul (Nat.Coprime.mul_left crp.symm cqr), Nat.totient_mul cpq,
      Nat.totient_prime hp, Nat.totient_prime hq, Nat.totient_prime hr, Nat.totient_prime hs]
  have hN2 : 2 ≤ 5 * 7 * r * s := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (le_refl (5 * 7)) hr.two_le) hs.two_le
    omega
  set Dg := (5 - 1) * (7 - 1) * (r - 1) with hDg
  have hmono : Dg * (s - 1) ≤ Dg * s := Nat.mul_le_mul_left Dg (Nat.sub_le s 1)
  by_cases h1 : 2 * n ≤ Dg * (s - 1)
  · exact core n (by omega)
  · by_cases h2 : n ≤ Dg * (s - 1)
    · have hsymm := cyclotomic_coeff_symm (5 * 7 * r * s) hN2 (k := n) (by rw [htot]; exact h2)
      rw [htot] at hsymm
      rw [← hsymm]
      exact core (Dg * (s - 1) - n) (by omega)
    · have : (cyclotomic (5 * 7 * r * s) ℤ).coeff n = 0 := by
        apply coeff_eq_zero_of_natDegree_lt
        rw [natDegree_cyclotomic, htot]; omega
      rw [this]; norm_num

end QuaternaryBound
