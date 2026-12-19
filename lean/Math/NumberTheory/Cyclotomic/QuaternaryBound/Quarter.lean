import Math.NumberTheory.Cyclotomic.QuaternaryBound.Third

/-!
# The constant 1/4 for four primes

Main result: `quaternary_bound_quarter`. For primes p < q < r < s, every coefficient a of Φ_pqrs
satisfies 4·|a| ≤ p³·q.

The argument was found with an OpenAI model, prompted by the author (December 2026); this file
formalizes it. Write-up: `notes/quaternary-quarter`. Write m = pqr, Q = qr and T for the coefficients of Φ_m.

* Halving (`lam_half`): twice a coefficient of Φ_pqrs is a signed sum, over one residue class
  modulo m, of the coefficients of Φ_m(X^s)·Φ_pq·Φ_p(X^r)·(1 − X^Q).
* Each monomial of Φ_pq·Φ_p(X^r) contributes one pair ±T(f) ∓ T(g) with g ≡ f + dQ (mod m),
  d = min(t, p − t), st ≡ 1 (mod p) (`lam_expand`, `pair_lam`).
* A pair is bounded by Bzdęga's caps on T (`dt_bzdega_upper`, `dt_bzdega_lower`) when the cut
  separates it, and by 2d otherwise (`pair_bound`), because coefficients of Φ_m whose indices
  differ by Q differ by at most 2 (`ternary_step`).
* After exchanging r and s if necessary, d ≤ ‖r⁻¹‖ modulo p, so 2d is below the caps; the
  Lam–Leung count of the signs of Φ_pq then gives the bound (`final_arith`).
-/

open Polynomial Finset

namespace QuaternaryBound

/-! ## Steps of length qr in Φ_pqr -/

/-- The coefficient of f(X^p)·(1 + X + ⋯ + X^(p−1)) at k is the coefficient of f at ⌊k/p⌋. -/
lemma coeff_expand_mul_geom_one {p : ℕ} (hp : 0 < p) (f : ℤ[X]) (k : ℕ) :
    (expand ℤ p f * geomP 1 p).coeff k = f.coeff (k / p) := by
  rw [geomP, mul_sum, finsetSum_coeff]
  simp_rw [pow_one, coeff_mul_X_pow', coeff_expand hp]
  have hdm := Nat.div_add_mod k p
  rw [sum_eq_single (k % p)]
  · have h1 : k % p ≤ k := Nat.mod_le k p
    have h2 : p ∣ k - k % p := Nat.dvd_sub_mod k
    rw [if_pos h1, if_pos h2]
    congr 1
    have : k - k % p = p * (k / p) := by omega
    rw [this, Nat.mul_div_cancel_left _ hp]
  · intro i hi hne
    split_ifs with h1 h2
    · exfalso
      have hm : i ≡ k [MOD p] := (Nat.modEq_iff_dvd' h1).2 h2
      have : i % p = k % p := hm
      rw [Nat.mod_eq_of_lt (mem_range.1 hi)] at this
      exact hne this
    · rfl
    · rfl
  · intro h; exact absurd (mem_range.2 (Nat.mod_lt k hp)) h

/-- The number of ways to write k = i·r + j·q with i < q, j < L is 0 or 1. -/
lemma coeff_rep_le_one {q r : ℕ} (hcop : Nat.Coprime r q) (L k : ℕ) :
    0 ≤ (geomP r q * geomP q L).coeff k ∧ (geomP r q * geomP q L).coeff k ≤ 1 := by
  have e : geomP r q * geomP q L
      = (∑ i ∈ range q, (X : ℤ[X]) ^ (i * r)) * (∑ j ∈ range L, (X : ℤ[X]) ^ (j * q)) := by
    simp only [geomP, ← pow_mul]
    congr 1 <;> exact Finset.sum_congr rfl (fun i _ => by rw [mul_comm])
  rw [e, dt_coeff_double_sum]
  have := dt_card_filter_le_one (k := k) hcop (range q) (range L) (fun i hi => mem_range.1 hi)
  exact ⟨by positivity, by exact_mod_cast this⟩

lemma ternary_step_identity {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hrp : r ≠ p) (hrq : r ≠ q) (L : ℕ) :
    cyclotomic (p * q * r) ℤ * (1 - X ^ (q * r)) * (1 - X ^ (p * (q * L)))
      = expand ℤ p (geomP r q * geomP q L) * geomP 1 p * (1 - X ^ q) * (1 - X ^ r) := by
  have np : ¬ p ∣ q * r := fun h => by
    rcases (Nat.Prime.dvd_mul hp).1 h with h | h
    · exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).1 h)
    · exact hrp ((Nat.prime_dvd_prime_iff_eq hp hr).1 h).symm
  have h3 : expand ℤ p (cyclotomic (q * r) ℤ)
      = cyclotomic (p * q * r) ℤ * cyclotomic (q * r) ℤ := by
    rw [cyclotomic_expand_eq_cyclotomic_mul hp np ℤ, show q * r * p = p * q * r by ring]
  have h4 := dt_cyclotomic_pq_mul hq hr (Ne.symm hrq) ℤ
  have h2 := congrArg (expand ℤ p) h4
  simp only [map_mul, map_sub, map_pow, expand_X, map_one] at h2
  have h1' : (geomP r q * geomP q L) * (((X : ℤ[X]) ^ r - 1) * (X ^ q - 1))
      = (X ^ (r * q) - 1) * (X ^ (q * L) - 1) := by
    rw [← geomP_mul r q, ← geomP_mul q L]; ring
  have h1 := congrArg (expand ℤ p) h1'
  simp only [map_mul, map_sub, map_pow, expand_X, map_one] at h1
  have h5 := geomP_mul 1 p
  set Z := expand ℤ p (cyclotomic (q * r) ℤ)
  set Φ := cyclotomic (p * q * r) ℤ
  set Ψ := cyclotomic (q * r) ℤ
  set G := geomP 1 p
  have hK : Ψ * ((X : ℤ[X]) ^ 1 - 1) * ((X ^ (p * r) - 1) * (X ^ (p * q) - 1)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (cyclotomic_ne_zero _ _) (X_pow_sub_one_ne_zero' one_ne_zero))
      (mul_ne_zero (X_pow_sub_one_ne_zero' (Nat.mul_ne_zero hp.ne_zero hr.ne_zero))
        (X_pow_sub_one_ne_zero' (Nat.mul_ne_zero hp.ne_zero hq.ne_zero)))
  refine mul_right_cancel₀ hK ?_
  rw [map_mul (expand ℤ p) (geomP r q) (geomP q L)]
  linear_combination
    (-(((X : ℤ[X]) ^ (p * r) - 1) * (X ^ (p * q) - 1) * (X - 1) * (1 - X ^ (q * r))
        * (1 - X ^ (p * (q * L))))) * h3
    + ((X - 1) * (1 - X ^ (q * r)) * (1 - X ^ (p * (q * L)))) * h2
    - (G * (X - 1) * (Ψ * ((X ^ q - 1) * (X ^ r - 1)))) * h1
    - ((X ^ (p * (r * q)) - 1) * (X ^ (p * (q * L)) - 1) * (Ψ * ((X ^ q - 1) * (X ^ r - 1)))) * h5
    - ((X ^ (p * (r * q)) - 1) * (X ^ (p * (q * L)) - 1) * (X ^ p - 1)) * h4

/-- Every coefficient of Φ_pqr·(1 − X^qr) is at most 2 in absolute value: two coefficients of
Φ_pqr whose indices differ by qr differ by at most 2. -/
theorem ternary_step {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hrp : r ≠ p) (hrq : r ≠ q) (k : ℕ) :
    |(cyclotomic (p * q * r) ℤ * (1 - X ^ (q * r))).coeff k| ≤ 2 := by
  set H := cyclotomic (p * q * r) ℤ * (1 - X ^ (q * r))
  set L := k + 1
  have hk : ¬ p * (q * L) ≤ k := by
    have h1 : L ≤ q * L := Nat.le_mul_of_pos_left L hq.pos
    have h2 : q * L ≤ p * (q * L) := Nat.le_mul_of_pos_left _ hp.pos
    omega
  have e : H.coeff k = (H * (1 - X ^ (p * (q * L)))).coeff k := by
    rw [mul_sub, mul_one, coeff_sub, coeff_mul_X_pow', if_neg hk, sub_zero]
  rw [e, ternary_step_identity hp hq hr hpq hrp hrq L]
  set W := expand ℤ p (geomP r q * geomP q L) * geomP 1 p
  have hW : ∀ j, 0 ≤ W.coeff j ∧ W.coeff j ≤ 1 := fun j => by
    rw [coeff_expand_mul_geom_one hp.pos]
    exact coeff_rep_le_one ((Nat.coprime_primes hr hq).2 hrq) L _
  have e2 : W * (1 - X ^ q) * (1 - X ^ r) = W - W * X ^ q - W * X ^ r + W * X ^ (q + r) := by ring
  rw [e2]
  simp only [coeff_add, coeff_sub, coeff_mul_X_pow']
  have a := hW k
  have b := hW (k - q)
  have c := hW (k - r)
  have d := hW (k - (q + r))
  rw [abs_le]
  split_ifs <;> constructor <;> linarith

/-! ## Consequences of the step bound for a sequence T -/

lemma step_low {T : ℕ → ℤ} {Q : ℕ} (h0 : ∀ k, k < Q → |T k| ≤ 2)
    (hs : ∀ k, |T (k + Q) - T k| ≤ 2) : ∀ N k, k < N * Q → |T k| ≤ 2 * N := by
  intro N
  induction N with
  | zero => intro k hk; simp at hk
  | succ N ih =>
    intro k hk
    have hN : (0 : ℤ) ≤ N := by positivity
    by_cases hkQ : k < Q
    · have := h0 k hkQ; push_cast; linarith
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + Q := ⟨k - Q, by omega⟩
      have h1 := ih k' (by rw [Nat.succ_mul] at hk; omega)
      have h2 := hs k'
      rw [abs_le] at h1 h2 ⊢
      push_cast
      constructor <;> linarith

lemma step_high {T : ℕ → ℤ} {Q M : ℕ} (hz : ∀ k, M ≤ k + Q → T k = 0)
    (hs : ∀ k, |T (k + Q) - T k| ≤ 2) : ∀ N k, M ≤ k + (N + 1) * Q → |T k| ≤ 2 * N := by
  intro N
  induction N with
  | zero => intro k hk; rw [hz k (by simpa using hk)]; simp
  | succ N ih =>
    intro k hk
    have h1 := ih (k + Q) (by rw [Nat.succ_mul] at hk; omega)
    have h2 := hs k
    rw [abs_le] at h1 h2 ⊢
    push_cast
    constructor <;> linarith

lemma step_diff {T : ℕ → ℤ} {Q : ℕ} (hs : ∀ k, |T (k + Q) - T k| ≤ 2) :
    ∀ N k, |T (k + N * Q) - T k| ≤ 2 * N := by
  intro N
  induction N with
  | zero => intro k; simp
  | succ N ih =>
    intro k
    have h1 := ih k
    have h2 := hs (k + N * Q)
    have e : k + (N + 1) * Q = k + N * Q + Q := by ring
    rw [e]
    rw [abs_le] at h1 h2 ⊢
    push_cast
    constructor <;> linarith

/-- The bound for one pair of terms. The indices are lo and hi ≡ lo + d·Q (mod M). If
hi = lo + d·Q the signs may not be (−, +); if the pair wraps around M the signs are free. -/
lemma pair_bound {T : ℕ → ℤ} {Q M d : ℕ} {Uc Lc : ℤ} (hQ : 0 < Q)
    (hcap : ∀ k, -Lc ≤ T k ∧ T k ≤ Uc)
    (hlow : ∀ N k, k < N * Q → |T k| ≤ 2 * N)
    (hhigh : ∀ N k, M ≤ k + (N + 1) * Q → |T k| ≤ 2 * N)
    (hdiff : ∀ N k, |T (k + N * Q) - T k| ≤ 2 * N)
    (hUd : (d : ℤ) ≤ Uc) (hLd : (d : ℤ) ≤ Lc)
    {lo hi : ℕ} (hlo : lo < M) {σl σh : ℤ} (hσl : σl = 1 ∨ σl = -1) (hσh : σh = 1 ∨ σh = -1)
    (hrel : (hi = lo + d * Q ∧ (σh = 1 → σl = 1)) ∨ hi + M = lo + d * Q) :
    -(2 * Lc) ≤ σl * T lo - σh * T hi ∧ σl * T lo - σh * T hi ≤ 2 * Uc := by
  rcases hrel with ⟨rfl, hmono⟩ | hw
  · have hd := hdiff d lo
    have c1 := hcap lo
    have c2 := hcap (lo + d * Q)
    rw [abs_le] at hd
    rcases hσl with rfl | rfl <;> rcases hσh with rfl | rfl
    · constructor <;> linarith
    · constructor <;> linarith
    · exact absurd (hmono rfl) (by norm_num)
    · constructor <;> linarith
  · have hdm := Nat.div_add_mod hi Q
    have hmod := Nat.mod_lt hi hQ
    set c := hi / Q with hc
    have e1 : (c + 1) * Q = Q * c + Q := by ring
    have h1 : hi < (c + 1) * Q := by rw [e1]; omega
    have hcd : c < d := by
      apply Nat.div_lt_of_lt_mul
      rw [mul_comm]; omega
    have e2 : (d - (c + 1) + 1) * Q = d * Q - Q * c := by
      have : d - (c + 1) + 1 = d - c := by omega
      rw [this, Nat.sub_mul, mul_comm c Q]
    have hcQ : Q * c ≤ d * Q := by
      rw [mul_comm Q c]; exact Nat.mul_le_mul_right Q hcd.le
    have h2 : M ≤ lo + (d - (c + 1) + 1) * Q := by rw [e2]; omega
    have a := hlow (c + 1) hi h1
    have b := hhigh (d - (c + 1)) lo h2
    have hsum : ((d - (c + 1) : ℕ) : ℤ) + ((c + 1 : ℕ) : ℤ) = d := by
      have : d - (c + 1) + (c + 1) = d := by omega
      exact_mod_cast this
    rw [abs_le] at a b
    rcases hσl with rfl | rfl <;> rcases hσh with rfl | rfl <;> constructor <;> linarith

/-! ## The signed sum over a residue class -/

/-- The signed sum of the coefficients of F at b, b − M, b − 2M, …: sign − for the first K
terms, sign + for the rest. -/
noncomputable def lam (M K L b : ℕ) (F : ℤ[X]) : ℤ :=
  ∑ i ∈ range (K + L), (if i < K then -1 else 1) * (F * X ^ (M * i)).coeff b

lemma lam_sum (M K L b : ℕ) {ι : Type*} (t : Finset ι) (F : ι → ℤ[X]) :
    lam M K L b (∑ j ∈ t, F j) = ∑ j ∈ t, lam M K L b (F j) := by
  simp only [lam, Finset.sum_mul, finsetSum_coeff, Finset.mul_sum]
  exact Finset.sum_comm

lemma lam_C_mul (M K L b : ℕ) (c : ℤ) (F : ℤ[X]) :
    lam M K L b (C c * F) = c * lam M K L b F := by
  simp only [lam, mul_assoc, coeff_C_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

lemma lam_sub (M K L b : ℕ) (F G : ℤ[X]) :
    lam M K L b (F - G) = lam M K L b F - lam M K L b G := by
  simp only [lam, sub_mul, coeff_sub, mul_sub, Finset.sum_sub_distrib]

/-- lam of G·W as a sum over the coefficients of W. -/
lemma lam_mul (M K L b : ℕ) (G W : ℤ[X]) :
    lam M K L b (G * W)
      = ∑ e ∈ range (W.natDegree + 1), W.coeff e * lam M K L b (G * X ^ e) := by
  conv_lhs => rw [W.as_sum_range_C_mul_X_pow, Finset.mul_sum]
  rw [lam_sum]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [show G * (C (W.coeff e) * X ^ e) = C (W.coeff e) * (G * X ^ e) by ring, lam_C_mul]

lemma lam_mul_bounds (M K L b : ℕ) (G : ℤ[X]) {W : ℤ[X]} (hW : Nonneg W) {lo hi : ℤ}
    (h : ∀ e, e ≤ W.natDegree → lo ≤ lam M K L b (G * X ^ e) ∧ lam M K L b (G * X ^ e) ≤ hi) :
    W.eval 1 * lo ≤ lam M K L b (G * W) ∧ lam M K L b (G * W) ≤ W.eval 1 * hi := by
  have hev : W.eval 1 = ∑ e ∈ range (W.natDegree + 1), W.coeff e := by
    rw [eval_eq_sum_range]; simp
  rw [lam_mul, hev, Finset.sum_mul, Finset.sum_mul]
  constructor
  · exact Finset.sum_le_sum fun e he =>
      mul_le_mul_of_nonneg_left (h e (by have := mem_range.1 he; omega)).1 (hW e)
  · exact Finset.sum_le_sum fun e he =>
      mul_le_mul_of_nonneg_left (h e (by have := mem_range.1 he; omega)).2 (hW e)

/-- Halving: the signed class sum of Φ·(1 − X^M) is twice the coefficient of Φ. -/
lemma lam_half {M : ℕ} (hM : 0 < M) (Φ : ℤ[X]) (n K : ℕ) (hK : Φ.natDegree < K) :
    lam M K (n + 1) (n + M * K) (Φ * (1 - X ^ M)) = 2 * Φ.coeff n := by
  set L := n + 1
  set b := n + M * K
  set φ : ℕ → ℤ := fun i => (Φ * X ^ (M * i)).coeff b
  have hτ : ∀ i, (Φ * (1 - X ^ M) * X ^ (M * i)).coeff b = φ i - φ (i + 1) := by
    intro i
    have h : Φ * (1 - X ^ M) * X ^ (M * i) = Φ * X ^ (M * i) - Φ * X ^ (M * (i + 1)) := by ring
    simp only [φ]
    rw [h, coeff_sub]
  have hKK : K ≤ M * K := Nat.le_mul_of_pos_left K hM
  have hφ0 : φ 0 = 0 := by
    simp only [φ, mul_zero, pow_zero, mul_one]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hφK : φ K = Φ.coeff n := by
    simp only [φ, coeff_mul_X_pow']
    rw [if_pos (by omega : M * K ≤ b)]
    congr 1; omega
  have hφend : φ (K + L) = 0 := by
    simp only [φ, coeff_mul_X_pow']
    rw [if_neg]
    have : L ≤ M * L := Nat.le_mul_of_pos_left L hM
    rw [mul_add]; omega
  rw [lam, sum_range_add]
  have s1 : ∑ i ∈ range K, (if i < K then (-1 : ℤ) else 1) * (Φ * (1 - X ^ M) * X ^ (M * i)).coeff b
      = -(φ 0 - φ K) := by
    rw [← sum_range_sub' φ K, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [if_pos (mem_range.1 hi), hτ]; ring
  have s2 : ∑ i ∈ range L, (if K + i < K then (-1 : ℤ) else 1)
        * (Φ * (1 - X ^ M) * X ^ (M * (K + i))).coeff b = φ K - φ (K + L) := by
    have h := sum_range_sub' (fun i => φ (K + i)) L
    simp only [add_zero] at h
    rw [← h]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [if_neg (by omega), hτ, one_mul, add_assoc]
  rw [s1, s2, hφ0, hφK, hφend]; ring

lemma lam_X_pow_of_not_modEq {M : ℕ} (n K L N : ℕ) (hN : ¬ N ≡ n [MOD M]) :
    lam M K L (n + M * K) (X ^ N) = 0 := by
  rw [lam]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  have hne : ¬ (n + M * K = N + M * i) := by
    intro h
    apply hN
    have h1 : (N + M * i) % M = N % M := Nat.add_mul_mod_self_left _ _ _
    have h2 : (n + M * K) % M = n % M := Nat.add_mul_mod_self_left _ _ _
    show N % M = n % M
    rw [← h1, ← h, h2]
  rw [← pow_add, coeff_X_pow, if_neg hne, mul_zero]

lemma lam_X_pow_of_modEq {M : ℕ} (hM : 0 < M) (n K N : ℕ) (hN : N ≡ n [MOD M])
    (hNb : N ≤ n + M * K) :
    lam M K (n + 1) (n + M * K) (X ^ N) = if N ≤ n then 1 else -1 := by
  set b := n + M * K with hb
  have hNb' : N ≡ b [MOD M] := by
    have h2 : (n + M * K) % M = n % M := Nat.add_mul_mod_self_left _ _ _
    show N % M = b % M
    rw [hb, h2]; exact hN
  obtain ⟨c, hc⟩ := (Nat.modEq_iff_dvd' hNb).1 hNb'
  have hcb : N + M * c = b := by omega
  have hcK : c < K + (n + 1) := by
    apply Nat.lt_of_mul_lt_mul_left (a := M)
    have : n + 1 ≤ M * (n + 1) := Nat.le_mul_of_pos_left _ hM
    rw [mul_add]; omega
  rw [lam, sum_eq_single c]
  · rw [← pow_add, coeff_X_pow, if_pos hcb.symm, mul_one]
    by_cases hNn : N ≤ n
    · rw [if_pos hNn, if_neg]
      intro h
      have : M * c < M * K := Nat.mul_lt_mul_of_pos_left h hM
      omega
    · rw [if_neg hNn, if_pos]
      by_contra h
      push Not at h
      have : M * K ≤ M * c := Nat.mul_le_mul_left M h
      omega
  · intro i _ hne
    have hne' : ¬ (b = N + M * i) := by
      intro h
      apply hne
      have : M * i = M * c := by omega
      exact Nat.eq_of_mul_eq_mul_left hM this
    rw [← pow_add, coeff_X_pow, if_neg hne', mul_zero]
  · intro h; exact absurd (mem_range.2 hcK) h

/-- The signed class sum of f(X^s)·X^e picks out one coefficient of f, with a sign. -/
lemma lam_expand {M s : ℕ} (hM : 0 < M) (hcop : Nat.Coprime s M) {f : ℤ[X]}
    (hdeg : f.natDegree < M) (n K e : ℕ) {f0 : ℕ} (hf0 : f0 < M)
    (hmod : s * f0 + e ≡ n [MOD M]) (hK : s * M + e ≤ M * K) :
    lam M K (n + 1) (n + M * K) (expand ℤ s f * X ^ e)
      = (if s * f0 + e ≤ n then 1 else -1) * f.coeff f0 := by
  have hexp : expand ℤ s f * X ^ e = ∑ j ∈ range M, C (f.coeff j) * X ^ (s * j + e) := by
    conv_lhs => rw [f.as_sum_range' M hdeg]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [expand_monomial, ← C_mul_X_pow_eq_monomial, mul_assoc, ← pow_add, mul_comm j s]
  rw [hexp, lam_sum]
  simp_rw [lam_C_mul]
  rw [sum_eq_single f0]
  · rw [lam_X_pow_of_modEq hM n K _ hmod, mul_comm]
    have : s * f0 ≤ s * M := Nat.mul_le_mul_left s hf0.le
    omega
  · intro j hj hne
    rw [lam_X_pow_of_not_modEq, mul_zero]
    intro h
    apply hne
    have h1 : s * j ≡ s * f0 [MOD M] := Nat.ModEq.add_right_cancel' e (h.trans hmod.symm)
    have h2 : j ≡ f0 [MOD M] := Nat.ModEq.cancel_left_of_coprime (by rwa [Nat.coprime_comm] at hcop) h1
    exact Nat.ModEq.eq_of_lt_of_lt h2 (mem_range.1 hj) hf0
  · intro h; exact absurd (mem_range.2 hf0) h

/-! ## One pair of terms -/

lemma exists_class_index {M s : ℕ} (hM : 1 < M) (hcop : Nat.Coprime s M) (n e : ℕ) :
    ∃ f0, f0 < M ∧ s * f0 + e ≡ n [MOD M] := by
  obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hM
  set c := n + e * (M - 1) with hc
  refine ⟨(m * c) % M, Nat.mod_lt _ (by omega), ?_⟩
  have h1 : (m * c) % M ≡ m * c [MOD M] := Nat.mod_modEq _ _
  have h3 : s * m ≡ 1 [MOD M] := by
    show s * m % M = 1 % M
    rw [hm, Nat.mod_eq_of_lt hM]
  have h4 : s * (m * c) ≡ c [MOD M] := by
    have := h3.mul_right c
    rwa [one_mul, mul_assoc] at this
  have h5 : s * ((m * c) % M) + e ≡ c + e [MOD M] := ((h1.mul_left s).trans h4).add_right e
  refine h5.trans ?_
  have e1 : c + e = n + M * e := by
    have : e * (M - 1) + e = M * e := by
      have hM' : M - 1 + 1 = M := by omega
      calc e * (M - 1) + e = e * (M - 1 + 1) := by ring
        _ = M * e := by rw [hM', mul_comm]
    omega
  rw [e1]
  show (n + M * e) % M = n % M
  exact Nat.add_mul_mod_self_left _ _ _

lemma modEq_two_cases {a b M : ℕ} (ha : a < M) (hb : b < 2 * M) (h : a ≡ b [MOD M]) :
    a = b ∨ a + M = b := by
  by_cases hbM : b < M
  · left; exact h.eq_of_lt_of_lt ha hbM
  · right
    push Not at hbM
    have h2 : a ≡ b - M [MOD M] := by
      show a % M = (b - M) % M
      rw [← Nat.mod_eq_sub_mod hbM]; exact h
    have := h2.eq_of_lt_of_lt ha (by omega)
    omega

/-- The signed class sum of f(X^s)·(1 − X^Q)·X^e is one pair of coefficients of f, bounded by
`pair_bound`. Here M = p·Q, s·t ≡ 1 (mod p), and d = min(t, p − t); the orientation of the pair,
and so which cap bounds which side, depends on whether d = t or d = p − t. -/
lemma pair_lam {p Q M s t d : ℕ} (hMQ : M = p * Q) (hQ : 0 < Q) (hcop : Nat.Coprime s M)
    (hs : 0 < s) {f : ℤ[X]} (hdeg : f.natDegree < M) {Uc Lc X1 Y1 : ℤ}
    (hcap : ∀ k, -Lc ≤ f.coeff k ∧ f.coeff k ≤ Uc)
    (hlow : ∀ N k, k < N * Q → |f.coeff k| ≤ 2 * N)
    (hhigh : ∀ N k, M ≤ k + (N + 1) * Q → |f.coeff k| ≤ 2 * N)
    (hdiff : ∀ N k, |f.coeff (k + N * Q) - f.coeff k| ≤ 2 * N)
    (hUd : (d : ℤ) ≤ Uc) (hLd : (d : ℤ) ≤ Lc)
    (ht1 : 1 ≤ t) (htp : t < p) (hst : s * t ≡ 1 [MOD p])
    (hcase : (d = t ∧ X1 = Lc ∧ Y1 = Uc) ∨ (d = p - t ∧ X1 = Uc ∧ Y1 = Lc))
    (n K e : ℕ) (hK : s * M + (e + Q) ≤ M * K) :
    -(2 * Y1) ≤ lam M K (n + 1) (n + M * K) (expand ℤ s f * (1 - X ^ Q) * X ^ e) ∧
      lam M K (n + 1) (n + M * K) (expand ℤ s f * (1 - X ^ Q) * X ^ e) ≤ 2 * X1 := by
  have hM1 : 1 < M := by
    have : 2 * 1 ≤ p * Q := Nat.mul_le_mul (by omega) hQ
    omega
  have hM : 0 < M := by omega
  obtain ⟨f0, hf0, hfm⟩ := exists_class_index hM1 hcop n e
  obtain ⟨g0, hg0, hgm⟩ := exists_class_index hM1 hcop n (e + Q)
  have e1 : expand ℤ s f * (1 - X ^ Q) * X ^ e
      = expand ℤ s f * X ^ e - expand ℤ s f * X ^ (e + Q) := by ring
  rw [e1, lam_sub, lam_expand hM hcop hdeg n K e hf0 hfm (by omega),
    lam_expand hM hcop hdeg n K (e + Q) hg0 hgm hK]
  -- g0 + t·Q ≡ f0 (mod M)
  have hrel : g0 + t * Q ≡ f0 [MOD M] := by
    have h1 : s * f0 + e ≡ s * g0 + Q + e [MOD M] := by
      have := hfm.trans hgm.symm
      rwa [show s * g0 + (e + Q) = s * g0 + Q + e by ring] at this
    have h2 : s * f0 ≡ s * g0 + Q [MOD M] := Nat.ModEq.add_right_cancel' e h1
    have h3 : s * t * Q ≡ 1 * Q [MOD p * Q] := Nat.ModEq.mul_right' Q hst
    rw [← hMQ, one_mul] at h3
    have h4 : s * (g0 + t * Q) ≡ s * f0 [MOD M] := by
      rw [show s * (g0 + t * Q) = s * g0 + s * t * Q by ring]
      exact (h3.add_left (s * g0)).trans h2.symm
    exact Nat.ModEq.cancel_left_of_coprime (by rwa [Nat.coprime_comm] at hcop) h4
  have htQ : t * Q < M := by rw [hMQ]; exact Nat.mul_lt_mul_of_pos_right htp hQ
  rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · -- d = t: lo = g0, hi = f0
    have hc := modEq_two_cases hf0 (by omega) hrel.symm
    have pb := pair_bound hQ hcap hlow hhigh hdiff hUd hLd (lo := g0) (hi := f0) hg0
      (σl := if s * g0 + (e + Q) ≤ n then 1 else -1) (σh := if s * f0 + e ≤ n then 1 else -1)
      (by split_ifs <;> simp) (by split_ifs <;> simp)
      (by
        rcases hc with h | h
        · left
          refine ⟨h, fun hσ => ?_⟩
          split_ifs at hσ with hh
          · rw [if_pos]
            have a1 : s * f0 = s * g0 + s * (d * Q) := by rw [h]; ring
            have a2 : Q ≤ d * Q := Nat.le_mul_of_pos_left Q ht1
            have a3 : d * Q ≤ s * (d * Q) := Nat.le_mul_of_pos_left _ hs
            omega
        · right; exact h)
    constructor <;> linarith [pb.1, pb.2]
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
    have hc := modEq_two_cases hg0 (by omega) hrel2
    have pb := pair_bound hQ hcap hlow hhigh hdiff hUd hLd (lo := f0) (hi := g0) hf0
      (σl := if s * f0 + e ≤ n then 1 else -1) (σh := if s * g0 + (e + Q) ≤ n then 1 else -1)
      (by split_ifs <;> simp) (by split_ifs <;> simp)
      (by
        rcases hc with h | h
        · left
          refine ⟨h, fun hσ => ?_⟩
          split_ifs at hσ with hh
          · rw [if_pos]
            have a1 : s * f0 ≤ s * g0 := Nat.mul_le_mul_left s (by omega)
            omega
        · right; exact h)
    exact pb

/-! ## The caps on the coefficients of Φ_pqr -/

/-- Bzdęga's upper cap, as a function of a = q⁻¹ and b = r⁻¹ modulo p. -/
def capU (p a b : ℕ) : ℕ :=
  min (min a b) (min (p - a) (p - b))
    + (if p < a + b then min (a + b - p) (2 * p - a - b) else min (a + b) (p - a - b))

/-- Bzdęga's lower cap. -/
def capL (p a b : ℕ) : ℕ :=
  min (min a b) (min (p - a) (p - b))
    + (if b ≤ a then min (a - b) (p + b - a) else min (b - a) (p + a - b))

lemma caps_arith {p a b d : ℕ} (ha1 : 1 ≤ a) (ha : a < p) (hb1 : 1 ≤ b) (hb : b < p)
    (hd : d ≤ min b (p - b)) :
    max (capU p a b) d + max (capL p a b) d ≤ p ∧
      max (capU p a b) d + min a (p - a) ≤ p ∧ max (capL p a b) d + min a (p - a) ≤ p := by
  unfold capU capL
  split_ifs <;> omega

/-- 4(pA + p − μ) ≤ p²q for the Lam–Leung numbers, A = a'b', μ = min(b, b'). -/
lemma final_arith {a a' b b' p q μ : ℤ} (hp : p = b + b') (hq : q = a + a')
    (h : a * p + b * q = p * q + 1) (hq0 : 0 ≤ q) (hμ : μ = min b b') (hc : b ≤ b' ∨ 4 ≤ q) :
    4 * (p * (a' * b') + p - μ) ≤ p ^ 2 * q := by
  subst hp hq
  have e : (b + b') * a' = b * (a + a') - 1 := by linear_combination (-1 : ℤ) * h
  have e2 : (b + b') * (a' * b') = (b * (a + a') - 1) * b' := by rw [← e]; ring
  rw [e2]
  rcases le_or_gt b b' with hle | hlt
  · rw [hμ, min_eq_left hle]
    nlinarith [mul_nonneg (sq_nonneg (b - b')) hq0]
  · rw [hμ, min_eq_right hlt.le]
    have h4 : 4 ≤ a + a' := by
      rcases hc with hc | hc
      · linarith
      · exact hc
    have h1 : 1 ≤ b - b' := by linarith
    have h2 : 0 ≤ (b - b') * (a + a') - 4 := by nlinarith
    nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ b - b') h2]

lemma final_combine {Φn X1 Y1 A p q μ Lp Ln : ℤ} (hlam : Lp - Ln = 2 * Φn)
    (bp : (A + 1) * p * (-(2 * Y1)) ≤ Lp ∧ Lp ≤ (A + 1) * p * (2 * X1))
    (bn : A * p * (-(2 * Y1)) ≤ Ln ∧ Ln ≤ A * p * (2 * X1))
    (x1 : X1 + Y1 ≤ p) (x2 : X1 + μ ≤ p) (x3 : Y1 + μ ≤ p) (hA0 : 0 ≤ A) (hp0 : 0 ≤ p)
    (D : 4 * (p * A + p - μ) ≤ p ^ 2 * q) : 4 * |Φn| ≤ p ^ 3 * q := by
  have h1 := mul_le_mul_of_nonneg_right x1 hA0
  have C1 : X1 * (A + 1) + Y1 * A ≤ p * A + p - μ := by nlinarith
  have C2 : Y1 * (A + 1) + X1 * A ≤ p * A + p - μ := by nlinarith
  have E1 := mul_le_mul_of_nonneg_left C1 hp0
  have E2 := mul_le_mul_of_nonneg_left C2 hp0
  have E3 := mul_le_mul_of_nonneg_left D hp0
  obtain ⟨bp1, bp2⟩ := bp
  obtain ⟨bn1, bn2⟩ := bn
  rcases abs_cases Φn with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith

/-! ## The four-prime identity without an order on r, s -/

theorem quaternary_identity' {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (hpq : p ≠ q) (hrp : r ≠ p) (hrq : r ≠ q) (hsp : s ≠ p) (hsq : s ≠ q)
    (hsr : s ≠ r) :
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

lemma pos_of_mul_modEq_one {p x y : ℕ} (hp : 1 < p) (h : x * y ≡ 1 [MOD p]) : 1 ≤ x := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · have h' : (0 * y) % p = 1 % p := h
    rw [zero_mul, Nat.zero_mod, Nat.mod_eq_of_lt hp] at h'
    omega
  · exact hx

/-! ## The quarter bound -/

/-- The quarter bound when ‖s⁻¹‖ ≤ ‖r⁻¹‖ modulo p (no order between r and s is assumed). -/
theorem quarter_core {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (hpq : p < q) (hrp : r ≠ p) (hrq : r ≠ q) (hsp : s ≠ p) (hsq : s ≠ q)
    (hsr : s ≠ r)
    (hd : min (dtA p q s q) (p - dtA p q s q) ≤ min (dtA p q r q) (p - dtA p q r q)) (n : ℕ) :
    4 * |(cyclotomic (p * q * r * s) ℤ).coeff n| ≤ p ^ 3 * q := by
  have := Fact.mk hp
  have hp2 := hp.two_le
  have cpq : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 hpq.ne
  have cqr : Nat.Coprime q r := (Nat.coprime_primes hq hr).2 (Ne.symm hrq)
  have crp : Nat.Coprime r p := (Nat.coprime_primes hr hp).2 hrp
  have cqs : Nat.Coprime q s := (Nat.coprime_primes hq hs).2 (Ne.symm hsq)
  have csp : Nat.Coprime s p := (Nat.coprime_primes hs hp).2 hsp
  have csr : Nat.Coprime s r := (Nat.coprime_primes hs hr).2 hsr
  have tr : DtTriple p q r := ⟨hp.two_le, hq.two_le, hr.two_le, cpq, cqr, crp⟩
  have ts : DtTriple p q s := ⟨hp.two_le, hq.two_le, hs.two_le, cpq, cqs, csp⟩
  -- the three inverses modulo p
  have hwr : dtA p q r q * r ≡ 1 [MOD p] := dtA_inv tr
  have hts : dtA p q s q * s ≡ 1 [MOD p] := dtA_inv ts
  have huq : dtA p q r r * q ≡ 1 [MOD p] := by
    have := dtA_inv tr.swap
    rwa [dtA_swap] at this
  have hu1 := pos_of_mul_modEq_one hp.one_lt huq
  have hw1 := pos_of_mul_modEq_one hp.one_lt hwr
  have ht1 := pos_of_mul_modEq_one hp.one_lt hts
  have hup : dtA p q r r < p := dtA_lt q r _
  have hwp : dtA p q r q < p := dtA_lt q r _
  have htp : dtA p q s q < p := dtA_lt q s _
  have hU := dt_bzdega_upper hp hq hr hpq.ne hrp hrq
  have hL := dt_bzdega_lower hp hq hr hpq.ne hrp hrq
  have hcaps := caps_arith (d := min (dtA p q s q) (p - dtA p q s q)) hu1 hup hw1 hwp hd
  generalize dtA p q r r = u at *
  generalize dtA p q r q = w at *
  generalize dtA p q s q = t at *
  set d := min t (p - t) with hdd
  -- Lam–Leung numbers; b = u
  obtain ⟨a, b, a', b', ha, hb, hab⟩ := exists_lam_leung hp hq hpq.ne
  have hbu : b = u := by
    have h1 : b * q ≡ 1 [MOD p] := by
      show b * q % p = 1 % p
      have e1 : (b * q + p * a) % p = b * q % p := Nat.add_mul_mod_self_left _ _ _
      have e2 : (1 + p * q) % p = 1 % p := Nat.add_mul_mod_self_left _ _ _
      rw [← e1, ← e2]
      congr 1
      rw [mul_comm p a]; omega
    have h2 : b ≡ u [MOD p] :=
      Nat.ModEq.cancel_right_of_coprime cpq
        (h1.trans huq.symm)
    by_cases hbp : b < p
    · exact h2.eq_of_lt_of_lt hbp hup
    · exfalso
      have hbe : b = p := by omega
      have h3 : b % p = u % p := h2
      rw [hbe, Nat.mod_self, Nat.mod_eq_of_lt hup] at h3
      omega
  rw [hbu] at hb hab
  clear hbu b
  -- sizes
  have hQpos : 0 < q * r := Nat.mul_pos hq.pos hr.pos
  have hMQ : p * q * r = p * (q * r) := mul_assoc _ _ _
  have hM1 : 1 < p * q * r := by
    have := Nat.mul_le_mul (Nat.mul_le_mul hp.two_le hq.two_le) hr.two_le
    omega
  have hcop : Nat.Coprime s (p * q * r) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right csp cqs.symm) csr
  have hdeg : (cyclotomic (p * q * r) ℤ).natDegree < p * q * r := by
    rw [natDegree_cyclotomic]; exact Nat.totient_lt _ hM1
  -- the step facts for the coefficients of Φ_pqr
  have hstep := ternary_step hp hq hr hpq.ne hrp hrq
  have h0 : ∀ k, k < q * r → |(cyclotomic (p * q * r) ℤ).coeff k| ≤ 2 := by
    intro k hk
    have h := hstep k
    rwa [mul_sub, mul_one, coeff_sub, coeff_mul_X_pow', if_neg (by omega), sub_zero] at h
  have hs1 : ∀ k, |(cyclotomic (p * q * r) ℤ).coeff (k + q * r)
      - (cyclotomic (p * q * r) ℤ).coeff k| ≤ 2 := by
    intro k
    have h := hstep (k + q * r)
    rwa [mul_sub, mul_one, coeff_sub, coeff_mul_X_pow', if_pos (by omega),
      Nat.add_sub_cancel] at h
  have hz : ∀ k, p * q * r ≤ k + q * r → (cyclotomic (p * q * r) ℤ).coeff k = 0 := by
    intro k hk
    apply coeff_eq_zero_of_natDegree_lt
    rw [natDegree_cyclotomic, hMQ,
      Nat.totient_mul (Nat.Coprime.mul_right cpq crp.symm), Nat.totient_prime hp]
    have hqr1 : 1 < q * r := by
      have := Nat.mul_le_mul hq.two_le hr.two_le; omega
    have h1 : Nat.totient (q * r) < q * r := Nat.totient_lt _ hqr1
    have h2 : (p - 1) * Nat.totient (q * r) < (p - 1) * (q * r) :=
      Nat.mul_lt_mul_of_pos_left h1 (by omega)
    have h3 : (p - 1) * (q * r) + q * r = p * q * r := by
      have : p - 1 + 1 = p := by omega
      calc (p - 1) * (q * r) + q * r = (p - 1 + 1) * (q * r) := by ring
        _ = p * q * r := by rw [this, mul_assoc]
    omega
  have hlow := step_low h0 hs1
  have hhigh := step_high hz hs1
  have hdiff := step_diff hs1
  -- caps
  set Uc : ℕ := max (capU p u w) d with hUc
  set Lc : ℕ := max (capL p u w) d with hLc
  have hcap : ∀ k, -(Lc : ℤ) ≤ (cyclotomic (p * q * r) ℤ).coeff k
      ∧ (cyclotomic (p * q * r) ℤ).coeff k ≤ (Uc : ℤ) := by
    intro k
    have h1 : (cyclotomic (p * q * r) ℤ).coeff k ≤ ((capU p u w : ℕ) : ℤ) := hU k
    have h2 : -(cyclotomic (p * q * r) ℤ).coeff k ≤ ((capL p u w : ℕ) : ℤ) := hL k
    have h3 : ((capU p u w : ℕ) : ℤ) ≤ (Uc : ℤ) := by exact_mod_cast le_max_left _ _
    have h4 : ((capL p u w : ℕ) : ℤ) ≤ (Lc : ℤ) := by exact_mod_cast le_max_left _ _
    constructor <;> linarith
  have hUd : (d : ℤ) ≤ (Uc : ℤ) := by exact_mod_cast le_max_right _ _
  have hLd : (d : ℤ) ≤ (Lc : ℤ) := by exact_mod_cast le_max_right _ _
  -- orientation
  obtain ⟨X1, Y1, hcase⟩ : ∃ X1 Y1 : ℤ,
      (d = t ∧ X1 = Lc ∧ Y1 = Uc) ∨ (d = p - t ∧ X1 = Uc ∧ Y1 = Lc) := by
    rcases le_total t (p - t) with h | h
    · exact ⟨Lc, Uc, Or.inl ⟨min_eq_left h, rfl, rfl⟩⟩
    · exact ⟨Uc, Lc, Or.inr ⟨min_eq_right h, rfl, rfl⟩⟩
  have hXY : X1 + Y1 ≤ p ∧ X1 + min (u : ℤ) b' ≤ p ∧ Y1 + min (u : ℤ) b' ≤ p ∧ 0 ≤ X1 ∧ 0 ≤ Y1 := by
    have hb' : b' = p - u := by omega
    obtain ⟨c1, c2, c3⟩ := hcaps
    have c1' : (Uc : ℤ) + Lc ≤ p := by exact_mod_cast c1
    have c2' : (Uc : ℤ) + min (u : ℤ) b' ≤ p := by rw [hb']; exact_mod_cast c2
    have c3' : (Lc : ℤ) + min (u : ℤ) b' ≤ p := by rw [hb']; exact_mod_cast c3
    have hU0 : (0 : ℤ) ≤ Uc := by positivity
    have hL0 : (0 : ℤ) ≤ Lc := by positivity
    rcases hcase with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · exact ⟨by linarith, c3', c2', hL0, hU0⟩
    · exact ⟨c1', c2', c3', hU0, hL0⟩
  -- the polynomials
  set Φ := cyclotomic (p * q * r * s) ℤ
  set U := geomP p a * geomP q u
  set V := X * (geomP p a' * geomP q b')
  set Er := geomP r p
  have hUn : Nonneg U := (nonneg_geomP _ _).mul (nonneg_geomP _ _)
  have hVn : Nonneg V := by
    have := (nonneg_X_pow 1).mul ((nonneg_geomP p a').mul (nonneg_geomP q b'))
    simpa using this
  have hEr : Nonneg Er := nonneg_geomP _ _
  have hWp : Nonneg (U * Er) := hUn.mul hEr
  have hWn : Nonneg (V * Er) := hVn.mul hEr
  have eWp : (U * Er).eval 1 = (a * u : ℕ) * p := by simp [U, Er, eval_geomP]
  have eWn : (V * Er).eval 1 = (a' * b' : ℕ) * p := by simp [V, Er, eval_geomP]
  set G := expand ℤ s (cyclotomic (p * q * r) ℤ) * (1 - X ^ (q * r))
  have hid : Φ * (1 - X ^ (p * q * r)) = G * (U * Er) - G * (V * Er) := by
    rw [quaternary_identity' hp hq hr hs hpq.ne hrp hrq hsp hsq hsr,
      lam_leung hp hq hpq.ne ha hb hab]
    simp only [G, U, V, Er]
    ring
  set K := Φ.natDegree + 1 + s * (p * q * r) + (U * Er).natDegree + (V * Er).natDegree + q * r
  have hKK : K ≤ p * q * r * K := Nat.le_mul_of_pos_left K (by omega)
  have hlam := lam_half (M := p * q * r) (by omega) Φ n K (by omega)
  rw [hid, lam_sub] at hlam
  have hmono : ∀ e, e ≤ (U * Er).natDegree + (V * Er).natDegree →
      -(2 * Y1) ≤ lam (p * q * r) K (n + 1) (n + p * q * r * K) (G * X ^ e) ∧
        lam (p * q * r) K (n + 1) (n + p * q * r * K) (G * X ^ e) ≤ 2 * X1 := fun e he =>
    pair_lam hMQ hQpos hcop hs.pos hdeg hcap hlow hhigh hdiff hUd hLd ht1 htp
      (by rw [mul_comm]; exact hts) hcase n K e (by omega)
  have bp := lam_mul_bounds (p * q * r) K (n + 1) (n + p * q * r * K) G hWp
    (fun e he => hmono e (by omega))
  have bn := lam_mul_bounds (p * q * r) K (n + 1) (n + p * q * r * K) G hWn
    (fun e he => hmono e (by omega))
  rw [eWp] at bp
  rw [eWn] at bn
  -- arithmetic
  obtain ⟨x1, x2, x3, x4, x5⟩ := hXY
  have hp0 : (0 : ℤ) ≤ p := by positivity
  have hq0 : (0 : ℤ) ≤ q := by positivity
  have hpz : (p : ℤ) = u + b' := by exact_mod_cast hb.symm
  have hqz : (q : ℤ) = a + a' := by exact_mod_cast ha.symm
  have habz : (a : ℤ) * p + u * q = p * q + 1 := by exact_mod_cast hab
  set A : ℤ := (a' : ℤ) * b' with hA
  have hA0 : 0 ≤ A := by positivity
  have hab1 : (a : ℤ) * u = A + 1 := by
    have habz2 : (a : ℤ) * (u + b') + u * (a + a') = (u + b') * (a + a') + 1 := by
      rw [← hpz, ← hqz]; exact habz
    rw [hA]; linear_combination habz2
  have hc : (u : ℤ) ≤ b' ∨ (4 : ℤ) ≤ q := by
    by_cases h2 : p = 2
    · left
      have : u ≤ b' := by omega
      exact_mod_cast this
    · right
      have : 4 ≤ q := by omega
      exact_mod_cast this
  have D := final_arith (μ := min (u : ℤ) b') hpz hqz habz hq0 rfl hc
  rw [← hA] at D
  push_cast at bp bn
  rw [hab1] at bp
  rw [← hA] at bn
  exact final_combine hlam bp bn x1 x2 x3 hA0 hp0 D

/-- **The constant 1/4 for four primes.** For primes p < q < r < s, every coefficient a of
Φ_pqrs satisfies 4·|a| ≤ p³·q, i.e. A(pqrs) ≤ p³·q/4. -/
theorem quaternary_bound_quarter {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (hpq : p < q) (hqr : q < r) (hrs : r < s) (n : ℕ) :
    4 * |(cyclotomic (p * q * r * s) ℤ).coeff n| ≤ p ^ 3 * q := by
  rcases le_total (min (dtA p q s q) (p - dtA p q s q)) (min (dtA p q r q) (p - dtA p q r q))
    with h | h
  · exact quarter_core hp hq hr hs hpq (by omega) (by omega) (by omega) (by omega) (by omega) h n
  · have := quarter_core hp hq hs hr hpq (by omega) (by omega) (by omega) (by omega) (by omega) h n
    rwa [show p * q * s * r = p * q * r * s by ring] at this

end QuaternaryBound
