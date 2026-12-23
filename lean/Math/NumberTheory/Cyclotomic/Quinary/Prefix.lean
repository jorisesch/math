import Math.NumberTheory.Cyclotomic.Quinary.Window
import Math.NumberTheory.Cyclotomic.M17.Kaplan

/-!
# Prefix sums of `Φ_pq` (Lemma 4A.4a) and Theorems 4A.4g, 4A.4h, 4A.4i

Notes: `notes/coordinated-proof/README.md`, §4A.4. Write `B(t) = [t ∈ p ℕ + q ℕ]` (`Bv`),
`b_e = a_pq(e)`, `g = φ(pq)` and `P_I(c) = Σ_{e ≤ I} b_e ψ_pq(c - e)` on residues mod `pq`.

* `prefix_B`: `Σ_{e ≤ t} b_e = B(t)` for `t < pq` (from the Kaplan count of `Φ_pq`).
* `prefix_P` (Lemma 4A.4a): `P_I(c) = S_I((c - q) mod pq) - S_I(c)`, `S_I(a) = B(min(a, I)) - B(min(a - p, I))`.
* `prefix_symm`: `P_I(c) = P_{g-1-I}(-c)`.
* `Bv_zero_of_eq`: `B(t) = 0` when `t ≡ k₀ q (mod p)`, `k₀ < p`, `t < k₀ q`.
* `Base.coeff_r_one` (Theorem 4A.4g, `r ≡ 1 (mod pq)`, `q ≢ ±1 (mod p)`): a coefficient `3`.
* `Base.coeff_r_neg_one` (Theorem 4A.4h, `r ≡ -1`, `2 ≤ q mod p < p / 2`): a coefficient `3`.
* `Base.coeff_r_neg_one'` (Theorem 4A.4i, `r ≡ -1`, `q⁻¹ mod p ∈ [2, p / 2)`): a coefficient `-3`.
* `Base.coeff_r_one_q_one` (Theorem 4A.4j, `r ≡ 1`, `q ≡ 1 (mod p)`, `5 ≤ p`): a coefficient `-3`.
* `diffB_small`, `diffB_mid`: `B(t) - B(t - p) = [t = 0]` below `q`, `= [t = q]` on `[q, 2q)`.
* `three_le_height_r_one`, `three_le_height_r_neg_one`, `three_le_height_r_neg_one'`,
  `three_le_height_r_one_q_one`: the same
  for `s w ≡ ±1 (mod pqr)`, by Kaplan's reflection.

All three use Lemma 4A.4b for general `e₀` (`Base.coeff_general_e` in `Window.lean`).
-/

open Polynomial Finset

namespace Quinary.Window

open Classical in
/-- The indicator of the semigroup `p ℕ + q ℕ`, in the form `∃ j < p, j q ≤ t, p ∣ t - j q`. -/
noncomputable def Bv (p q t : ℕ) : ℤ :=
  if ∃ j, j < p ∧ j * q ≤ t ∧ p ∣ t - j * q then 1 else 0

variable {p q : ℕ}

lemma coeff_pq_B (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {k : ℕ} (hk : k < p * q) :
    (cyclotomic (p * q) ℤ).coeff k = Bv p q k - (if 1 ≤ k then Bv p q (k - 1) else 0) := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Fact q.Prime := ⟨hq⟩
  classical
  rw [M17.cyclotomic_pq_coeff_eq_rep p q hpq k hk, Bv]
  by_cases h1 : 1 ≤ k
  · rw [if_pos h1, Bv]
    simp only [h1, true_and]
  · simp only [h1, false_and, if_false]

/-- `Σ_{e ≤ t} a_pq(e) = B(t)` for `t < pq`. -/
theorem prefix_B (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    ∀ t, t < p * q → ∑ e ∈ range (t + 1), (cyclotomic (p * q) ℤ).coeff e = Bv p q t := by
  intro t
  induction t with
  | zero =>
    intro h
    rw [sum_range_one, coeff_pq_B hp hq hpq h, if_neg (by omega), sub_zero]
  | succ t ih =>
    intro h
    rw [sum_range_succ, ih (by omega), coeff_pq_B hp hq hpq h, if_pos (by omega),
      Nat.add_sub_cancel]
    ring

lemma B_lt_q (hp : p.Prime) {t : ℕ} (ht : t < q) : Bv p q t = if p ∣ t then 1 else 0 := by
  classical
  rw [Bv]
  congr 1
  apply propext
  constructor
  · rintro ⟨j, -, hj, hd⟩
    have : j = 0 := by
      rcases Nat.eq_zero_or_pos j with h | h
      · exact h
      · exfalso; have : q ≤ j * q := Nat.le_mul_of_pos_left q h; omega
    subst this; simpa using hd
  · intro h; exact ⟨0, hp.pos, by simp, by simpa using h⟩

lemma B_lt_two_q (hp : p.Prime) (hpq : p < q) {t : ℕ} (ht1 : q ≤ t) (ht : t < 2 * q) :
    Bv p q t = if p ∣ t ∨ p ∣ t - q then 1 else 0 := by
  classical
  rw [Bv]
  congr 1
  apply propext
  constructor
  · rintro ⟨j, -, hj, hd⟩
    have : j ≤ 1 := by
      by_contra h
      have : 2 * q ≤ j * q := Nat.mul_le_mul_right q (by omega)
      omega
    rcases Nat.lt_or_ge j 1 with h | h
    · have : j = 0 := by omega
      subst this; left; simpa using hd
    · have : j = 1 := by omega
      subst this; right; simpa using hd
  · rintro (h | h)
    · exact ⟨0, hp.pos, by simp, by simpa using h⟩
    · exact ⟨1, hp.one_lt, by omega, by simpa using h⟩

/-- `(c - e).val + e` is `c.val` or `c.val + n`. -/
lemma val_sub_add {n : ℕ} [NeZero n] (c : ZMod n) {e : ℕ} (he : e < n) :
    (c - (e : ZMod n)).val + e = c.val ∨ (c - (e : ZMod n)).val + e = c.val + n := by
  have h1 : (((c - (e : ZMod n)).val + e : ℕ) : ZMod n) = ((c.val : ℕ) : ZMod n) := by
    push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
  rw [ZMod.natCast_eq_natCast_iff'] at h1
  have hv := ZMod.val_lt (c - (e : ZMod n))
  have hc := ZMod.val_lt c
  rw [Nat.mod_eq_of_lt hc] at h1
  have := Nat.div_add_mod ((c - (e : ZMod n)).val + e) n
  rw [h1] at this
  have hd : ((c - (e : ZMod n)).val + e) / n < 2 := by
    rw [Nat.div_lt_iff_lt_mul (NeZero.pos n)]; omega
  interval_cases h : ((c - (e : ZMod n)).val + e) / n <;> [left; right] <;> nlinarith

lemma Bv_one {t j : ℕ} (hj : j < p) (hjt : j * q ≤ t) (hd : p ∣ t - j * q) : Bv p q t = 1 := by
  classical
  rw [Bv, if_pos ⟨j, hj, hjt, hd⟩]

lemma ndvd_mul_add {k d : ℕ} (hd0 : 0 < d) (hdp : d < p) : ¬ p ∣ p * k + d := by
  intro h
  have := Nat.le_of_dvd hd0 ((Nat.dvd_add_right ⟨k, rfl⟩).1 h)
  omega

/-- `S_I(a) = B(min(a, I)) - B(min(a - p, I))`, the second term `0` when `a < p`. -/
noncomputable def Sv (p q I a : ℕ) : ℤ :=
  Bv p q (min a I) - if p ≤ a then Bv p q (min (a - p) I) else 0

lemma low_sum (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {I c : ℕ} (hI : I < p * q)
    (hc : c < p * q) :
    ∑ e ∈ range (I + 1), (cyclotomic (p * q) ℤ).coeff e * (if e ≤ c ∧ c < e + p then 1 else 0)
      = Sv p q I c := by
  classical
  have hsplit : ∀ e, (if e ≤ c ∧ c < e + p then (1 : ℤ) else 0)
      = (if e ≤ c then 1 else 0) - (if e + p ≤ c then 1 else 0) := by
    intro e; split_ifs <;> omega
  simp only [hsplit, mul_sub, mul_ite, mul_one, mul_zero, sum_sub_distrib]
  rw [← sum_filter, ← sum_filter]
  have h1 : (range (I + 1)).filter (fun e => e ≤ c) = range (min c I + 1) := by
    ext e; simp only [mem_filter, mem_range]; omega
  rw [h1, prefix_B hp hq hpq _ (by omega), Sv]
  congr 1
  split_ifs with hpc
  · have h2 : (range (I + 1)).filter (fun e => e + p ≤ c) = range (min (c - p) I + 1) := by
      ext e; simp only [mem_filter, mem_range]; omega
    rw [h2, prefix_B hp hq hpq _ (by omega)]
  · rw [sum_eq_zero]
    intro e he
    simp only [mem_filter] at he
    omega

lemma cast_sub_val {n c e : ℕ} [NeZero n] (hc : c < n) (he : e ≤ n) :
    ((c : ZMod n) - (e : ZMod n)).val = if e ≤ c then c - e else c + n - e := by
  have h : (c : ZMod n) - (e : ZMod n) = ((if e ≤ c then c - e else c + n - e : ℕ) : ZMod n) := by
    split_ifs with h
    · rw [Nat.cast_sub h]
    · rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero]
  rw [h, ZMod.val_natCast, Nat.mod_eq_of_lt (by split_ifs <;> omega)]

/-- **Lemma 4A.4a.** For `I + p + q ≤ pq` and `c < pq`,
`P_I(c) = Σ_{e ≤ I} a_pq(e) ψ_pq(c - e) = S_I((c - q) mod pq) - S_I(c)`. -/
theorem prefix_P (hp : p.Prime) (hq : q.Prime) (hpq : p < q) {I c : ℕ}
    (hI : I + p + q ≤ p * q) (hc : c < p * q) :
    ∑ e ∈ range (I + 1), (cyclotomic (p * q) ℤ).coeff e
        * Ψ (p * q) ((c : ZMod (p * q)) - (e : ZMod (p * q)))
      = Sv p q I (if q ≤ c then c - q else c + p * q - q) - Sv p q I c := by
  have hne : p ≠ q := by omega
  haveI : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have hp1 := hp.one_lt
  set c' := if q ≤ c then c - q else c + p * q - q with hc'
  have hc'n : c' < p * q := by rw [hc']; split_ifs <;> omega
  have hterm : ∀ e ∈ range (I + 1), (cyclotomic (p * q) ℤ).coeff e
      * Ψ (p * q) ((c : ZMod (p * q)) - (e : ZMod (p * q)))
      = (cyclotomic (p * q) ℤ).coeff e * (if e ≤ c' ∧ c' < e + p then 1 else 0)
        - (cyclotomic (p * q) ℤ).coeff e * (if e ≤ c ∧ c < e + p then 1 else 0) := by
    intro e he
    have he' := mem_range.1 he
    rw [← mul_sub, Ψ, cast_sub_val hc (by omega), psi_pq_coeff hp hq hne]
    congr 1
    rw [hc']
    split_ifs <;> omega
  rw [sum_congr rfl hterm, sum_sub_distrib, low_sum hp hq hne (by omega) hc'n,
    low_sum hp hq hne (by omega) hc]

lemma Bv_zero_of {t : ℕ} (hp : p.Prime) (hpq : p < q) (ht1 : q ≤ t) (ht : t < 2 * q)
    (h0 : ¬ p ∣ t) (h1 : ¬ p ∣ t - q) : Bv p q t = 0 := by
  rw [B_lt_two_q hp hpq ht1 ht, if_neg (by tauto)]

lemma coeff_q (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hq1 : q % p ≠ 1) :
    (cyclotomic (p * q) ℤ).coeff q = 1 := by
  have hne : p ≠ q := by omega
  have hq0 : q % p ≠ 0 := fun h =>
    hne ((Nat.prime_dvd_prime_iff_eq hp hq).1 (Nat.dvd_of_mod_eq_zero h))
  have hqd := Nat.div_add_mod q p
  rw [coeff_pq_B hp hq hne (by nlinarith [hp.two_le]), if_pos hq.one_lt.le,
    Bv_one (j := 1) hp.one_lt (by omega) (by simp), B_lt_q hp (by omega : q - 1 < q),
    if_neg (by
      rw [show q - 1 = p * (q / p) + (q % p - 1) by omega]
      exact ndvd_mul_add (by omega) (by have := Nat.mod_lt q hp.pos; omega))]
  norm_num

lemma totient_pq (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    (p * q).totient + p + q = p * q + 1 := by
  rw [Nat.totient_mul ((Nat.coprime_primes hp hq).2 hpq), Nat.totient_prime hp,
    Nat.totient_prime hq]
  have := hp.one_lt; have := hq.one_lt
  zify [hp.one_lt.le, hq.one_lt.le]; ring

/-- `ψ_pq(z) = -ψ_pq(q + p - 1 - z)`, on residues. -/
lemma Psi_antisymm (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (z : ZMod (p * q)) :
    Ψ (p * q) z = - Ψ (p * q) (((q + p - 1 : ℕ) : ZMod (p * q)) - z) := by
  have hne : p ≠ q := by omega
  haveI : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have hq2 : 2 * q ≤ p * q := Nat.mul_le_mul_right q hp.two_le
  have hv := ZMod.val_lt z
  conv_rhs => rw [← ZMod.natCast_zmod_val z]
  rw [Ψ, Ψ, cast_sub_val (by omega) hv.le, psi_pq_coeff hp hq hne, psi_pq_coeff hp hq hne]
  split_ifs <;> omega

/-- **The symmetry of the prefix sums**: `P_I(c) = P_{g-1-I}(-c)`, from the palindrome of `Φ_pq`,
the antisymmetry of `ψ_pq` and `P_g = 0`. -/
lemma prefix_symm (hp : p.Prime) (hq : q.Prime) (hpq : p < q) {I : ℕ}
    (hI : I + 1 ≤ (p * q).totient) (c : ZMod (p * q)) :
    ∑ e ∈ range (I + 1), (cyclotomic (p * q) ℤ).coeff e * Ψ (p * q) (c - (e : ZMod (p * q)))
      = ∑ e ∈ range ((p * q).totient - I), (cyclotomic (p * q) ℤ).coeff e
          * Ψ (p * q) (-c - (e : ZMod (p * q))) := by
  have hne : p ≠ q := by omega
  have hn2 : 2 ≤ p * q := by nlinarith [hp.two_le, hq.two_le]
  have hg := totient_pq hp hq hne
  set g := (p * q).totient with hgdef
  have hfull := cyclic hn2 (-c)
  rw [← hgdef, ← sum_range_add_sum_Ico _ (by omega : g - I ≤ g + 1)] at hfull
  have hrefl : ∑ e ∈ Ico (g - I) (g + 1), (cyclotomic (p * q) ℤ).coeff e
      * Ψ (p * q) (-c - (e : ZMod (p * q)))
      = - ∑ e ∈ range (I + 1), (cyclotomic (p * q) ℤ).coeff e
          * Ψ (p * q) (c - (e : ZMod (p * q))) := by
    rw [sum_Ico_eq_sum_range, show g + 1 - (g - I) = I + 1 by omega,
      ← sum_range_reflect, ← sum_neg_distrib]
    refine sum_congr rfl fun k hk => ?_
    have hk' := mem_range.1 hk
    rw [show g - I + (I + 1 - 1 - k) = g - k by omega,
      ← Column.cyclotomic_coeff_symm hn2 (by omega : k ≤ g), ← hgdef,
      Psi_antisymm hp hq hpq (c - (k : ZMod (p * q)))]
    have hcast : ((q + p - 1 : ℕ) : ZMod (p * q)) - (c - (k : ZMod (p * q)))
        = -c - ((g - k : ℕ) : ZMod (p * q)) := by
      have h1 : ((g + p + q : ℕ) : ZMod (p * q)) = ((p * q + 1 : ℕ) : ZMod (p * q)) := by rw [hg]
      have hn0 : ((p * q : ℕ) : ZMod (p * q)) = 0 := ZMod.natCast_self _
      push_cast at h1 hn0
      rw [Nat.cast_sub (by omega : k ≤ g), Nat.cast_sub (by omega : 1 ≤ q + p)]
      push_cast
      linear_combination h1 + hn0
    rw [hcast]
    ring
  linarith

lemma ndvd_of_eq {t K M d : ℕ} (heq : t + p * K = p * M + d) (hd0 : 0 < d) (hdp : d < p) :
    ¬ p ∣ t := fun h => ndvd_mul_add hd0 hdp (heq ▸ dvd_add h (dvd_mul_right p K))

lemma Bv_small {t K M d : ℕ} (hp : p.Prime) (ht : t < q) (heq : t + p * K = p * M + d)
    (hd0 : 0 < d) (hdp : d < p) : Bv p q t = 0 := by
  rw [B_lt_q hp ht, if_neg (ndvd_of_eq heq hd0 hdp)]

/-- `B(t) = 0` when `t ≡ k₀ q (mod p)` with `k₀ < p` and `t < k₀ q`: the least element of the
semigroup in the class of `t` is `k₀ q`. -/
lemma Bv_zero_of_eq (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {t k0 K M : ℕ} (hk0 : k0 < p)
    (hlt : t < k0 * q) (heq : t + p * K = k0 * q + p * M) : Bv p q t = 0 := by
  classical
  rw [Bv, if_neg]
  rintro ⟨k, hk, hkt, hd⟩
  have h1 : k * q ≡ t [MOD p] := (Nat.modEq_iff_dvd' hkt).2 hd
  have h2 : t ≡ k0 * q [MOD p] := by
    have : t + p * K ≡ k0 * q + p * M [MOD p] := by rw [heq]
    have e1 : t + p * K ≡ t [MOD p] := by
      simp [Nat.ModEq, Nat.add_mul_mod_self_left]
    have e2 : k0 * q + p * M ≡ k0 * q [MOD p] := by
      simp [Nat.ModEq, Nat.add_mul_mod_self_left]
    exact e1.symm.trans (this.trans e2)
  have hcop : Nat.gcd p q = 1 := (Nat.coprime_primes hp hq).2 hpq
  have h3 : k ≡ k0 [MOD p] := Nat.ModEq.cancel_right_of_coprime hcop (h1.trans h2)
  have := Nat.ModEq.eq_of_lt_of_lt h3 hk hk0
  subst this
  omega

lemma Bv_one_of_eq (hp : p.Prime) {t K M : ℕ} (heq : t + p * K = p * M) : Bv p q t = 1 := by
  have h : p ∣ t + p * K := heq ▸ dvd_mul_right p M
  exact Bv_one (j := 0) hp.pos (by simp) (by simpa using (Nat.dvd_add_left (dvd_mul_right p K)).1 h)

lemma dvd_sub_self_iff {c : ℕ} (hpc : p ≤ c) : p ∣ c - p ↔ p ∣ c := by
  constructor
  · intro h; have := dvd_add h (dvd_refl p); rwa [Nat.sub_add_cancel hpc] at this
  · intro h; exact Nat.dvd_sub h (dvd_refl p)

/-- `B(t) - B(t - p) = [t = 0]` for `t < q`. -/
lemma diffB_small (hp : p.Prime) {t : ℕ} (ht : t < q) :
    Bv p q t - (if p ≤ t then Bv p q (t - p) else 0) = if t = 0 then 1 else 0 := by
  by_cases ht0 : t = 0
  · subst ht0
    rw [if_neg (show ¬ p ≤ 0 by have := hp.pos; omega), if_pos rfl,
      Bv_one (j := 0) hp.pos (by simp) (by simp)]
    ring
  rw [B_lt_q hp ht, if_neg ht0]
  by_cases hpt : p ≤ t
  · rw [if_pos hpt, B_lt_q hp (by omega)]
    simp only [dvd_sub_self_iff hpt]
    split_ifs <;> ring
  · rw [if_neg hpt, if_neg (fun h => hpt (Nat.le_of_dvd (by omega) h))]; ring

/-- `B(c) - B(c - p) = [c = q]` for `q ≤ c < 2q`. -/
lemma diffB_mid (hp : p.Prime) (hq : q.Prime) (hpq : p < q) {c : ℕ} (hc1 : q ≤ c)
    (hc2 : c < 2 * q) : Bv p q c - Bv p q (c - p) = if c = q then 1 else 0 := by
  have hne : p ≠ q := by omega
  have hpq' : ¬ p ∣ q := fun h => hne ((Nat.prime_dvd_prime_iff_eq hp hq).1 h)
  have hp0 := hp.pos
  rw [B_lt_two_q hp hpq hc1 hc2]
  rcases Nat.lt_or_ge (c - p) q with hlt | hge
  · rw [B_lt_q hp hlt]
    simp only [dvd_sub_self_iff (show p ≤ c by omega)]
    by_cases hcq : c = q
    · subst hcq; simp [hpq']
    · rw [if_neg hcq]
      have : ¬ p ∣ c - q := fun h => hcq (by
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero (by omega)) h |> fun h' => h'
        omega)
      by_cases h1 : p ∣ c <;> simp [h1, this]
  · rw [B_lt_two_q hp hpq hge (by omega), show c - p - q = c - q - p by omega, if_neg (show ¬ c = q by omega)]
    simp only [dvd_sub_self_iff (show p ≤ c by omega), dvd_sub_self_iff (show p ≤ c - q by omega)]
    ring

variable {r s w : ℕ}

/-- **Theorem 4A.4g, `s w ≡ 1`.** In the setting of §4A.4, if `r ≡ 1 (mod pq)` and
`q ≢ ±1 (mod p)`, then with `τ = q mod p` the coefficient of `Φ_pqrs` at `s k + y`,
`k = q r + (q - p + 1) w + p - 1`, `y = (q + p - 1) r + q + p - τ`, is `3`. -/
theorem Base.coeff_r_one (H : Base p q r s w) (hr1 : r % (p * q) = 1) (hq1 : q % p ≠ 1)
    (hqm : q % p ≠ p - 1) :
    (cyclotomic (p * q * r * s) ℤ).coeff
      (s * (q * r + (q - p + 1) * w + (p - 1)) + ((q + p - 1) * r + (q + p - q % p))) = 3 := by
  have hp := H.hp; have hq := H.hq; have hpq := H.hpq; have hp3 := H.hp3
  have hnw := H.n_lt_w
  have htot := H.totient_eq
  have hne : p ≠ q := by omega
  have hp2 := hp.two_le
  haveI : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
  set τ := q % p with hτ
  set a := q / p with ha
  have hqd : p * a + τ = q := Nat.div_add_mod q p
  have hτp : τ < p := Nat.mod_lt q hp.pos
  have hτ0 : τ ≠ 0 := fun h =>
    hne ((Nat.prime_dvd_prime_iff_eq hp hq).1 (Nat.dvd_of_mod_eq_zero h))
  have hτ2 : 2 ≤ τ := by omega
  have hτ3 : τ + 2 ≤ p := by omega
  have hp5 : 5 ≤ p := by
    rcases Nat.lt_or_ge p 5 with h | h
    · exfalso
      have : p = 4 ∨ p = 3 := by omega
      rcases this with h4 | h3
      · exact absurd (h4 ▸ hp) (by decide)
      · omega
    · exact h
  have ha1 : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · rw [h] at hqd; omega
    · exact h
  set E := q + p - τ with hE
  have hEpa : E = p * a + p := by omega
  have hq5 : 5 * q ≤ p * q := Nat.mul_le_mul_right q hp5
  have hgq : 4 * q ≤ (p * q).totient + 4 := by
    rw [htot]
    have : 4 * (q - 1) ≤ (p - 1) * (q - 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hgen := H.coeff_general_e (K := q) (D := q - p + 1) (c0 := p - 1) (e0 := E)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [show q - p + 1 + E = 2 * q - τ + 1 by omega] at hgen
  refine hgen.trans ?_
  -- `r ≡ 1`
  have hr1' : (r : ZMod (p * q)) = 1 := by
    rw [← ZMod.natCast_mod, hr1, Nat.cast_one]
  have hγ : ∀ j, j ≤ q → ((r * (q - j) + (q - p + 1) + (p - 1) + E : ℕ) : ZMod (p * q))
      = ((2 * q + E - j : ℕ) : ZMod (p * q)) := by
    intro j hj
    rw [show 2 * q + E - j = (q - j) + (q - p + 1) + (p - 1) + E by omega]
    push_cast
    rw [hr1', one_mul]
  have hγK : ((q - p + 1 + (p - 1) + E : ℕ) : ZMod (p * q)) = ((q + E : ℕ) : ZMod (p * q)) := by
    rw [show q - p + 1 + (p - 1) + E = q + E by omega]
  -- values of `B`
  have hBE1 : Bv p q (E - 1) = 0 := by
    apply Bv_zero_of hp hpq (by omega) (by omega)
    · rw [show E - 1 = p * a + (p - 1) by omega]; exact ndvd_mul_add (by omega) (by omega)
    · rw [show E - 1 - q = p * 0 + (p - τ - 1) by omega]; exact ndvd_mul_add (by omega) (by omega)
  have hBq1 : Bv p q (q - 1) = 0 := by
    rw [B_lt_q hp (by omega : q - 1 < q), if_neg]
    rw [show q - 1 = p * a + (τ - 1) by omega]; exact ndvd_mul_add (by omega) (by omega)
  have hBq : Bv p q q = 1 := Bv_one (j := 1) hp.one_lt (by omega) (by simp)
  have hBpa : ∀ k, Bv p q (p * k) = 1 := fun k =>
    Bv_one (j := 0) hp.pos (by omega) (by simp)
  have hbq := coeff_q hp hq hpq hq1
  -- the double sum
  have hP1 : ∀ j ∈ range (q + 1), (cyclotomic (p * q) ℤ).coeff j * ∑ e ∈ range E,
      (cyclotomic (p * q) ℤ).coeff e * Ψ (p * q)
        (((r * (q - j) + (q - p + 1) + (p - 1) + E : ℕ) : ZMod (p * q)) - (e : ZMod (p * q)))
      = - ((cyclotomic (p * q) ℤ).coeff j * Bv p q (min (2 * q - τ - j) (E - 1))) := by
    intro j hj
    have hj' := Nat.lt_succ_iff.1 (mem_range.1 hj)
    rw [hγ j hj', show E = E - 1 + 1 by omega, prefix_P hp hq hpq (by omega) (by omega),
      if_pos (by omega), Sv, Sv, ← show E = E - 1 + 1 by omega,
      min_eq_right (by omega : E - 1 ≤ 2 * q + E - j - q), if_pos (by omega),
      min_eq_right (by omega : E - 1 ≤ 2 * q + E - j), if_pos (by omega),
      min_eq_right (by omega : E - 1 ≤ 2 * q + E - j - p), hBE1,
      show 2 * q + E - j - q - p = 2 * q - τ - j by omega]
    ring
  have hf : ∀ j ∈ range (q + 1),
      (cyclotomic (p * q) ℤ).coeff j * Bv p q (min (2 * q - τ - j) (E - 1))
      = (if j = p * a then 1 else 0) + (if j = q then 1 else 0) := by
    intro j hj
    have hj' := Nat.lt_succ_iff.1 (mem_range.1 hj)
    rcases Nat.lt_or_ge j q with hjq | hjq
    · have hjd := Nat.div_add_mod j p
      have hjp := Nat.mod_lt j hp.pos
      set k := j / p
      have hka : k ≤ a := by
        by_contra hk
        have : p * (a + 1) ≤ p * k := Nat.mul_le_mul_left p (by omega)
        rw [Nat.mul_succ] at this
        omega
      rw [apq_lt_q hp hq hne hjq, e, if_neg (by omega : j ≠ q), add_zero]
      by_cases h0 : j % p = 0
      · rw [if_pos h0, if_neg (by omega)]
        rcases Nat.lt_or_ge k a with hk | hk
        · have : p * (k + 1) ≤ p * a := Nat.mul_le_mul_left p (by omega)
          rw [Nat.mul_succ] at this
          rw [min_eq_right (by omega), hBE1, if_neg (by omega)]
          ring
        · have hka' : k = a := by omega
          rw [hka'] at hjd
          rw [if_pos (by omega), min_eq_left (by omega), show 2 * q - τ - j = q by omega, hBq]
          ring
      · rw [if_neg h0, if_neg (show ¬ (j = p * a) from by
          intro h; apply h0; rw [h, Nat.mul_mod_right])]
        by_cases h1 : j % p = 1
        · rw [if_pos h1]
          rcases Nat.lt_or_ge k a with hk | hk
          · have : p * (k + 1) ≤ p * a := Nat.mul_le_mul_left p (by omega)
            rw [Nat.mul_succ] at this
            rw [min_eq_right (by omega), hBE1]
            ring
          · have hka' : k = a := by omega
            rw [hka'] at hjd
            rw [min_eq_left (by omega), show 2 * q - τ - j = q - 1 by omega, hBq1]
            ring
        · rw [if_neg h1]; ring
    · have hjq' : j = q := by omega
      rw [hjq', hbq, if_neg (by omega), if_pos rfl, min_eq_left (by omega),
        show 2 * q - τ - q = p * a by omega, hBpa a]
      ring
  have hsum2 : ∑ j ∈ range (q + 1),
      (cyclotomic (p * q) ℤ).coeff j * Bv p q (min (2 * q - τ - j) (E - 1)) = 2 := by
    rw [sum_congr rfl hf, sum_add_distrib, sum_ite_eq', sum_ite_eq',
      if_pos (mem_range.2 (by omega)), if_pos (mem_range.2 (by omega))]
    norm_num
  rw [sum_congr rfl hP1, sum_neg_distrib, neg_neg, hsum2]
  -- the last term
  rw [hγK, prefix_P hp hq hpq (by omega) (by omega), if_pos (by omega), Sv, Sv,
    show q + E - q = E by omega, min_eq_left (by omega : E ≤ 2 * q - τ + 1), if_pos (by omega),
    min_eq_left (by omega : E - p ≤ 2 * q - τ + 1), if_pos (by omega),
    min_eq_right (by omega : 2 * q - τ + 1 ≤ q + E),
    min_eq_left (by omega : q + E - p ≤ 2 * q - τ + 1), hbq,
    show E - p = p * a by omega, hBpa a,
    Bv_one (t := E) (j := 0) hp.pos (by omega)
      (by rw [Nat.zero_mul, Nat.sub_zero, hEpa]; exact ⟨a + 1, by ring⟩),
    show q + E - p = q + p * a by omega,
    Bv_one (t := q + p * a) (j := 1) hp.one_lt (by omega) (by simp),
    Bv_zero_of hp hpq (by omega) (by omega)
      (by rw [show 2 * q - τ + 1 = p * (2 * a) + (τ + 1) by rw [show p * (2 * a) = p * a + p * a by ring]; omega]
          exact ndvd_mul_add (by omega) (by omega))
      (by rw [show 2 * q - τ + 1 - q = p * a + 1 by omega]
          exact ndvd_mul_add (by omega) (by omega))]
  norm_num

/-- **Theorem 4A.4h, `s w ≡ 1`.** In the setting of §4A.4, if `r ≡ -1 (mod pq)` and
`τ = q mod p` has `2 ≤ τ`, `2 τ < p`, then the coefficient of `Φ_pqrs` at `s k + y`,
`k = q r + (q - 1) w + 2 τ - 1`, `y = (q + p - 1) r + g - q`, `g = φ(pq)`, is `3`. -/
theorem Base.coeff_r_neg_one (H : Base p q r s w) (hr1 : r % (p * q) = p * q - 1)
    (hτ2 : 2 ≤ q % p) (hτp : 2 * (q % p) < p) :
    (cyclotomic (p * q * r * s) ℤ).coeff
      (s * (q * r + (q - 1) * w + (2 * (q % p) - 1))
        + ((q + p - 1) * r + ((p * q).totient - q))) = 3 := by
  have hp := H.hp; have hq := H.hq; have hpq := H.hpq; have hp3 := H.hp3
  have hnw := H.n_lt_w
  have htot := H.totient_eq
  have hne : p ≠ q := by omega
  have hp2 := hp.two_le
  haveI : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have hg := totient_pq hp hq hne
  set g := (p * q).totient with hgdef
  set τ := q % p with hτ
  set a := q / p with ha
  have hqd : p * a + τ = q := Nat.div_add_mod q p
  have hp5 : 5 ≤ p := by omega
  have ha1 : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · rw [h] at hqd; omega
    · exact h
  have hpa : p ≤ p * a := Nat.le_mul_of_pos_right p ha1
  set h := p + 1 - 2 * τ with hh
  set cs := 2 * q + h with hcs
  have hq5 : 5 * q ≤ p * q := Nat.mul_le_mul_right q hp5
  have hgq : 4 * q ≤ g + 4 := by
    rw [htot]
    have : 4 * (q - 1) ≤ (p - 1) * (q - 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hgen := H.coeff_general_e (K := q) (D := q - 1) (c0 := 2 * τ - 1) (e0 := g - q)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [show q - 1 + (g - q) + 1 = g - 1 + 1 by omega] at hgen
  refine hgen.trans ?_
  -- `r ≡ -1`
  have hr' : (r : ZMod (p * q)) = -1 := by
    rw [← ZMod.natCast_mod, hr1, Nat.cast_sub (by omega), ZMod.natCast_self]
    ring
  have h1 : ((g + p + q : ℕ) : ZMod (p * q)) = ((p * q + 1 : ℕ) : ZMod (p * q)) := by rw [hg]
  have hn0 : ((p * q : ℕ) : ZMod (p * q)) = 0 := ZMod.natCast_self _
  push_cast at h1 hn0
  have hneg : ∀ j, j ≤ q →
      -((r * (q - j) + (q - 1) + (2 * τ - 1) + (g - q) : ℕ) : ZMod (p * q))
        = ((cs - j : ℕ) : ZMod (p * q)) := by
    intro j hj
    rw [hcs, hh]
    push_cast [Nat.cast_sub (by omega : j ≤ 2 * q + (p + 1 - 2 * τ)),
      Nat.cast_sub (by omega : 2 * τ ≤ p + 1), Nat.cast_sub hj, Nat.cast_sub (by omega : 1 ≤ q),
      Nat.cast_sub (by omega : 1 ≤ 2 * τ), Nat.cast_sub (by omega : q ≤ g)]
    rw [hr']
    linear_combination (-1 : ZMod (p * q)) * h1 - hn0
  have hnegK : -((q - 1 + (2 * τ - 1) + (g - q) : ℕ) : ZMod (p * q))
      = ((q + h : ℕ) : ZMod (p * q)) := by
    have := hneg q le_rfl
    rw [Nat.sub_self, mul_zero, zero_add, show cs - q = q + h by omega] at this
    exact this
  -- values of `B`
  have hBq : Bv p q q = 1 := Bv_one (j := 1) hp.one_lt (by omega) (by simp)
  have hBpa : ∀ k, Bv p q (p * k) = 1 := fun k => Bv_one (j := 0) hp.pos (by omega) (by simp)
  have hbq := coeff_q hp hq hpq (by omega)
  have hBh : Bv p q (q + h - p) = 0 :=
    Bv_small (K := 1) (M := a) (d := p + 1 - τ) hp (by omega) (by omega) (by omega) (by omega)
  -- the prefix sums `P_q(c* - i)`
  have hP : ∀ i, i ≤ q → ∑ e ∈ range (g - q), (cyclotomic (p * q) ℤ).coeff e * Ψ (p * q)
        (((r * (q - i) + (q - 1) + (2 * τ - 1) + (g - q) : ℕ) : ZMod (p * q)) - (e : ZMod (p * q)))
      = Bv p q (min (q + h - i) q) - (if p ≤ q + h - i then Bv p q (q + h - i - p) else 0)
        - 1 + Bv p q (min (cs - i - p) q) := by
    intro i hi
    rw [show range (g - q) = range (g - q - 1 + 1) by congr 1; omega,
      prefix_symm hp hq hpq (by omega),
      show g - (g - q - 1) = q + 1 by omega, hneg i hi,
      prefix_P hp hq hpq (by omega) (by omega), if_pos (by omega), Sv, Sv,
      show cs - i - q = q + h - i by omega, min_eq_right (by omega : q ≤ cs - i), hBq,
      if_pos (by omega : p ≤ cs - i)]
    by_cases hpi : p ≤ q + h - i
    · rw [if_pos hpi, if_pos hpi, min_eq_left (by omega : q + h - i - p ≤ q)]; ring
    · rw [if_neg hpi, if_neg hpi]; ring
  have hf : ∀ i ∈ range (q + 1), (cyclotomic (p * q) ℤ).coeff i
      * (Bv p q (min (q + h - i) q) - (if p ≤ q + h - i then Bv p q (q + h - i - p) else 0)
        - 1 + Bv p q (min (cs - i - p) q))
      = (if i = 0 then 1 else 0) - (if i = 1 then 1 else 0) - (if i = p * a then 1 else 0)
        - (if i = q then 1 else 0) := by
    intro i hi
    have hi' := Nat.lt_succ_iff.1 (mem_range.1 hi)
    rcases Nat.lt_or_ge i q with hiq | hiq
    · have hid := Nat.div_add_mod i p
      have hip := Nat.mod_lt i hp.pos
      set k := i / p
      have hka : k ≤ a := by
        by_contra hk
        have : p * (a + 1) ≤ p * k := Nat.mul_le_mul_left p (by omega)
        rw [Nat.mul_succ] at this
        omega
      rw [apq_lt_q hp hq hne hiq, e, if_neg (by omega : i ≠ q)]
      by_cases h0 : i % p = 0
      · rw [if_pos h0, if_neg (by omega : ¬ i % p = 1)]
        rcases Nat.eq_zero_or_pos k with hk0 | hk0
        · -- `i = 0`
          rw [hk0, h0] at hid
          simp only [mul_zero, add_zero] at hid
          rw [← hid, if_pos (show (0 : ℕ) = 0 from rfl), if_neg (show (0 : ℕ) ≠ 1 by omega),
            if_neg (show (0 : ℕ) ≠ p * a by omega),
            min_eq_right (by omega : q ≤ q + h - 0), hBq, if_pos (by omega),
            show q + h - 0 - p = q + h - p by omega, hBh,
            min_eq_right (by omega : q ≤ cs - 0 - p), hBq]
          ring
        rcases Nat.lt_or_ge k a with hk | hk
        · -- `i = p k`, `1 ≤ k < a`
          have hk1 : p * (k + 1) ≤ p * a := Nat.mul_le_mul_left p (by omega)
          have hpk : p ≤ p * k := Nat.le_mul_of_pos_right p hk0
          rw [Nat.mul_succ] at hk1
          rw [if_neg (show i ≠ 0 by omega), if_neg (show i ≠ 1 by omega),
            if_neg (show i ≠ p * a by omega),
            min_eq_left (by omega : q + h - i ≤ q),
            Bv_small (K := k) (M := a) (d := p + 1 - τ) hp (by omega) (by omega) (by omega)
              (by omega),
            if_pos (by omega : p ≤ q + h - i),
            Bv_small (K := k + 1) (M := a) (d := p + 1 - τ) hp (by omega)
              (by rw [Nat.mul_succ]; omega) (by omega) (by omega),
            min_eq_right (by omega : q ≤ cs - i - p), hBq]
          ring
        · -- `i = p a`
          have hka' : k = a := by omega
          rw [hka', h0] at hid
          rw [if_neg (show i ≠ 0 by omega), if_neg (show i ≠ 1 by omega),
            if_pos (show i = p * a by omega),
            min_eq_left (by omega : q + h - i ≤ q),
            Bv_small (K := 0) (M := 0) (d := p + 1 - τ) hp (by omega) (by omega) (by omega)
              (by omega),
            if_neg (by omega : ¬ p ≤ q + h - i),
            min_eq_left (by omega : cs - i - p ≤ q),
            Bv_small (K := 0) (M := a) (d := 1) hp (by omega) (by omega) (by omega) (by omega)]
          ring
      · rw [if_neg h0, if_neg (show ¬ (i = p * a) from by
          intro h'; apply h0; rw [h', Nat.mul_mod_right])]
        by_cases h1' : i % p = 1
        · rw [if_pos h1', if_neg (by omega : i ≠ 0)]
          rcases Nat.eq_zero_or_pos k with hk0 | hk0
          · -- `i = 1`
            rw [hk0, h1'] at hid
            simp only [mul_zero, zero_add] at hid
            rw [← hid, if_pos (show (1 : ℕ) = 1 from rfl), min_eq_right (by omega : q ≤ q + h - 1), hBq,
              if_pos (by omega : p ≤ q + h - 1),
              Bv_small (K := 1) (M := a) (d := p - τ) hp (by omega) (by omega) (by omega)
                (by omega),
              min_eq_right (by omega : q ≤ cs - 1 - p), hBq]
            ring
          rcases Nat.lt_or_ge k a with hk | hk
          · -- `i = p k + 1`, `1 ≤ k < a`
            have hk1 : p * (k + 1) ≤ p * a := Nat.mul_le_mul_left p (by omega)
            have hpk : p ≤ p * k := Nat.le_mul_of_pos_right p hk0
            rw [Nat.mul_succ] at hk1
            rw [if_neg (show i ≠ 1 by omega), min_eq_left (by omega : q + h - i ≤ q),
              Bv_small (K := k) (M := a) (d := p - τ) hp (by omega) (by omega) (by omega)
                (by omega),
              if_pos (by omega : p ≤ q + h - i),
              Bv_small (K := k + 1) (M := a) (d := p - τ) hp (by omega)
                (by rw [Nat.mul_succ]; omega) (by omega) (by omega),
              min_eq_right (by omega : q ≤ cs - i - p), hBq]
            ring
          · -- `i = p a + 1`
            have hka' : k = a := by omega
            rw [hka', h1'] at hid
            rw [if_neg (show i ≠ 1 by omega), min_eq_left (by omega : q + h - i ≤ q),
              Bv_small (K := 0) (M := 0) (d := p - τ) hp (by omega) (by omega) (by omega)
                (by omega),
              if_neg (by omega : ¬ p ≤ q + h - i),
              min_eq_left (by omega : cs - i - p ≤ q), show cs - i - p = p * a by omega, hBpa]
            ring
        · rw [if_neg h1', if_neg (by omega : i ≠ 0), if_neg (by omega : i ≠ 1)]
          ring
    · have hiq' : i = q := by omega
      rw [hiq', hbq, if_neg (show q ≠ 0 by omega), if_neg (show q ≠ 1 by omega),
        if_neg (show q ≠ p * a by omega), if_pos (show q = q from rfl),
        min_eq_left (by omega : q + h - q ≤ q), show q + h - q = h by omega,
        Bv_small (K := 0) (M := 0) (d := h) hp (by omega) (by omega) (by omega) (by omega),
        if_neg (by omega : ¬ p ≤ h), min_eq_left (by omega : cs - q - p ≤ q),
        show cs - q - p = q + h - p by omega, hBh]
      ring
  have hsum : ∑ i ∈ range (q + 1), (cyclotomic (p * q) ℤ).coeff i
      * (Bv p q (min (q + h - i) q) - (if p ≤ q + h - i then Bv p q (q + h - i - p) else 0)
        - 1 + Bv p q (min (cs - i - p) q)) = -2 := by
    rw [sum_congr rfl hf, sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, sum_ite_eq',
      sum_ite_eq', sum_ite_eq', sum_ite_eq', if_pos (mem_range.2 (by omega)),
      if_pos (mem_range.2 (by omega)), if_pos (mem_range.2 (by omega)),
      if_pos (mem_range.2 (by omega))]
    norm_num
  have hP' : ∀ i ∈ range (q + 1), (cyclotomic (p * q) ℤ).coeff i
      * ∑ e ∈ range (g - q), (cyclotomic (p * q) ℤ).coeff e * Ψ (p * q)
        (((r * (q - i) + (q - 1) + (2 * τ - 1) + (g - q) : ℕ) : ZMod (p * q)) - (e : ZMod (p * q)))
      = (cyclotomic (p * q) ℤ).coeff i
      * (Bv p q (min (q + h - i) q) - (if p ≤ q + h - i then Bv p q (q + h - i - p) else 0)
        - 1 + Bv p q (min (cs - i - p) q)) := fun i hi => by
    rw [hP i (Nat.lt_succ_iff.1 (mem_range.1 hi))]
  rw [sum_congr rfl hP', hsum]
  -- the last term
  rw [prefix_symm hp hq hpq (by omega), show g - (g - 1) = 0 + 1 by omega, sum_range_one,
    hnegK, hbq, Nat.cast_zero, sub_zero, Ψ, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
    psi_pq_coeff hp hq hne, if_pos (by omega), if_neg (by omega),
    cyclotomic_coeff_zero ℤ (by omega : 2 ≤ p * q)]
  norm_num

/-- **Theorem 4A.4i, `s w ≡ 1`.** In the setting of §4A.4, if `r ≡ -1 (mod pq)` and
`j q ≡ 1 (mod p)` with `2 ≤ j`, `2 j < p`, then the coefficient of `Φ_pqrs` at `s k + y`,
`k = q r + (q - 1) w + 1`, `y = (q + p - 1) r + g - 1 - j q`, `g = φ(pq)`, is `-3`. -/
theorem Base.coeff_r_neg_one' (H : Base p q r s w) (hr1 : r % (p * q) = p * q - 1) {j : ℕ}
    (hj : (j * q) % p = 1) (hj2 : 2 ≤ j) (hjp : 2 * j < p) :
    (cyclotomic (p * q * r * s) ℤ).coeff
      (s * (q * r + (q - 1) * w + 1) + ((q + p - 1) * r + ((p * q).totient - 1 - j * q))) = -3 := by
  have hp := H.hp; have hq := H.hq; have hpq := H.hpq; have hp3 := H.hp3
  have hnw := H.n_lt_w
  have hne : p ≠ q := by omega
  have hp2 := hp.two_le
  haveI : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have hg := totient_pq hp hq hne
  set g := (p * q).totient with hgdef
  have hp5 : 5 ≤ p := by omega
  have hq5 : 5 * q ≤ p * q := Nat.mul_le_mul_right q hp5
  have hjq2 : 2 * (j * q) + q ≤ p * q := by
    have := Nat.mul_le_mul_right q (show 2 * j + 1 ≤ p by omega)
    rw [add_mul, mul_assoc, one_mul] at this; exact this
  have hqjq : 2 * q ≤ j * q := Nat.mul_le_mul_right q hj2
  set m := j * q / p with hmdef
  have hm : p * m + 1 = j * q := by
    have := Nat.div_add_mod (j * q) p; rw [hj] at this; exact this
  set cs := j * q + q + p with hcs
  have hgen := H.coeff_general_e (K := q) (D := q - 1) (c0 := 1) (e0 := g - 1 - j * q)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  refine hgen.trans ?_
  -- `r ≡ -1`
  have hr' : (r : ZMod (p * q)) = -1 := by
    rw [← ZMod.natCast_mod, hr1, Nat.cast_sub (by omega), ZMod.natCast_self]
    ring
  have h1 : ((g + p + q : ℕ) : ZMod (p * q)) = ((p * q + 1 : ℕ) : ZMod (p * q)) := by rw [hg]
  have hn0 : ((p * q : ℕ) : ZMod (p * q)) = 0 := ZMod.natCast_self _
  push_cast at h1 hn0
  have hneg : ∀ i, i ≤ q →
      -((r * (q - i) + (q - 1) + 1 + (g - 1 - j * q) : ℕ) : ZMod (p * q))
        = ((cs - i : ℕ) : ZMod (p * q)) := by
    intro i hi
    rw [hcs]
    push_cast [Nat.cast_sub (by omega : i ≤ j * q + q + p), Nat.cast_sub hi,
      Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_sub (by omega : 1 + j * q ≤ g),
      Nat.sub_sub]
    rw [hr']
    linear_combination (-1 : ZMod (p * q)) * h1 - hn0
  have hnegK : -((q - 1 + 1 + (g - 1 - j * q) : ℕ) : ZMod (p * q))
      = ((j * q + p : ℕ) : ZMod (p * q)) := by
    have := hneg q le_rfl
    rw [Nat.sub_self, mul_zero, zero_add, show cs - q = j * q + p by omega] at this
    exact this
  -- values of `B`
  have hBjq : Bv p q (j * q) = 1 := Bv_one (j := j) (by omega) le_rfl (by simp)
  have hBI : Bv p q (j * q + 1) = 0 :=
    Bv_zero_of_eq hp hq hne (k0 := 2 * j) (K := m) (M := 0) (by omega)
      (by rw [mul_assoc]; omega) (by rw [mul_assoc]; omega)
  have hsubm : (j - 1) * q = j * q - q := by rw [Nat.sub_mul, one_mul]
  have hBI' : Bv p q (j * q - q + 1) = 0 :=
    Bv_zero_of_eq hp hq hne (k0 := 2 * j - 1) (K := m) (M := 0) (by omega)
      (by rw [Nat.sub_mul, one_mul, mul_assoc]; omega)
      (by rw [Nat.sub_mul, one_mul, mul_assoc]; omega)
  have hBjq1 : Bv p q (j * q - q) = 1 :=
    Bv_one (j := j - 1) (by omega) (by rw [hsubm]) (by rw [hsubm]; simp)
  have hbq := coeff_q hp hq hpq (by
    intro h
    have : (j * q) % p = j % p := by rw [Nat.mul_mod, h, mul_one, Nat.mod_mod]
    rw [hj, Nat.mod_eq_of_lt (by omega)] at this
    omega)
  -- the prefix sums `P_{jq+1}(c* - i)`
  have hP : ∀ i, i ≤ q → ∑ e ∈ range (g - 1 - j * q), (cyclotomic (p * q) ℤ).coeff e
        * Ψ (p * q) (((r * (q - i) + (q - 1) + 1 + (g - 1 - j * q) : ℕ) : ZMod (p * q))
          - (e : ZMod (p * q)))
      = Bv p q (min (j * q + p - i) (j * q + 1)) - Bv p q (j * q - i)
        + Bv p q (min (j * q + q - i) (j * q + 1)) := by
    intro i hi
    rw [show range (g - 1 - j * q) = range (g - 2 - j * q + 1) by congr 1; omega,
      prefix_symm hp hq hpq (by omega),
      show g - (g - 2 - j * q) = j * q + 1 + 1 by omega, hneg i hi,
      prefix_P hp hq hpq (by omega) (by omega), if_pos (by omega), Sv, Sv,
      show cs - i - q = j * q + p - i by omega, if_pos (by omega : p ≤ j * q + p - i),
      min_eq_left (by omega : j * q + p - i - p ≤ j * q + 1),
      show j * q + p - i - p = j * q - i by omega,
      min_eq_right (by omega : j * q + 1 ≤ cs - i), hBI, if_pos (by omega : p ≤ cs - i),
      show cs - i - p = j * q + q - i by omega]
    ring
  have hf : ∀ i ∈ range (q + 1), (cyclotomic (p * q) ℤ).coeff i
      * (Bv p q (min (j * q + p - i) (j * q + 1)) - Bv p q (j * q - i)
        + Bv p q (min (j * q + q - i) (j * q + 1)))
      = - (if i = 0 then 1 else 0) + (if i = 1 then 1 else 0) + (if i = p then 1 else 0)
        + (if i = q then 1 else 0) := by
    intro i hi
    have hi' := Nat.lt_succ_iff.1 (mem_range.1 hi)
    rcases Nat.lt_or_ge i q with hiq | hiq
    · have hid := Nat.div_add_mod i p
      have hip := Nat.mod_lt i hp.pos
      set k := i / p
      have hkq : p * k ≤ i := by omega
      rw [apq_lt_q hp hq hne hiq, e, if_neg (show i ≠ q by omega),
        min_eq_right (by omega : j * q + 1 ≤ j * q + q - i), hBI]
      by_cases h0 : i % p = 0
      · rw [if_pos h0, if_neg (by omega : ¬ i % p = 1), if_neg (show i ≠ 1 from fun h => by
          rw [h, Nat.mod_eq_of_lt hp.one_lt] at h0; exact one_ne_zero h0)]
        rcases Nat.eq_zero_or_pos k with hk0 | hk0
        · -- `i = 0`
          rw [hk0, h0] at hid
          simp only [mul_zero, add_zero] at hid
          rw [← hid, if_pos (show (0 : ℕ) = 0 from rfl), if_neg (show (0 : ℕ) ≠ p by omega),
            min_eq_right (by omega : j * q + 1 ≤ j * q + p - 0), hBI, Nat.sub_zero, hBjq]
          ring
        have hpk : p ≤ p * k := Nat.le_mul_of_pos_right p hk0
        rw [if_neg (show i ≠ 0 by omega), min_eq_left (by omega : j * q + p - i ≤ j * q + 1),
          Bv_zero_of_eq hp hq hne (t := j * q - i) (k0 := j) (K := k) (M := 0) (by omega)
            (by omega) (by omega)]
        rcases Nat.lt_or_ge k 2 with hk | hk
        · -- `i = p`
          have hk1 : k = 1 := by omega
          rw [hk1, h0, mul_one, add_zero] at hid
          rw [if_pos (show i = p by omega), show j * q + p - i = j * q by omega, hBjq]
          ring
        · -- `i = p k`, `2 ≤ k`
          have hpk2 : 2 * p ≤ p * k := by have := Nat.mul_le_mul_left p hk; linarith
          rw [if_neg (show i ≠ p by omega),
            Bv_zero_of_eq hp hq hne (t := j * q + p - i) (k0 := j) (K := k) (M := 1) (by omega)
              (by omega) (by omega)]
          ring
      · rw [if_neg h0, if_neg (show i ≠ 0 by omega), if_neg (show i ≠ p by
          intro h'; apply h0; rw [h', Nat.mod_self])]
        by_cases h1' : i % p = 1
        · rw [if_pos h1']
          rcases Nat.eq_zero_or_pos k with hk0 | hk0
          · -- `i = 1`
            rw [hk0, h1'] at hid
            simp only [mul_zero, zero_add] at hid
            rw [← hid, if_pos (show (1 : ℕ) = 1 from rfl),
              min_eq_right (by omega : j * q + 1 ≤ j * q + p - 1), hBI,
              Bv_one_of_eq hp (t := j * q - 1) (K := 0) (M := m) (by omega)]
            ring
          · -- `i = p k + 1`, `1 ≤ k`
            have hpk : p ≤ p * k := Nat.le_mul_of_pos_right p hk0
            rw [if_neg (show i ≠ 1 by omega), min_eq_left (by omega : j * q + p - i ≤ j * q + 1),
              Bv_one_of_eq hp (t := j * q + p - i) (K := k) (M := m + 1)
                (by rw [Nat.mul_succ]; omega),
              Bv_one_of_eq hp (t := j * q - i) (K := k) (M := m) (by omega)]
            ring
        · rw [if_neg h1', if_neg (show i ≠ 1 by omega)]
          ring
    · have hiq' : i = q := by omega
      rw [hiq', hbq, if_neg (show q ≠ 0 by omega), if_neg (show q ≠ 1 by omega),
        if_neg (show q ≠ p by omega), if_pos (show q = q from rfl),
        min_eq_left (by omega : j * q + p - q ≤ j * q + 1),
        Bv_one (t := j * q + p - q) (j := j - 1) (by omega) (by rw [hsubm]; omega)
          (by rw [hsubm, show j * q + p - q - (j * q - q) = p by omega]),
        hBjq1, show j * q + q - q = j * q by omega, min_eq_left (by omega : j * q ≤ j * q + 1),
        hBjq]
      ring
  have hsum : ∑ i ∈ range (q + 1), (cyclotomic (p * q) ℤ).coeff i
      * (Bv p q (min (j * q + p - i) (j * q + 1)) - Bv p q (j * q - i)
        + Bv p q (min (j * q + q - i) (j * q + 1))) = 2 := by
    rw [sum_congr rfl hf, sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_neg_distrib,
      sum_ite_eq', sum_ite_eq', sum_ite_eq', sum_ite_eq', if_pos (mem_range.2 (by omega)),
      if_pos (mem_range.2 (by omega)), if_pos (mem_range.2 (by omega)),
      if_pos (mem_range.2 (by omega))]
    norm_num
  have hP' : ∀ i ∈ range (q + 1), (cyclotomic (p * q) ℤ).coeff i
      * ∑ e ∈ range (g - 1 - j * q), (cyclotomic (p * q) ℤ).coeff e
        * Ψ (p * q) (((r * (q - i) + (q - 1) + 1 + (g - 1 - j * q) : ℕ) : ZMod (p * q))
          - (e : ZMod (p * q)))
      = (cyclotomic (p * q) ℤ).coeff i
      * (Bv p q (min (j * q + p - i) (j * q + 1)) - Bv p q (j * q - i)
        + Bv p q (min (j * q + q - i) (j * q + 1))) := fun i hi => by
    rw [hP i (Nat.lt_succ_iff.1 (mem_range.1 hi))]
  rw [sum_congr rfl hP', hsum]
  -- the last term
  rw [show q - 1 + (g - 1 - j * q) + 1 = g - (j * q - q + 2) + 1 by omega,
    prefix_symm hp hq hpq (by omega), show g - (g - (j * q - q + 2)) = j * q - q + 1 + 1 by omega,
    hnegK, hbq, prefix_P hp hq hpq (by omega) (by omega), if_pos (by omega), Sv, Sv,
    min_eq_right (by omega : j * q - q + 1 ≤ j * q + p - q), if_pos (by omega),
    min_eq_left (by omega : j * q + p - q - p ≤ j * q - q + 1),
    show j * q + p - q - p = j * q - q by omega, hBI', hBjq1,
    min_eq_right (by omega : j * q - q + 1 ≤ j * q + p), if_pos (by omega),
    min_eq_right (by omega : j * q - q + 1 ≤ j * q + p - p), hBI']
  norm_num

/-- **Theorem 4A.4j, `s w ≡ 1`.** In the setting of §4A.4 with `5 ≤ p`, if `r ≡ 1 (mod pq)` and
`q ≡ 1 (mod p)`, the coefficient of `Φ_pqrs` at `s k + y`, `k = (2q + 1) r + (q - 1) w + p - 1`,
`y = (q + p - 1) r + (p - 3) q + 2`, is `-3`. -/
theorem Base.coeff_r_one_q_one (H : Base p q r s w) (hp5 : 5 ≤ p) (hr1 : r % (p * q) = 1)
    (hq1 : q % p = 1) :
    (cyclotomic (p * q * r * s) ℤ).coeff
      (s * ((2 * q + 1) * r + (q - 1) * w + (p - 1))
        + ((q + p - 1) * r + ((p - 3) * q + 2))) = -3 := by
  have hp := H.hp; have hq := H.hq; have hpq := H.hpq
  have hnw := H.n_lt_w
  have hne : p ≠ q := by omega
  have hp2 := hp.two_le
  haveI : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have hg := totient_pq hp hq hne
  set g := (p * q).totient with hgdef
  obtain ⟨a, ha⟩ : ∃ a, a = q / p := ⟨_, rfl⟩
  have hqd : p * a + 1 = q := by have := Nat.div_add_mod q p; rw [hq1, ← ha] at this; exact this
  have hpodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd' with h | h
    · omega
    · exact Nat.odd_iff.1 h
  have hqodd : q % 2 = 1 := by
    rcases hq.eq_two_or_odd' with h | h
    · omega
    · exact Nat.odd_iff.1 h
  have ha2 : 2 ≤ a := by
    rcases Nat.lt_or_ge a 2 with h | h
    · exfalso
      have : a = 0 ∨ a = 1 := by omega
      rcases this with h0 | h1
      · rw [h0] at hqd; omega
      · rw [h1] at hqd; omega
    · exact h
  have h2pa : 2 * p ≤ p * a := by have := Nat.mul_le_mul_left p ha2; linarith
  have hq5 : 5 * q ≤ p * q := Nat.mul_le_mul_right q hp5
  have hE : (p - 3) * q + 3 * q = p * q := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  set E0 := (p - 3) * q + 2 with hE0
  have hgen := H.coeff_general_e (K := 2 * q + 1) (D := q - 1) (c0 := p - 1) (e0 := E0)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  refine hgen.trans ?_
  have hr' : (r : ZMod (p * q)) = 1 := by rw [← ZMod.natCast_mod, hr1, Nat.cast_one]
  have hn0 : ((p * q : ℕ) : ZMod (p * q)) = 0 := ZMod.natCast_self _
  push_cast at hn0
  set cj : ℕ → ℕ := fun j => if p + 1 ≤ j then j - p - 1 else j + p * q - p - 1 with hcj
  have hneg : ∀ j, j ≤ 2 * q + 1 →
      -((r * (2 * q + 1 - j) + (q - 1) + (p - 1) + E0 : ℕ) : ZMod (p * q))
        = ((cj j : ℕ) : ZMod (p * q)) := by
    intro j hj
    simp only [hcj, hE0]
    split_ifs with hpj
    · push_cast [Nat.cast_sub hj, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_sub (by omega : 1 ≤ p),
        Nat.cast_sub (by omega : 3 ≤ p), Nat.cast_sub (by omega : p + 1 ≤ j), Nat.sub_sub]
      rw [hr']
      linear_combination (-1 : ZMod (p * q)) * hn0
    · push_cast [Nat.cast_sub hj, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_sub (by omega : 1 ≤ p),
        Nat.cast_sub (by omega : 3 ≤ p), Nat.cast_sub (by omega : p + 1 ≤ j + p * q), Nat.sub_sub]
      rw [hr']
      linear_combination (-2 : ZMod (p * q)) * hn0
  have hnegK : -((q - 1 + (p - 1) + E0 : ℕ) : ZMod (p * q))
      = ((2 * q - p : ℕ) : ZMod (p * q)) := by
    rw [hE0]
    push_cast [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_sub (by omega : 1 ≤ p),
      Nat.cast_sub (by omega : 3 ≤ p), Nat.cast_sub (by omega : p ≤ 2 * q)]
    linear_combination (-1 : ZMod (p * q)) * hn0
  set L := 2 * q - p - 1 with hL
  have hP : ∀ j, j ≤ 2 * q + 1 → ∑ e ∈ range E0, (cyclotomic (p * q) ℤ).coeff e * Ψ (p * q)
        (((r * (2 * q + 1 - j) + (q - 1) + (p - 1) + E0 : ℕ) : ZMod (p * q)) - (e : ZMod (p * q)))
      = -(if j = p + 1 then 1 else 0) - (if j = 2 * q + 1 then 1 else 0) := by
    intro j hj
    rw [show range E0 = range (E0 - 1 + 1) by rw [Nat.sub_add_cancel (by omega : 1 ≤ E0)],
      prefix_symm hp hq hpq (by omega), show g - (E0 - 1) = L + 1 by omega, hneg j hj,
      prefix_P hp hq hpq (by omega) (by simp only [hcj]; split_ifs <;> omega)]
    simp only [hcj]
    by_cases hpj : p + 1 ≤ j
    · rw [if_pos hpj]
      set c := j - p - 1 with hc
      rcases Nat.lt_or_ge c q with hcq | hcq
      · rw [if_neg (by omega), Sv, Sv, min_eq_right (by omega : L ≤ c + p * q - q),
          if_pos (by omega : p ≤ c + p * q - q), min_eq_right (by omega : L ≤ c + p * q - q - p),
          min_eq_left (by omega : c ≤ L), min_eq_left (by omega : c - p ≤ L),
          diffB_small hp hcq, if_neg (show j ≠ 2 * q + 1 by omega)]
        by_cases hc0 : c = 0
        · rw [if_pos hc0, if_pos (show j = p + 1 by omega)]; ring
        · rw [if_neg hc0, if_neg (show j ≠ p + 1 by omega)]; ring
      rcases Nat.lt_or_ge c (2 * q - p) with hcL | hcL
      · rw [if_pos hcq, Sv, Sv, min_eq_left (by omega : c - q ≤ L),
          min_eq_left (by omega : c - q - p ≤ L), diffB_small hp (by omega : c - q < q),
          min_eq_left (by omega : c ≤ L), if_pos (by omega : p ≤ c),
          min_eq_left (by omega : c - p ≤ L), diffB_mid hp hq hpq hcq (by omega),
          if_neg (show j ≠ p + 1 by omega), if_neg (show j ≠ 2 * q + 1 by omega)]
        by_cases hcq' : c = q
        · rw [if_pos hcq', if_pos (by omega)]; ring
        · rw [if_neg hcq', if_neg (by omega)]; ring
      · have hj' : j = 2 * q + 1 := by omega
        have hc' : c = 2 * q - p := by omega
        rw [if_pos hcq, hc', show 2 * q - p - q = q - p by omega, Sv, Sv,
          min_eq_left (by omega : q - p ≤ L), min_eq_left (by omega : q - p - p ≤ L),
          diffB_small hp (by omega : q - p < q), if_neg (by omega : ¬ q - p = 0),
          min_eq_right (by omega : L ≤ 2 * q - p), if_pos (by omega : p ≤ 2 * q - p),
          min_eq_left (by omega : 2 * q - p - p ≤ L),
          Bv_one (t := L) (j := 1) hp.one_lt (by omega)
            (Nat.dvd_of_mod_eq_zero (by
              rw [show L - 1 * q = p * (a - 1) by rw [Nat.mul_sub, mul_one]; omega,
                Nat.mul_mod_right])),
          Bv_zero_of_eq hp hq hne (t := 2 * q - p - p) (k0 := 2) (K := 2) (M := 0) (by omega)
            (by omega) (by omega),
          if_neg (show j ≠ p + 1 by omega), if_pos hj']
        ring
    · rw [if_neg hpj, if_pos (by omega), Sv, Sv,
        min_eq_right (by omega : L ≤ j + p * q - p - 1 - q),
        if_pos (by omega : p ≤ j + p * q - p - 1 - q),
        min_eq_right (by omega : L ≤ j + p * q - p - 1 - q - p),
        min_eq_right (by omega : L ≤ j + p * q - p - 1), if_pos (by omega : p ≤ j + p * q - p - 1),
        min_eq_right (by omega : L ≤ j + p * q - p - 1 - p),
        if_neg (show j ≠ p + 1 by omega), if_neg (show j ≠ 2 * q + 1 by omega)]
      ring
  -- `b_{p+1} = b_{2q+1} = -1`
  have hbp1 : (cyclotomic (p * q) ℤ).coeff (p + 1) = -1 := by
    rw [apq_lt_q hp hq hne (by omega), e,
      show (p + 1) % p = 1 by rw [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod,
        Nat.mod_eq_of_lt hp.one_lt],
      if_neg (by omega), if_pos rfl]
    ring
  have hb2q : (cyclotomic (p * q) ℤ).coeff (2 * q + 1) = -1 := by
    rw [coeff_pq_B hp hq hne (by omega), if_pos (by omega), Nat.add_sub_cancel,
      Bv_zero_of_eq hp hq hne (t := 2 * q + 1) (k0 := 3) (K := a) (M := 0) (by omega) (by omega)
        (by omega),
      Bv_one (t := 2 * q) (j := 2) (by omega) le_rfl (by simp)]
    ring
  have hsum : ∑ j ∈ range (2 * q + 1 + 1), (cyclotomic (p * q) ℤ).coeff j
      * ∑ e ∈ range E0, (cyclotomic (p * q) ℤ).coeff e * Ψ (p * q)
        (((r * (2 * q + 1 - j) + (q - 1) + (p - 1) + E0 : ℕ) : ZMod (p * q)) - (e : ZMod (p * q)))
      = 2 := by
    rw [sum_congr rfl fun j hj => by rw [hP j (Nat.lt_succ_iff.1 (mem_range.1 hj))]]
    simp only [mul_sub, mul_neg, mul_ite, mul_one, mul_zero, sum_sub_distrib, sum_neg_distrib]
    rw [sum_ite_eq', sum_ite_eq', if_pos (mem_range.2 (by omega)),
      if_pos (mem_range.2 (by omega)), hbp1, hb2q]
    norm_num
  rw [hsum]
  -- the last term
  rw [prefix_symm hp hq hpq (by omega), show g - (q - 1 + E0) = q - p - 1 + 1 by omega,
    hnegK, hb2q, prefix_P hp hq hpq (by omega) (by omega), if_pos (by omega), Sv, Sv,
    show 2 * q - p - q = q - p by omega,
    min_eq_right (by omega : q - p - 1 ≤ q - p), if_pos (by omega : p ≤ q - p),
    min_eq_left (by omega : q - p - p ≤ q - p - 1),
    Bv_one_of_eq hp (t := q - p - 1) (K := 1) (M := a) (by omega),
    Bv_small (K := 2) (M := a) (d := 1) hp (by omega) (by omega) (by omega) (by omega),
    min_eq_right (by omega : q - p - 1 ≤ 2 * q - p), if_pos (by omega : p ≤ 2 * q - p),
    min_eq_right (by omega : q - p - 1 ≤ 2 * q - p - p)]
  norm_num

/-- **Theorem 4A.4g.** Let `3 ≤ p < q < r < s` be primes, `w ≥ 2` with `w ≡ 1 (mod pq)` and
`φ(pq) w < r`, and `pqr < s` with `s w ≡ ±1 (mod pqr)`. If `r ≡ 1 (mod pq)` and
`q ≢ ±1 (mod p)`, then `Φ_pqrs` has a coefficient `±3`. -/
theorem three_le_height_r_one (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hp3 : 3 ≤ p) (hpq : p < q) (hqr : q < r) (hms : p * q * r < s) (hw : 2 ≤ w)
    (hwn : w % (p * q) = 1) (hgw : (p * q).totient * w < r)
    (hsw : (s * w) % (p * q * r) = 1 ∨ (s * w) % (p * q * r) = p * q * r - 1)
    (hr1 : r % (p * q) = 1) (hq1 : q % p ≠ 1) (hqm : q % p ≠ p - 1) :
    ∃ N, 3 ≤ |(cyclotomic (p * q * r * s) ℤ).coeff N| := by
  rcases hsw with h1 | h1
  · have B := Base.mk hp hq hr hs hp3 hpq hqr hms hw hwn hgw h1
    exact ⟨_, by rw [B.coeff_r_one hr1 hq1 hqm]; norm_num⟩
  · obtain ⟨s', B', hrefl⟩ := exists_reflect hp hq hr hs hp3 hpq hqr hms hw hwn hgw h1
    obtain ⟨N', hN'⟩ := hrefl
      (s' * (q * r + (q - p + 1) * w + (p - 1)) + ((q + p - 1) * r + (q + p - q % p)))
    exact ⟨N', by rw [hN', B'.coeff_r_one hr1 hq1 hqm]; norm_num⟩

/-- **Theorem 4A.4h.** In the setting of Theorem 4A.4g, if `r ≡ -1 (mod pq)` and `τ = q mod p`
has `2 ≤ τ` and `2 τ < p`, then `Φ_pqrs` has a coefficient `±3`. -/
theorem three_le_height_r_neg_one (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hp3 : 3 ≤ p) (hpq : p < q) (hqr : q < r) (hms : p * q * r < s) (hw : 2 ≤ w)
    (hwn : w % (p * q) = 1) (hgw : (p * q).totient * w < r)
    (hsw : (s * w) % (p * q * r) = 1 ∨ (s * w) % (p * q * r) = p * q * r - 1)
    (hr1 : r % (p * q) = p * q - 1) (hτ2 : 2 ≤ q % p) (hτp : 2 * (q % p) < p) :
    ∃ N, 3 ≤ |(cyclotomic (p * q * r * s) ℤ).coeff N| := by
  rcases hsw with h1 | h1
  · have B := Base.mk hp hq hr hs hp3 hpq hqr hms hw hwn hgw h1
    exact ⟨_, by rw [B.coeff_r_neg_one hr1 hτ2 hτp]; norm_num⟩
  · obtain ⟨s', B', hrefl⟩ := exists_reflect hp hq hr hs hp3 hpq hqr hms hw hwn hgw h1
    obtain ⟨N', hN'⟩ := hrefl (s' * (q * r + (q - 1) * w + (2 * (q % p) - 1))
        + ((q + p - 1) * r + ((p * q).totient - q)))
    exact ⟨N', by rw [hN', B'.coeff_r_neg_one hr1 hτ2 hτp]; norm_num⟩

/-- **Theorem 4A.4i.** In the setting of Theorem 4A.4g, if `r ≡ -1 (mod pq)` and the inverse
`j` of `q` modulo `p` has `2 ≤ j` and `2 j < p`, then `Φ_pqrs` has a coefficient `±3`. -/
theorem three_le_height_r_neg_one' (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hp3 : 3 ≤ p) (hpq : p < q) (hqr : q < r) (hms : p * q * r < s) (hw : 2 ≤ w)
    (hwn : w % (p * q) = 1) (hgw : (p * q).totient * w < r)
    (hsw : (s * w) % (p * q * r) = 1 ∨ (s * w) % (p * q * r) = p * q * r - 1)
    (hr1 : r % (p * q) = p * q - 1) {j : ℕ} (hj : (j * q) % p = 1) (hj2 : 2 ≤ j)
    (hjp : 2 * j < p) :
    ∃ N, 3 ≤ |(cyclotomic (p * q * r * s) ℤ).coeff N| := by
  rcases hsw with h1 | h1
  · have B := Base.mk hp hq hr hs hp3 hpq hqr hms hw hwn hgw h1
    exact ⟨_, by rw [B.coeff_r_neg_one' hr1 hj hj2 hjp]; norm_num⟩
  · obtain ⟨s', B', hrefl⟩ := exists_reflect hp hq hr hs hp3 hpq hqr hms hw hwn hgw h1
    obtain ⟨N', hN'⟩ := hrefl (s' * (q * r + (q - 1) * w + 1)
        + ((q + p - 1) * r + ((p * q).totient - 1 - j * q)))
    exact ⟨N', by rw [hN', B'.coeff_r_neg_one' hr1 hj hj2 hjp]; norm_num⟩

/-- **Theorem 4A.4j.** In the setting of Theorem 4A.4g with `5 ≤ p`, if `r ≡ 1 (mod pq)` and
`q ≡ 1 (mod p)`, then `Φ_pqrs` has a coefficient `±3`. -/
theorem three_le_height_r_one_q_one (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hp5 : 5 ≤ p) (hpq : p < q) (hqr : q < r) (hms : p * q * r < s) (hw : 2 ≤ w)
    (hwn : w % (p * q) = 1) (hgw : (p * q).totient * w < r)
    (hsw : (s * w) % (p * q * r) = 1 ∨ (s * w) % (p * q * r) = p * q * r - 1)
    (hr1 : r % (p * q) = 1) (hq1 : q % p = 1) :
    ∃ N, 3 ≤ |(cyclotomic (p * q * r * s) ℤ).coeff N| := by
  have hp3 : 3 ≤ p := by omega
  rcases hsw with h1 | h1
  · have B := Base.mk hp hq hr hs hp3 hpq hqr hms hw hwn hgw h1
    exact ⟨_, by rw [B.coeff_r_one_q_one hp5 hr1 hq1]; norm_num⟩
  · obtain ⟨s', B', hrefl⟩ := exists_reflect hp hq hr hs hp3 hpq hqr hms hw hwn hgw h1
    obtain ⟨N', hN'⟩ := hrefl (s' * ((2 * q + 1) * r + (q - 1) * w + (p - 1))
        + ((q + p - 1) * r + ((p - 3) * q + 2)))
    exact ⟨N', by rw [hN', B'.coeff_r_one_q_one hp5 hr1 hq1]; norm_num⟩

end Quinary.Window
