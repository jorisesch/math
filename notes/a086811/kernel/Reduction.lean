import Mathlib
/-!
# Reduction of the A086811 divisor sum (independent route)

Cyclotomic identities used to turn `b n q` into a finite sum over prime supports.
-/
open Polynomial

namespace MolRed

variable {R : Type*} [CommRing R]

/-- `Φ_{D t}(X) = Φ_D(X^t)` when every prime factor of `t` divides `D`. -/
theorem cyclotomic_mul_expand (D : ℕ) (hD : D ≠ 0) :
    ∀ t : ℕ, t ≠ 0 → (∀ p ∈ t.primeFactors, p ∣ D) →
      cyclotomic (D * t) R = expand R t (cyclotomic D R) := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro ht hpf
    by_cases h1 : t = 1
    · subst h1; simp
    obtain ⟨p, hp, hpt⟩ := Nat.exists_prime_and_dvd h1
    obtain ⟨t', rfl⟩ := hpt
    have ht' : t' ≠ 0 := by rintro rfl; simp at ht
    have hlt : t' < p * t' := by
      have := hp.two_le; nlinarith [Nat.pos_of_ne_zero ht']
    have hpf' : ∀ r ∈ t'.primeFactors, r ∣ D := by
      intro r hr
      apply hpf r
      rw [Nat.primeFactors_mul hp.ne_zero ht']
      exact Finset.mem_union_right _ hr
    have hpD : p ∣ D := hpf p (by
      rw [Nat.primeFactors_mul hp.ne_zero ht']
      exact Finset.mem_union_left _ (hp.primeFactors.symm ▸ Finset.mem_singleton_self p))
    have := ih t' hlt ht' hpf'
    calc cyclotomic (D * (p * t')) R = cyclotomic (D * t' * p) R := by ring_nf
      _ = expand R p (cyclotomic (D * t') R) :=
          (cyclotomic_expand_eq_cyclotomic hp (dvd_mul_of_dvd_left hpD t') R).symm
      _ = expand R (p * t') (cyclotomic D R) := by rw [this, expand_mul]

end MolRed

namespace MolRed

open Finset

/-- product of a finite set of naturals -/
def pr (U : Finset ℕ) : ℕ := ∏ p ∈ U, p

/-- the binomial `1 - X^d` -/
noncomputable def bin (R : Type*) [CommRing R] (d : ℕ) : R[X] := 1 - X ^ d

/-- products of `1 - X^d` over the divisors `d` of `∏ S` with `μ(d) = 1` (`Pos`) and `μ(d) = -1` (`Neg`) -/
noncomputable def Pos (R : Type*) [CommRing R] (S : Finset ℕ) : R[X] :=
  ∏ U ∈ S.powerset.filter (fun U => Even U.card), bin R (pr U)

noncomputable def Neg (R : Type*) [CommRing R] (S : Finset ℕ) : R[X] :=
  ∏ U ∈ S.powerset.filter (fun U => ¬ Even U.card), bin R (pr U)

variable (R : Type*) [CommRing R]

theorem expand_bin (p d : ℕ) : expand R p (bin R d) = bin R (p * d) := by
  simp only [bin, map_sub, map_one, map_pow, expand_X, ← pow_mul]

theorem pr_insert {p : ℕ} {U : Finset ℕ} (h : p ∉ U) : pr (insert p U) = p * pr U := by
  simp [pr, prod_insert h]

/-- splitting the subsets of `insert p S` by whether they contain `p` -/
theorem prod_powerset_insert_filter {p : ℕ} {S : Finset ℕ} (hp : p ∉ S) (P : ℕ → Prop) [DecidablePred P]
    (f : Finset ℕ → R[X]) :
    ∏ U ∈ (insert p S).powerset.filter (fun U => P U.card), f U
      = (∏ U ∈ S.powerset.filter (fun U => P U.card), f U) *
        ∏ U ∈ S.powerset.filter (fun U => P (U.card + 1)), f (insert p U) := by
  rw [powerset_insert, filter_union, prod_union]
  · congr 1
    rw [filter_image, prod_image]
    · apply prod_congr
      · ext U; simp only [mem_filter, mem_powerset, Function.comp]
        constructor
        · rintro ⟨hU, hP⟩
          refine ⟨hU, ?_⟩
          rwa [card_insert_of_notMem (fun h => hp (hU h))] at hP
        · rintro ⟨hU, hP⟩
          refine ⟨hU, ?_⟩
          rwa [card_insert_of_notMem (fun h => hp (hU h))]
      · intros; rfl
    · intro U hU V hV hUV
      simp only [coe_filter, Set.mem_setOf_eq, mem_powerset] at hU hV
      have hpU : p ∉ U := fun h => hp (hU.1 h)
      have hpV : p ∉ V := fun h => hp (hV.1 h)
      rw [← erase_insert hpU, ← erase_insert hpV, hUV]
  · rw [disjoint_left]
    intro U hU hU'
    simp only [mem_filter, mem_powerset, mem_image] at hU hU'
    obtain ⟨⟨V, _, rfl⟩, _⟩ := hU'
    exact hp (hU.1 (mem_insert_self p V))

theorem pos_insert {p : ℕ} {S : Finset ℕ} (hp : p ∉ S) :
    Pos R (insert p S) = Pos R S * expand R p (Neg R S) := by
  unfold Pos Neg
  rw [prod_powerset_insert_filter R hp (fun k => Even k), map_prod]
  congr 1
  apply prod_congr
  · ext U; simp [Nat.even_add_one]
  · intro U hU
    simp only [mem_filter, mem_powerset] at hU
    rw [pr_insert (fun h => hp (hU.1 h)), expand_bin]

theorem neg_insert {p : ℕ} {S : Finset ℕ} (hp : p ∉ S) :
    Neg R (insert p S) = Neg R S * expand R p (Pos R S) := by
  unfold Pos Neg
  rw [prod_powerset_insert_filter R hp (fun k => ¬ Even k), map_prod]
  congr 1
  apply prod_congr
  · ext U; simp [Nat.even_add_one]
  · intro U hU
    simp only [mem_filter, mem_powerset] at hU
    rw [pr_insert (fun h => hp (hU.1 h)), expand_bin]

/-- the cyclotomic polynomial of a squarefree number as a quotient of binomial products:
`ε Φ_s Neg = Pos` for `|S|` even and `ε Φ_s Pos = Neg` for `|S|` odd (`ε = -1` only for `S = ∅`) -/
theorem cyclotomic_pos_neg : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
    ((if S = ∅ then -1 else 1) * cyclotomic (pr S) R *
      (if Even S.card then Neg R S else Pos R S)) = (if Even S.card then Pos R S else Neg R S) := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    simp [Pos, Neg, pr, bin, Finset.filter_singleton]
  | insert p S hp ih =>
    intro hpr
    have hpS : ∀ r ∈ S, r.Prime := fun r hr => hpr r (mem_insert_of_mem hr)
    have hpp : p.Prime := hpr p (mem_insert_self p S)
    have IH := ih hpS
    have hndvd : ¬ p ∣ pr S := by
      have hc : Nat.Coprime p (pr S) := by
        unfold pr
        apply Nat.Coprime.prod_right
        intro r hr
        exact (Nat.coprime_primes hpp (hpS r hr)).2 (fun h => hp (h ▸ hr))
      exact (Nat.Prime.coprime_iff_not_dvd hpp).1 hc
    have hexp := cyclotomic_expand_eq_cyclotomic_mul hpp hndvd R
    have hcard : (insert p S).card = S.card + 1 := card_insert_of_notMem hp
    rw [pr_insert hp, pos_insert R hp, neg_insert R hp, hcard, mul_comm p (pr S)]
    simp only [(insert_nonempty p S).ne_empty, if_false, one_mul, Nat.even_add_one]
    by_cases he : Even S.card
    · simp only [he, if_true, not_true, if_false] at IH ⊢
      -- IH : ε Φ_s Neg = Pos
      have h2 := congrArg (expand R p) IH
      rw [map_mul, map_mul, hexp] at h2
      have hε : expand R p (if S = ∅ then (-1 : R[X]) else 1) = if S = ∅ then -1 else 1 := by
        split_ifs <;> simp
      rw [hε] at h2
      rw [← h2, ← IH]; ring
    · simp only [he, if_false, not_false_eq_true, if_true] at IH ⊢
      have hS : S ≠ ∅ := by rintro rfl; simp at he
      simp only [hS, if_false, one_mul] at IH
      have h2 := congrArg (expand R p) IH
      rw [map_mul, hexp] at h2
      rw [← h2, ← IH]; ring


/-! ## Power series: `T_S = Pos / Neg` and the `q` part -/

section PS
open PowerSeries

/-- `T_S^z` as a power series over `ℚ` (`z = true` is `+1`) -/
noncomputable def Tz (S : Finset ℕ) (z : Bool) : PowerSeries ℚ :=
  if z then (Pos ℚ S : PowerSeries ℚ) * (Neg ℚ S : PowerSeries ℚ)⁻¹
  else (Neg ℚ S : PowerSeries ℚ) * (Pos ℚ S : PowerSeries ℚ)⁻¹

theorem pr_pos {U : Finset ℕ} (hU : ∀ p ∈ U, p.Prime) : 0 < pr U :=
  Finset.prod_pos fun p hp => (hU p hp).pos

theorem eval_bin {d : ℕ} (hd : 0 < d) : (bin ℚ d).eval 0 = 1 := by
  simp [bin, hd.ne']

theorem pos_eval_zero {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) : (Pos ℚ S).eval 0 = 1 := by
  unfold Pos
  rw [eval_prod]
  refine Finset.prod_eq_one fun U hU => eval_bin (pr_pos fun p hp => hS p ?_)
  exact (mem_powerset.1 (mem_filter.1 hU).1) hp

theorem neg_eval_zero {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) : (Neg ℚ S).eval 0 = 1 := by
  unfold Neg
  rw [eval_prod]
  refine Finset.prod_eq_one fun U hU => eval_bin (pr_pos fun p hp => hS p ?_)
  exact (mem_powerset.1 (mem_filter.1 hU).1) hp

theorem cc_coe (f : ℚ[X]) : constantCoeff (f : PowerSeries ℚ) = f.eval 0 := by
  rw [constantCoeff_coe, coeff_zero_eq_eval_zero]

theorem Tz_mul {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (z : Bool) : Tz S z * Tz S (!z) = 1 := by
  have h1 : (Pos ℚ S : PowerSeries ℚ) * (Pos ℚ S : PowerSeries ℚ)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by rw [cc_coe, pos_eval_zero hS]; norm_num)
  have h2 : (Neg ℚ S : PowerSeries ℚ) * (Neg ℚ S : PowerSeries ℚ)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by rw [cc_coe, neg_eval_zero hS]; norm_num)
  cases z <;> simp only [Tz, Bool.not_false, Bool.not_true, Bool.false_eq_true, if_true, if_false] <;>
    linear_combination (↑(Neg ℚ S) * (↑(Neg ℚ S))⁻¹ : PowerSeries ℚ) * h1 + h2

/-- `Φ_s` as a power series: `ε T_S^{±1}` -/
theorem cyclotomic_eq_Tz {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    ((cyclotomic (pr S) ℚ : ℚ[X]) : PowerSeries ℚ) =
      (if S = ∅ then -1 else 1) * Tz S (Even S.card) := by
  have key := cyclotomic_pos_neg ℚ S hS
  have h1 : (Pos ℚ S : PowerSeries ℚ) * (Pos ℚ S : PowerSeries ℚ)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by rw [cc_coe, pos_eval_zero hS]; norm_num)
  have h2 : (Neg ℚ S : PowerSeries ℚ) * (Neg ℚ S : PowerSeries ℚ)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by rw [cc_coe, neg_eval_zero hS]; norm_num)
  have hε : ((if S = ∅ then -1 else 1 : ℚ[X]) : PowerSeries ℚ) = if S = ∅ then -1 else 1 := by
    split_ifs <;> simp
  have hεε : ((if S = ∅ then -1 else 1 : PowerSeries ℚ)) * (if S = ∅ then -1 else 1) = 1 := by
    split_ifs <;> simp
  set ε : PowerSeries ℚ := if S = ∅ then -1 else 1 with hεdef
  set Φ : PowerSeries ℚ := ((cyclotomic (pr S) ℚ : ℚ[X]) : PowerSeries ℚ)
  by_cases he : Even S.card
  · simp only [he, if_true, decide_true] at key ⊢
    have k2 := congrArg (fun f : ℚ[X] => (f : PowerSeries ℚ)) key
    simp only [Polynomial.coe_mul, hε] at k2
    simp only [Tz, if_true]
    linear_combination ε * (↑(Neg ℚ S))⁻¹ * k2 - Φ * hεε - Φ * ε * ε * h2
  · simp only [he, if_false, decide_false] at key ⊢
    have k2 := congrArg (fun f : ℚ[X] => (f : PowerSeries ℚ)) key
    simp only [Polynomial.coe_mul, hε] at k2
    simp only [Tz, Bool.false_eq_true, if_false]
    linear_combination ε * (↑(Pos ℚ S))⁻¹ * k2 - Φ * hεε - Φ * ε * ε * h1

theorem Tz_cc {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (z : Bool) : constantCoeff (Tz S z) = 1 := by
  cases z <;> simp [Tz, PowerSeries.constantCoeff_inv, constantCoeff_coe, coeff_zero_eq_eval_zero,
    pos_eval_zero hS, neg_eval_zero hS]

theorem pr_not_dvd {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {q : ℕ} (hq : q.Prime) (hqS : q ∉ S) :
    ¬ q ∣ pr S := by
  have hc : Nat.Coprime q (pr S) := by
    unfold pr
    apply Nat.Coprime.prod_right
    intro r hr
    exact (Nat.coprime_primes hq (hS r hr)).2 (fun h => hqS (h ▸ hr))
  exact (Nat.Prime.coprime_iff_not_dvd hq).1 hc

/-- the `q` part: `[y^L] Φ_{sq} = [y^L] T_S^{∓1}` for `L < q` -/
theorem coeff_cyclotomic_mul_q {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {q : ℕ} (hq : q.Prime)
    (hqS : q ∉ S) {L : ℕ} (hL : L < q) :
    (cyclotomic (pr S * q) ℚ).coeff L = PowerSeries.coeff L (Tz S (!decide (Even S.card))) := by
  set e := decide (Even S.card)
  set ε : PowerSeries ℚ := if S = ∅ then -1 else 1 with hεdef
  have hεε : ε * ε = 1 := by rw [hεdef]; split_ifs <;> simp
  have hΦ := cyclotomic_eq_Tz (S := S) hS
  have hexp := cyclotomic_expand_eq_cyclotomic_mul hq (pr_not_dvd hS hq hqS) ℚ
  set Φ : PowerSeries ℚ := ((cyclotomic (pr S) ℚ : ℚ[X]) : PowerSeries ℚ) with hΦdef
  set Ψ : PowerSeries ℚ := ((cyclotomic (pr S * q) ℚ : ℚ[X]) : PowerSeries ℚ) with hΨdef
  set E : PowerSeries ℚ := ((expand ℚ q (cyclotomic (pr S) ℚ) : ℚ[X]) : PowerSeries ℚ) with hEdef
  have hE : E = Ψ * Φ := by rw [hEdef, hexp, Polynomial.coe_mul]
  set B := ε * Tz S (!e) with hB
  have hΦB : Φ * B = 1 := by
    rw [hB, hΦ, show ∀ a b c d : PowerSeries ℚ, a * b * (c * d) = (a * c) * (b * d) from
      fun _ _ _ _ => by ring, hεε, Tz_mul hS, one_mul]
  have hΨ : Ψ = E * B := by rw [hE, mul_assoc, hΦB, mul_one]
  rw [← Polynomial.coeff_coe, ← hΨdef, hΨ, PowerSeries.coeff_mul]
  -- only `i = 0` contributes from `E` below degree `q`
  rw [Finset.sum_eq_single (0, L)]
  · simp only
    rw [hEdef, Polynomial.coeff_coe, coeff_expand hq.pos, if_pos (dvd_zero q), Nat.zero_div, hB]
    have h0 : (cyclotomic (pr S) ℚ).coeff 0 = constantCoeff Φ := by
      rw [hΦdef, constantCoeff_coe]
    rw [h0, hΦ, map_mul, Tz_cc hS, mul_one]
    by_cases h : S = ∅ <;> simp [hεdef, h]
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    have hi : i ≠ 0 := by rintro rfl; simp at hij; exact hne (by rw [hij])
    rw [hEdef, Polynomial.coeff_coe, coeff_expand hq.pos, if_neg, zero_mul]
    intro hdvd
    exact hi (Nat.eq_zero_of_dvd_of_lt hdvd (by omega))
  · intro h; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add L)) h

theorem Tz_empty_true : Tz ∅ true = 1 - PowerSeries.X := by
  simp [Tz, Pos, Neg, pr, bin, Finset.filter_singleton]

/-- `[y^L] (Φ_s + Φ_{sq}) = [y^L] (T_S + T_S⁻¹)` -/
theorem coeff_pair {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {q : ℕ} (hq : q.Prime)
    (hqS : q ∉ S) {L : ℕ} (hL : L < q) (h : S ≠ ∅ ∨ 2 ≤ L) :
    (cyclotomic (pr S) ℚ).coeff L + (cyclotomic (pr S * q) ℚ).coeff L
      = PowerSeries.coeff L (Tz S true) + PowerSeries.coeff L (Tz S false) := by
  rw [coeff_cyclotomic_mul_q hS hq hqS hL, ← Polynomial.coeff_coe, cyclotomic_eq_Tz hS]
  by_cases hS0 : S = ∅
  · subst hS0
    have hL2 : 2 ≤ L := h.resolve_left (fun h => h rfl)
    have he0 : Even (Finset.card (∅ : Finset ℕ)) := ⟨0, rfl⟩
    simp only [if_true, he0, decide_true, Bool.not_true, Tz_empty_true]
    rw [neg_one_mul, map_neg, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X,
      if_neg (by omega), if_neg (by omega)]
    ring
  · simp only [hS0, if_false, one_mul]
    cases decide (Even S.card) <;> simp only [Bool.not_true, Bool.not_false] <;> ring

end PS

end MolRed
