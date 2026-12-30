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

theorem coe_expand (p : ℕ) (hp : p ≠ 0) (f : ℚ[X]) :
    ((expand ℚ p f : ℚ[X]) : PowerSeries ℚ) = PowerSeries.expand p hp (f : PowerSeries ℚ) := by
  ext n
  rw [Polynomial.coeff_coe, coeff_expand (Nat.pos_of_ne_zero hp), PowerSeries.coeff_expand]
  split_ifs <;> simp [Polynomial.coeff_coe]

theorem expand_inv (p : ℕ) (hp : p ≠ 0) (f : PowerSeries ℚ) (hf : constantCoeff f ≠ 0) :
    PowerSeries.expand p hp f⁻¹ = (PowerSeries.expand p hp f)⁻¹ := by
  rw [PowerSeries.eq_inv_iff_mul_eq_one (by rwa [PowerSeries.constantCoeff_expand]), ← map_mul,
    PowerSeries.inv_mul_cancel _ hf, map_one]

/-- including a prime: `T_{S ∪ p}^z = T_S^z · T_S^{-z}(X^p)` -/
theorem Tz_insert {S : Finset ℕ} (hS : ∀ r ∈ S, r.Prime) {p : ℕ} (hp : p.Prime) (hpS : p ∉ S)
    (z : Bool) : Tz (insert p S) z = Tz S z * PowerSeries.expand p hp.ne_zero (Tz S (!z)) := by
  have hP := (by rw [cc_coe, pos_eval_zero hS]; norm_num :
    constantCoeff (Pos ℚ S : PowerSeries ℚ) ≠ 0)
  have hN := (by rw [cc_coe, neg_eval_zero hS]; norm_num :
    constantCoeff (Neg ℚ S : PowerSeries ℚ) ≠ 0)
  cases z <;>
  simp only [Tz, Bool.not_false, Bool.not_true, Bool.false_eq_true, if_true, if_false,
    pos_insert ℚ hpS, neg_insert ℚ hpS, Polynomial.coe_mul, coe_expand p hp.ne_zero, map_mul,
    PowerSeries.mul_inv_rev, expand_inv p hp.ne_zero _ hP, expand_inv p hp.ne_zero _ hN] <;> ring

end PS

section Two
open PowerSeries

theorem rescale_inv (f : PowerSeries ℚ) (hf : constantCoeff f ≠ 0) (a : ℚ) :
    rescale a f⁻¹ = (rescale a f)⁻¹ := by
  have hc : constantCoeff (rescale a f) = constantCoeff f := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul,
      coeff_zero_eq_constantCoeff_apply]
  rw [PowerSeries.eq_inv_iff_mul_eq_one (by rwa [hc]), ← map_mul, PowerSeries.inv_mul_cancel _ hf,
    map_one]

theorem bin_two {d : ℕ} (hd : Odd d) :
    ((expand ℚ 2 (bin ℚ d) : ℚ[X]) : PowerSeries ℚ)
      = (bin ℚ d : PowerSeries ℚ) * rescale (-1) (bin ℚ d : PowerSeries ℚ) := by
  rw [expand_bin]
  simp only [bin, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X,
    map_sub, map_one, map_pow, rescale_X]
  rw [mul_pow, ← map_pow, hd.neg_one_pow, map_neg, map_one]
  ring

theorem prod_two (T : Finset (Finset ℕ)) (hT : ∀ U ∈ T, Odd (pr U)) :
    ((expand ℚ 2 (∏ U ∈ T, bin ℚ (pr U)) : ℚ[X]) : PowerSeries ℚ)
      = ((∏ U ∈ T, bin ℚ (pr U) : ℚ[X]) : PowerSeries ℚ) *
        rescale (-1) ((∏ U ∈ T, bin ℚ (pr U) : ℚ[X]) : PowerSeries ℚ) := by
  have hc : ∀ (g : Finset ℕ → ℚ[X]), ((∏ U ∈ T, g U : ℚ[X]) : PowerSeries ℚ)
      = ∏ U ∈ T, (g U : PowerSeries ℚ) := fun g => map_prod (Polynomial.coeToPowerSeries.ringHom) g T
  rw [map_prod, hc, hc, map_prod, ← prod_mul_distrib]
  exact prod_congr rfl fun U hU => bin_two (hT U hU)

theorem pr_odd {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2) {U : Finset ℕ} (hU : U ⊆ S) :
    Odd (pr U) := by
  unfold pr
  exact Finset.prod_induction _ Odd (fun _ _ => Odd.mul) odd_one fun p hp =>
    (hS p (hU hp)).1.odd_of_ne_two (hS p (hU hp)).2

theorem expand_two_PN {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2) :
    PowerSeries.expand 2 two_ne_zero (Pos ℚ S : PowerSeries ℚ)
        = (Pos ℚ S : PowerSeries ℚ) * rescale (-1) (Pos ℚ S : PowerSeries ℚ) ∧
      PowerSeries.expand 2 two_ne_zero (Neg ℚ S : PowerSeries ℚ)
        = (Neg ℚ S : PowerSeries ℚ) * rescale (-1) (Neg ℚ S : PowerSeries ℚ) := by
  constructor
  · rw [← coe_expand, Pos]
    exact prod_two _ fun U hU => pr_odd hS (mem_powerset.1 (mem_filter.1 hU).1)
  · rw [← coe_expand, Neg]
    exact prod_two _ fun U hU => pr_odd hS (mem_powerset.1 (mem_filter.1 hU).1)

/-- the prime 2: `T_{S ∪ 2}^z(X) = T_S^{-z}(-X)` for odd `S` -/
theorem Tz_two {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2) (z : Bool) :
    Tz (insert 2 S) z = rescale (-1) (Tz S (!z)) := by
  have hS' : ∀ p ∈ S, p.Prime := fun p hp => (hS p hp).1
  have h2S : 2 ∉ S := fun h => (hS 2 h).2 rfl
  have hP := (by rw [cc_coe, pos_eval_zero hS']; norm_num :
    constantCoeff (Pos ℚ S : PowerSeries ℚ) ≠ 0)
  have hN := (by rw [cc_coe, neg_eval_zero hS']; norm_num :
    constantCoeff (Neg ℚ S : PowerSeries ℚ) ≠ 0)
  obtain ⟨e1, e2⟩ := expand_two_PN hS
  have hexp : PowerSeries.expand 2 two_ne_zero (Tz S (!z)) = Tz S (!z) * rescale (-1) (Tz S (!z)) := by
    cases z <;>
    simp only [Tz, Bool.not_false, Bool.not_true, Bool.false_eq_true, if_true, if_false, map_mul,
      expand_inv 2 two_ne_zero _ hP, expand_inv 2 two_ne_zero _ hN, rescale_inv _ hP,
      rescale_inv _ hN, e1, e2, PowerSeries.mul_inv_rev] <;> ring
  rw [Tz_insert hS' Nat.prime_two h2S, hexp, ← mul_assoc, Tz_mul hS', one_mul]

theorem coeff_Tz_two {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2) (z : Bool) (L : ℕ) :
    PowerSeries.coeff L (Tz (insert 2 S) z) = (-1) ^ L * PowerSeries.coeff L (Tz S (!z)) := by
  rw [Tz_two hS, coeff_rescale]

end Two

section Cong

/-- congruence modulo `X^m` -/
def Cong (m : ℕ) (f g : PowerSeries ℚ) : Prop := PowerSeries.X ^ m ∣ f - g

theorem Cong.refl (m : ℕ) (f : PowerSeries ℚ) : Cong m f f := by simp [Cong]
theorem Cong.symm {m : ℕ} {f g : PowerSeries ℚ} (h : Cong m f g) : Cong m g f := by
  unfold Cong at *; rw [← neg_sub]; exact (dvd_neg).2 h
theorem Cong.trans {m : ℕ} {f g h : PowerSeries ℚ} (h1 : Cong m f g) (h2 : Cong m g h) : Cong m f h := by
  unfold Cong at *; rw [show f - h = (f - g) + (g - h) by ring]; exact dvd_add h1 h2
theorem Cong.mul {m : ℕ} {f g f' g' : PowerSeries ℚ} (h1 : Cong m f g) (h2 : Cong m f' g') :
    Cong m (f * f') (g * g') := by
  unfold Cong at *
  rw [show f * f' - g * g' = (f - g) * f' + g * (f' - g') by ring]
  exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_right h2 _)
theorem Cong.add {m : ℕ} {f g f' g' : PowerSeries ℚ} (h1 : Cong m f g) (h2 : Cong m f' g') :
    Cong m (f + f') (g + g') := by
  unfold Cong at *; rw [show f + f' - (g + g') = (f - g) + (f' - g') by ring]; exact dvd_add h1 h2
theorem Cong.mono {m m' : ℕ} (h : m' ≤ m) {f g : PowerSeries ℚ} (h1 : Cong m f g) : Cong m' f g :=
  dvd_trans (pow_dvd_pow _ h) h1
theorem Cong.coeff {m : ℕ} {f g : PowerSeries ℚ} (h : Cong m f g) {i : ℕ} (hi : i < m) :
    PowerSeries.coeff i f = PowerSeries.coeff i g := by
  have := (PowerSeries.X_pow_dvd_iff).1 h i hi
  rw [map_sub, sub_eq_zero] at this; exact this
theorem Cong.of_coeff {m : ℕ} {f g : PowerSeries ℚ}
    (h : ∀ i < m, PowerSeries.coeff i f = PowerSeries.coeff i g) : Cong m f g :=
  PowerSeries.X_pow_dvd_iff.2 fun i hi => by rw [map_sub, h i hi, sub_self]

theorem Cong.expand {m : ℕ} {f g : PowerSeries ℚ} (h : Cong m f g) (p : ℕ) (hp : p ≠ 0) :
    Cong (p * m) (PowerSeries.expand p hp f) (PowerSeries.expand p hp g) := by
  unfold Cong at *
  obtain ⟨k, hk⟩ := h
  refine ⟨PowerSeries.expand p hp k, ?_⟩
  rw [← map_sub, hk, map_mul, map_pow, PowerSeries.expand_X, ← pow_mul]

/-- `expand_p f ≡ 1 mod X^p` when `f` has constant coefficient 1 -/
theorem expand_cong_one {f : PowerSeries ℚ} (hf : PowerSeries.constantCoeff f = 1) (p : ℕ) (hp : p ≠ 0) :
    Cong p (PowerSeries.expand p hp f) 1 := by
  have h : Cong 1 f 1 := Cong.of_coeff fun i hi => by
    have : i = 0 := by omega
    subst this; rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hf]; simp
  have := h.expand p hp
  rwa [mul_one, map_one] at this

/-- adding primes `≥ m` keeps `T_S^z` modulo `X^m` -/
theorem Tz_insert_cong {S : Finset ℕ} (hS : ∀ r ∈ S, r.Prime) {p : ℕ} (hp : p.Prime) (hpS : p ∉ S)
    (z : Bool) {m : ℕ} (hm : m ≤ p) : Cong m (Tz (insert p S) z) (Tz S z) := by
  rw [Tz_insert hS hp hpS]
  have := (expand_cong_one (Tz_cc hS (!z)) p hp.ne_zero).mono hm
  simpa using (Cong.refl m (Tz S z)).mul this

end Cong



/-! ## Regrouping the divisor sum of `b` -/

section Divisors

/-- the primes up to `n` -/
def Pset (n : ℕ) : Finset ℕ := (Finset.range (n + 1)).filter Nat.Prime

theorem primorial_eq (n : ℕ) : primorial n = pr (Pset n) := rfl

theorem Pset_prime {n p : ℕ} (h : p ∈ Pset n) : p.Prime := (Finset.mem_filter.1 h).2

/-- index set: `t ∣ n` and a set `S` of primes `≤ n` containing the primes of `t` -/
def Dset (n : ℕ) : Finset (ℕ × Finset ℕ) :=
  (n.divisors ×ˢ (Pset n).powerset).filter (fun x => x.1.primeFactors ⊆ x.2)

theorem pr_primeFactors {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) : (pr S).primeFactors = S :=
  Nat.primeFactors_prod hS

theorem coeff_cyc_mul {D t : ℕ} (hD : D ≠ 0) (ht : t ≠ 0) (hpt : ∀ p ∈ t.primeFactors, p ∣ D)
    (n : ℕ) : (cyclotomic (D * t) ℚ).coeff n = if t ∣ n then (cyclotomic D ℚ).coeff (n / t) else 0 := by
  rw [cyclotomic_mul_expand D hD t ht hpt, coeff_expand (Nat.pos_of_ne_zero ht)]

theorem pr_dvd_primorial {n : ℕ} {S : Finset ℕ} (hS : S ⊆ Pset n) : pr S ∣ primorial n := by
  rw [primorial_eq]; exact Finset.prod_dvd_prod_of_subset _ _ _ hS

theorem prime_le_of_dvd_M {n p : ℕ} (hp : p.Prime) (h : p ∣ n * primorial n) (hn : n ≠ 0) : p ≤ n := by
  rcases (Nat.Prime.dvd_mul hp).1 h with h1 | h1
  · exact Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h1
  · rw [primorial_eq, pr] at h1
    obtain ⟨r, hr, hpr⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 h1
    have := (Nat.prime_dvd_prime_iff_eq hp (Pset_prime hr)).1 hpr
    subst this
    exact Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_filter.1 hr).1)

/-- the summand of `b` -/
noncomputable def fb (n q d : ℕ) : ℚ :=
  ((cyclotomic d ℚ).coeff n + (cyclotomic (d * q) ℚ).coeff n) / (2 * (d : ℚ))

theorem sum_regroup {n q : ℕ} (hn : 2 ≤ n) (hq : q.Prime) (hnq : n < q) :
    ∑ d ∈ (n * primorial n).divisors, fb n q d = ∑ x ∈ Dset n, fb n q (x.1 * pr x.2) := by
  have hn0 : n ≠ 0 := by omega
  have hP0 : primorial n ≠ 0 := (primorial_pos n).ne'
  have hM0 : n * primorial n ≠ 0 := mul_ne_zero hn0 hP0
  have hmem : ∀ x ∈ Dset n, x.1 ∣ n ∧ x.2 ⊆ Pset n ∧ x.1.primeFactors ⊆ x.2 := by
    intro x hx
    simp only [Dset, Finset.mem_filter, Finset.mem_product, Nat.mem_divisors, Finset.mem_powerset] at hx
    exact ⟨hx.1.1.1, hx.1.2, hx.2⟩
  have hprS : ∀ x ∈ Dset n, ∀ p ∈ x.2, p.Prime := fun x hx p hp => Pset_prime ((hmem x hx).2.1 hp)
  have hinj : Set.InjOn (fun x : ℕ × Finset ℕ => x.1 * pr x.2) (Dset n) := by
    intro x hx y hy hxy
    simp only at hxy
    obtain ⟨hx1, hx2, hx3⟩ := hmem x hx
    obtain ⟨hy1, hy2, hy3⟩ := hmem y hy
    have hx0 : x.1 ≠ 0 := fun h => hn0 (Nat.eq_zero_of_zero_dvd (h ▸ hx1))
    have hy0 : y.1 ≠ 0 := fun h => hn0 (Nat.eq_zero_of_zero_dvd (h ▸ hy1))
    have hpx := pr_pos (hprS x hx)
    have hpy := pr_pos (hprS y hy)
    have hS : x.2 = y.2 := by
      have e1 := congrArg Nat.primeFactors hxy
      rw [Nat.primeFactors_mul hx0 hpx.ne', Nat.primeFactors_mul hy0 hpy.ne',
        pr_primeFactors (hprS x hx), pr_primeFactors (hprS y hy),
        Finset.union_eq_right.2 hx3, Finset.union_eq_right.2 hy3] at e1
      exact e1
    have ht : x.1 = y.1 := by
      rw [hS] at hxy; exact Nat.eq_of_mul_eq_mul_right hpy hxy
    exact Prod.ext ht hS
  rw [← Finset.sum_image hinj]
  symm
  apply Finset.sum_subset
  · intro d hd
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hd
    obtain ⟨hx1, hx2, _⟩ := hmem x hx
    rw [Nat.mem_divisors]
    exact ⟨Nat.mul_dvd_mul hx1 (pr_dvd_primorial hx2), hM0⟩
  · intro d hd hnot
    rw [Nat.mem_divisors] at hd
    have hd0 : d ≠ 0 := fun h => hM0 (Nat.eq_zero_of_zero_dvd (h ▸ hd.1))
    set S := d.primeFactors with hSdef
    have hSp : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
    set s := pr S with hsdef
    have hs0 : 0 < s := pr_pos hSp
    have hsd : s ∣ d := Nat.prod_primeFactors_dvd d
    obtain ⟨t, hdt⟩ := hsd
    have ht0 : t ≠ 0 := by rintro rfl; simp at hdt; exact hd0 hdt
    have htS : ∀ p ∈ t.primeFactors, p ∣ s := by
      intro p hp
      have hpS : p ∈ S := Nat.primeFactors_mono (Dvd.intro_left s hdt.symm) hd0 hp
      exact Finset.dvd_prod_of_mem _ hpS
    by_cases htn : t ∣ n
    · exfalso
      apply hnot
      refine Finset.mem_image.2 ⟨(t, S), ?_, ?_⟩
      · simp only [Dset, Finset.mem_filter, Finset.mem_product, Nat.mem_divisors, Finset.mem_powerset]
        refine ⟨⟨⟨htn, hn0⟩, fun p hp => ?_⟩, fun p hp => ?_⟩
        · have hpp := hSp p hp
          have hple := prime_le_of_dvd_M hpp
            (dvd_trans (Nat.dvd_of_mem_primeFactors hp) hd.1) hn0
          exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hple), hpp⟩
        · exact Nat.primeFactors_mono (Dvd.intro_left s hdt.symm) hd0 hp
      · simp only; rw [hdt, mul_comm]
    · unfold fb
      rw [hdt, coeff_cyc_mul hs0.ne' ht0 htS, if_neg htn,
        show s * t * q = s * q * t by ring,
        coeff_cyc_mul (mul_ne_zero hs0.ne' hq.ne_zero) ht0
          (fun p hp => dvd_mul_of_dvd_left (htS p hp) q), if_neg htn]
      simp

/-- each regrouped summand in terms of `T_S` -/
theorem fb_term {n q : ℕ} (hn : 2 ≤ n) (hq : q.Prime) (hnq : n < q) {x : ℕ × Finset ℕ}
    (hx : x ∈ Dset n) :
    fb n q (x.1 * pr x.2) = (PowerSeries.coeff (n / x.1) (Tz x.2 true)
      + PowerSeries.coeff (n / x.1) (Tz x.2 false)) / (2 * ((x.1 * pr x.2 : ℕ) : ℚ)) := by
  simp only [Dset, Finset.mem_filter, Finset.mem_product, Nat.mem_divisors, Finset.mem_powerset] at hx
  obtain ⟨⟨⟨htn, hn0⟩, hSP⟩, htS⟩ := hx
  obtain ⟨t, S⟩ := x
  simp only at htn hSP htS ⊢
  have hSp : ∀ p ∈ S, p.Prime := fun p hp => Pset_prime (hSP hp)
  have hs0 := pr_pos hSp
  have ht0 : t ≠ 0 := fun h => hn0 (Nat.eq_zero_of_zero_dvd (h ▸ htn))
  have htS' : ∀ p ∈ t.primeFactors, p ∣ pr S := fun p hp => Finset.dvd_prod_of_mem _ (htS hp)
  have hqS : q ∉ S := fun h => by
    have := Finset.mem_range.1 (Finset.mem_filter.1 (hSP h)).1; omega
  have hL : n / t < q := lt_of_le_of_lt (Nat.div_le_self n t) hnq
  unfold fb
  rw [mul_comm t, coeff_cyc_mul hs0.ne' ht0 htS', if_pos htn,
    show pr S * t * q = pr S * q * t by ring,
    coeff_cyc_mul (mul_ne_zero hs0.ne' hq.ne_zero) ht0
      (fun p hp => dvd_mul_of_dvd_left (htS' p hp) q), if_pos htn,
    coeff_pair hSp hq hqS hL]
  rcases Finset.eq_empty_or_nonempty S with h | h
  · right
    subst h
    have ht1 : t = 1 := by
      by_contra h1
      obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.2 (by omega : 1 < t)
      exact absurd (htS hp) (Finset.notMem_empty p)
    rw [ht1, Nat.div_one]; exact hn
  · left; exact h.ne_empty

end Divisors


/-! ## Folding primes that act by a scalar -/

section Split
open Finset

theorem sum_split (A : Finset ℕ) (w lam : ℕ → ℚ) (h : Finset ℕ → ℚ) :
    ∀ B : Finset ℕ, Disjoint A B → (∀ S1 ⊆ A, ∀ S2 ⊆ B, h (S1 ∪ S2) = h S1 * ∏ p ∈ S2, lam p) →
    ∑ S ∈ (A ∪ B).powerset, (∏ p ∈ (A ∪ B) \ S, w p) * h S
      = (∑ S ∈ A.powerset, (∏ p ∈ A \ S, w p) * h S) * ∏ p ∈ B, (w p + lam p) := by
  intro B
  induction B using Finset.induction_on with
  | empty => intros; simp
  | insert b B hb ih =>
    intro hAB hh
    have hbA : b ∉ A := fun h => disjoint_left.1 hAB h (mem_insert_self b B)
    have hAB' : Disjoint A B := disjoint_of_subset_right (subset_insert b B) hAB
    have hh' : ∀ S1 ⊆ A, ∀ S2 ⊆ B, h (S1 ∪ S2) = h S1 * ∏ p ∈ S2, lam p :=
      fun S1 h1 S2 h2 => hh S1 h1 S2 (h2.trans (subset_insert b B))
    have hbX : b ∉ A ∪ B := by simp [hbA, hb]
    rw [union_insert, sum_powerset_insert hbX, prod_insert hb, mul_left_comm, ← ih hAB' hh',
      mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun S hS => ?_
    have hSX := mem_powerset.1 hS
    have hbS : b ∉ S := fun h => hbX (hSX h)
    have e1 : insert b (A ∪ B) \ S = insert b ((A ∪ B) \ S) := by
      ext x; simp only [mem_sdiff, mem_insert]; constructor
      · rintro ⟨h1 | h1, h2⟩
        · left; exact h1
        · right; exact ⟨h1, h2⟩
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨Or.inl rfl, hbS⟩
        · exact ⟨Or.inr h1, h2⟩
    have e2 : insert b (A ∪ B) \ insert b S = (A ∪ B) \ S := by
      ext x; simp only [mem_sdiff, mem_insert]; constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact absurd (Or.inl h1) h2
        · exact ⟨h1, fun h => h2 (Or.inr h)⟩
      · rintro ⟨h1, h2⟩
        refine ⟨Or.inr h1, ?_⟩
        rintro (rfl | h)
        · exact hbX h1
        · exact h2 h
    have hsplit : S = (S ∩ A) ∪ (S ∩ B) := by
      ext x; simp only [mem_union, mem_inter]
      constructor
      · intro hx; rcases mem_union.1 (hSX hx) with h | h
        · left; exact ⟨hx, h⟩
        · right; exact ⟨hx, h⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hins : insert b S = (S ∩ A) ∪ insert b (S ∩ B) := by
      conv_lhs => rw [hsplit]
      ext x; simp only [mem_union, mem_insert, mem_inter]; tauto
    have hbSB : b ∉ S ∩ B := fun h => hb (mem_inter.1 h).2
    have hhS : h S = h (S ∩ A) * ∏ p ∈ S ∩ B, lam p := by
      conv_lhs => rw [hsplit]
      exact hh' _ inter_subset_right _ inter_subset_right
    have hhbS : h (insert b S) = lam b * h S := by
      rw [hins, hh _ inter_subset_right _ (insert_subset_insert b inter_subset_right),
        prod_insert hbSB, hhS]; ring
    rw [e1, e2, prod_insert (fun h => hbX (mem_sdiff.1 h).1 : b ∉ (A ∪ B) \ S), hhbS]
    ring

end Split


/-! ## The per-`t` sum -/

section PerT
open Finset

/-- `[y^L] (T_S + T_S⁻¹)` -/
noncomputable def cS (S : Finset ℕ) (L : ℕ) : ℚ :=
  PowerSeries.coeff L (Tz S true) + PowerSeries.coeff L (Tz S false)

theorem cS_insert_big {V : Finset ℕ} (hV : ∀ r ∈ V, r.Prime) {p : ℕ} (hp : p.Prime) (hpV : p ∉ V)
    {L : ℕ} (hL : L < p) : cS (insert p V) L = cS V L := by
  unfold cS
  rw [(Tz_insert_cong hV hp hpV true (m := L + 1) (by omega)).coeff (Nat.lt_succ_self L),
    (Tz_insert_cong hV hp hpV false (m := L + 1) (by omega)).coeff (Nat.lt_succ_self L)]

theorem cS_insert_two {V : Finset ℕ} (hV : ∀ r ∈ V, r.Prime ∧ r ≠ 2) (L : ℕ) :
    cS (insert 2 V) L = (-1) ^ L * cS V L := by
  unfold cS
  rw [coeff_Tz_two hV, coeff_Tz_two hV]
  simp only [Bool.not_true, Bool.not_false]; ring

/-- the scalar each prime of `B` contributes when included -/
def lam (L p : ℕ) : ℚ := if p = 2 then (-1) ^ L else 1

def Aset (n L : ℕ) : Finset ℕ := (Pset n).filter (fun p => p ≠ 2 ∧ p ≤ L)
def Bset (n L : ℕ) : Finset ℕ := (Pset n).filter (fun p => p = 2 ∨ L < p)

theorem Pset_eq (n L : ℕ) : Pset n = Aset n L ∪ Bset n L := by
  ext p; simp only [Aset, Bset, mem_union, mem_filter]
  constructor
  · intro h
    by_cases h2 : p = 2
    · right; exact ⟨h, Or.inl h2⟩
    · by_cases hL : p ≤ L
      · left; exact ⟨h, h2, hL⟩
      · right; exact ⟨h, Or.inr (by omega)⟩
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h

theorem AB_disjoint (n L : ℕ) : Disjoint (Aset n L) (Bset n L) := by
  rw [disjoint_left]
  intro p hA hB
  simp only [Aset, Bset, mem_filter] at hA hB
  rcases hB.2 with h | h
  · exact hA.2.1 h
  · omega

theorem cS_mult (n L : ℕ) : ∀ S1 ⊆ Aset n L, ∀ S2 ⊆ Bset n L,
    cS (S1 ∪ S2) L = cS S1 L * ∏ p ∈ S2, lam L p := by
  intro S1 hS1 S2
  induction S2 using Finset.induction_on with
  | empty => intro; simp
  | insert b S2 hb ih =>
    intro hS2
    have hbB := hS2 (mem_insert_self b S2)
    have ih' := ih ((subset_insert b S2).trans hS2)
    have hbS1 : b ∉ S1 := fun h => disjoint_left.1 (AB_disjoint n L) (hS1 h) hbB
    have hbV : b ∉ S1 ∪ S2 := by simp [hbS1, hb]
    have hVp : ∀ r ∈ S1 ∪ S2, r.Prime := by
      intro r hr
      rcases mem_union.1 hr with h | h
      · exact Pset_prime (mem_filter.1 (hS1 h)).1
      · exact Pset_prime (mem_filter.1 (hS2 (mem_insert_of_mem h))).1
    rw [union_insert, prod_insert hb]
    simp only [Bset, mem_filter] at hbB
    by_cases h2 : b = 2
    · subst h2
      have hodd : ∀ r ∈ S1 ∪ S2, r.Prime ∧ r ≠ 2 := by
        intro r hr
        refine ⟨hVp r hr, fun h => ?_⟩
        subst h
        rcases mem_union.1 hr with h | h
        · exact (mem_filter.1 (hS1 h)).2.1 rfl
        · exact hb h
      rw [cS_insert_two hodd, ih', lam, if_pos rfl]; ring
    · have hL : L < b := hbB.2.resolve_left h2
      rw [cS_insert_big hVp (Pset_prime hbB.1) hbV hL, ih', lam, if_neg h2]; ring

/-- the cost of excluding `p` at the divisor `t` -/
def cost (t p : ℕ) : ℕ := if p ∣ t then 0 else p

/-- `V_z = Σ_{S ⊆ A} ∏_{p ∈ A \ S} cost p · [y^L] T_S^z`, the quantity the kernel evaluates -/
noncomputable def Vz (n t L : ℕ) (z : Bool) : ℚ :=
  ∑ S ∈ (Aset n L).powerset, (∏ p ∈ Aset n L \ S, (cost t p : ℚ)) * PowerSeries.coeff L (Tz S z)

theorem sum_P_eq (n t L : ℕ) :
    ∑ S ∈ (Pset n).powerset, (∏ p ∈ Pset n \ S, (cost t p : ℚ)) * cS S L
      = (Vz n t L true + Vz n t L false) * ∏ p ∈ Bset n L, ((cost t p : ℚ) + lam L p) := by
  rw [Pset_eq n L, sum_split (Aset n L) (fun p => (cost t p : ℚ)) (lam L) (fun S => cS S L)
    (Bset n L) (AB_disjoint n L) (cS_mult n L)]
  congr 1
  unfold Vz cS
  rw [← sum_add_distrib]
  exact sum_congr rfl fun S _ => by ring

end PerT


/-! ## `b` as a sum over the divisors `t` of `n` -/

section Formula
open Finset

/-- the site's `b` (copied from the statement) -/
noncomputable def bsite (n q : ℕ) : ℚ :=
  ((n * primorial n : ℕ) : ℚ) * ∑ d ∈ (n * primorial n).divisors,
    ((cyclotomic d ℚ).coeff n + (cyclotomic (d * q) ℚ).coeff n) / (2 * (d : ℚ))

theorem weight_eq {n t : ℕ} (ht : t ∣ n) (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ Pset n) :
    (∏ p ∈ Pset n \ S, (cost t p : ℚ)) =
      if t.primeFactors ⊆ S then (primorial n : ℚ) / (pr S : ℚ) else 0 := by
  have hSp : ∀ p ∈ S, p.Prime := fun p hp => Pset_prime (hS hp)
  have ht0 : t ≠ 0 := fun h => hn (Nat.eq_zero_of_zero_dvd (h ▸ ht))
  split_ifs with h
  · have hprod : ∏ p ∈ Pset n \ S, (cost t p : ℚ) = ∏ p ∈ Pset n \ S, (p : ℚ) := by
      refine prod_congr rfl fun p hp => ?_
      have hpt : ¬ p ∣ t := by
        intro hd
        have hpp := Pset_prime (mem_sdiff.1 hp).1
        exact (mem_sdiff.1 hp).2 (h (Nat.mem_primeFactors.2 ⟨hpp, hd, ht0⟩))
      simp [cost, hpt]
    rw [hprod, eq_div_iff (by exact_mod_cast (pr_pos hSp).ne'), primorial_eq, pr, pr]
    push_cast
    exact prod_sdiff hS
  · obtain ⟨p, hpt, hpS⟩ := not_subset.1 h
    have hpp := Nat.prime_of_mem_primeFactors hpt
    have hpd := Nat.dvd_of_mem_primeFactors hpt
    have hpP : p ∈ Pset n := by
      refine mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_le ?_), hpp⟩
      exact (Nat.le_of_dvd (Nat.pos_of_ne_zero ht0) hpd).trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) ht)
    apply prod_eq_zero (mem_sdiff.2 ⟨hpP, hpS⟩)
    simp [cost, hpd]

/-- **The reduction**: `b n q = n/2 · Σ_{t ∣ n} (1/t) (V₊ + V₋) ∏_{p ∈ B} (cost p + λ p)` -/
theorem b_formula {n q : ℕ} (hn : 2 ≤ n) (hq : q.Prime) (hnq : n < q) :
    bsite n q = (n : ℚ) / 2 * ∑ t ∈ n.divisors, (1 / (t : ℚ)) *
      ((Vz n t (n / t) true + Vz n t (n / t) false) *
        ∏ p ∈ Bset n (n / t), ((cost t p : ℚ) + lam (n / t) p)) := by
  have hn0 : n ≠ 0 := by omega
  have hP0 : (primorial n : ℚ) ≠ 0 := by exact_mod_cast (primorial_pos n).ne'
  unfold bsite
  rw [show (∑ d ∈ (n * primorial n).divisors,
      ((cyclotomic d ℚ).coeff n + (cyclotomic (d * q) ℚ).coeff n) / (2 * (d : ℚ)))
      = ∑ d ∈ (n * primorial n).divisors, fb n q d from rfl, sum_regroup hn hq hnq,
    sum_congr rfl fun x hx => fb_term hn hq hnq hx]
  unfold Dset
  rw [sum_filter, sum_product, mul_sum, mul_sum]
  refine sum_congr rfl fun t ht => ?_
  have htn := Nat.dvd_of_mem_divisors ht
  have ht0' : t ≠ 0 := fun h => hn0 (Nat.eq_zero_of_zero_dvd (h ▸ htn))
  have ht0 : (t : ℚ) ≠ 0 := by exact_mod_cast ht0'
  rw [← sum_P_eq n t (n / t), mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun S hS => ?_
  rw [weight_eq htn hn0 (mem_powerset.1 hS)]
  have hSp : ∀ p ∈ S, p.Prime := fun p hp => Pset_prime (mem_powerset.1 hS hp)
  have hpr : (pr S : ℚ) ≠ 0 := by exact_mod_cast (pr_pos hSp).ne'
  split_ifs
  · unfold cS; push_cast; field_simp
  · simp

end Formula

end MolRed
