import Mathlib

/- MeanBase.lean -/

/-! Finite mean and paired products for the two unboundedness questions.
M and b are taken from the A086811-C2 statement by Sudharsan Rajendiran.
The proof through twice_b is from the checked A086811-C2 proof by jorisesch,
with assistance from OpenAI Codex (GPT-6) and ChatGPT.
We include only definitions from the original statement. -/

namespace OMA.S_oeis_a086811_c2

/-- `M_n = n * Prod_{p prime, p <= n} p`. -/
def M (n : ℕ) : ℕ := n * primorial n

/-- The explicit formula for A086811(n), `n >= 2`, using the prime `q > n`:
`M_n * Sum_{d | M_n} (a_d(n) + a_{d q}(n)) / (2 d)`. -/
noncomputable def b (n q : ℕ) : ℚ :=
  (M n : ℚ) * ∑ d ∈ (M n).divisors,
    ((Polynomial.cyclotomic d ℚ).coeff n + (Polynomial.cyclotomic (d * q) ℚ).coeff n) /
      (2 * (d : ℚ))

end OMA.S_oeis_a086811_c2

namespace Moeller
open Finset

/-! Reindex the divisors by their prime support and the remaining multiplicities. -/

lemma split_primes {n t : ℕ} {s : Finset ℕ}
    (ht : t ≠ 0) (hs : s ⊆ Nat.primesLE n) (h : t.primeFactors ⊆ s) :
    ((∏ p ∈ s, p) * t).primeFactors = s := by
  have hp : ∀ p ∈ s, Nat.Prime p := fun _ hm => Nat.prime_of_mem_primesLE (hs hm)
  have hpos : 0 < ∏ p ∈ s, p := prod_pos fun p hm => (hp p hm).pos
  rw [Nat.primeFactors_mul hpos.ne' ht, Nat.primeFactors_prod hp, union_eq_left.mpr h]

lemma split_divides {n d t : ℕ} (hd : d ∈ (n * primorial n).divisors)
    (he : (∏ p ∈ d.primeFactors, p) * t = d) (hs : d.primeFactors ⊆ Nat.primesLE n) :
    t ∣ n := by
  have hpos := Nat.pos_of_mem_divisors hd
  have htd : t ∣ d := ⟨_, (mul_comm _ t ▸ he).symm⟩
  have hcop : t.Coprime (∏ p ∈ Nat.primesLE n \ d.primeFactors, p) := by
    rw [Nat.coprime_prod_right_iff]
    intro p hp
    obtain ⟨hp, hnd⟩ := mem_sdiff.mp hp
    have hpr := Nat.prime_of_mem_primesLE hp
    exact (hpr.coprime_iff_not_dvd.mpr fun hpt =>
      hnd (hpr.mem_primeFactors (hpt.trans htd) hpos.ne')).symm
  have hr : 0 < ∏ p ∈ d.primeFactors, p :=
    prod_pos fun _ hm => (Nat.prime_of_mem_primeFactors hm).pos
  apply hcop.dvd_of_dvd_mul_right
  apply (mul_dvd_mul_iff_right hr.ne').mp
  rw [mul_comm t, he, mul_assoc, prod_sdiff hs]
  exact Nat.dvd_of_mem_divisors hd

lemma split_exists {n d : ℕ} (hn : 0 < n) (hd : d ∈ (n * primorial n).divisors) :
    ∃ t ∈ n.divisors, ∃ s ∈ (Nat.primesLE n).powerset,
      t.primeFactors ⊆ s ∧ (∏ p ∈ s, p) * t = d := by
  have hnd : n.primeFactors ⊆ Nat.primesLE n := by
    intro p hp
    exact Nat.mem_primesLE.mpr
      ⟨Nat.le_of_dvd hn (Nat.dvd_of_mem_primeFactors hp), Nat.prime_of_mem_primeFactors hp⟩
  have hs := Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) (Nat.ne_zero_of_mem_divisors hd)
  rw [Nat.primeFactors_mul hn.ne' (primorial_ne_zero n), primeFactors_primorial,
    union_eq_right.mpr hnd] at hs
  obtain ⟨t, ht⟩ := Nat.prod_primeFactors_dvd d
  have htd : t ∣ d := ⟨_, ht.trans (mul_comm _ t)⟩
  exact ⟨t, Nat.mem_divisors.mpr ⟨split_divides hd ht.symm hs, hn.ne'⟩,
    d.primeFactors, mem_powerset.mpr hs,
    Nat.primeFactors_mono htd (Nat.pos_of_mem_divisors hd).ne', ht.symm⟩

lemma split_sum (n : ℕ) (hn : 0 < n) (f : ℕ → ℚ) :
    (∑ d ∈ (n * primorial n).divisors, f d) =
      ∑ t ∈ n.divisors, ∑ s ∈ (Nat.primesLE n).powerset with t.primeFactors ⊆ s,
        f ((∏ p ∈ s, p) * t) := by
  rw [sum_sigma' (σ := fun _ : ℕ => Finset ℕ)]
  symm
  refine sum_bij (fun a _ => (∏ p ∈ a.2, p) * a.1) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨t,s⟩ ha
    simp only [mem_sigma, mem_filter, mem_powerset] at ha
    apply Nat.mem_divisors.mpr
    refine ⟨?_, mul_ne_zero hn.ne' (primorial_ne_zero n)⟩
    rw [mul_comm n]
    exact Nat.mul_dvd_mul (prod_dvd_prod_of_subset _ _ _ ha.2.1)
      (Nat.dvd_of_mem_divisors ha.1)
  · rintro ⟨t,s⟩ ha ⟨u,r⟩ hb he
    simp only [mem_sigma, mem_filter, mem_powerset] at ha hb
    have heq := congrArg Nat.primeFactors he
    rw [split_primes (Nat.pos_of_mem_divisors ha.1).ne' ha.2.1 ha.2.2,
      split_primes (Nat.pos_of_mem_divisors hb.1).ne' hb.2.1 hb.2.2] at heq
    subst r
    have hp : 0 < ∏ p ∈ s, p :=
      prod_pos fun _ hm => (Nat.prime_of_mem_primesLE (ha.2.1 hm)).pos
    have htu : t = u := Nat.eq_of_mul_eq_mul_left hp he
    subst u
    rfl
  · intro d hd
    obtain ⟨t, ht, s, hs, hts, he⟩ := split_exists hn hd
    exact ⟨⟨t,s⟩, mem_sigma.mpr ⟨ht, mem_filter.mpr ⟨hs, hts⟩⟩, he⟩

end Moeller

namespace Moeller
open Finset Polynomial

lemma lift_cyclotomic {t D : ℕ} (hpos : 0 < t) (hD : ∀ p ∈ t.primeFactors, p ∣ D) :
    cyclotomic (D * t) ℚ = expand ℚ t (cyclotomic D ℚ) := by
  induction t using induction_on_primes with
  | zero => exact (Nat.lt_irrefl _ hpos).elim
  | one => simp
  | prime_mul p a hp ih =>
    have hpD := hD p (Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_right p a, hpos.ne'⟩)
    have ha : 0 < a := Nat.pos_of_mul_pos_left hpos
    have haD : ∀ r ∈ a.primeFactors, r ∣ D := fun r hr =>
      hD r (Nat.primeFactors_mono (dvd_mul_left a p) hpos.ne' hr)
    rw [Polynomial.expand_mul, ← ih ha haD,
      cyclotomic_expand_eq_cyclotomic hp (dvd_mul_of_dvd_left hpD a),
      Nat.mul_right_comm D a p, Nat.mul_assoc]

lemma lift_coeff {n t D : ℕ} (ht : t ∣ n) (hpos : 0 < t) (hD : ∀ p ∈ t.primeFactors, p ∣ D) :
    (cyclotomic (D * t) ℚ).coeff n = (cyclotomic D ℚ).coeff (n / t) := by
  rw [lift_cyclotomic hpos hD, coeff_expand hpos, if_pos ht]

lemma lift_coeff_q {n t D q : ℕ} (ht : t ∣ n) (hpos : 0 < t) (hD : ∀ p ∈ t.primeFactors, p ∣ D) :
    (cyclotomic (D * t * q) ℚ).coeff n = (cyclotomic (D * q) ℚ).coeff (n / t) := by
  rw [Nat.mul_right_comm D t q]
  exact lift_coeff ht hpos (fun p hp => dvd_mul_of_dvd_left (hD p hp) q)

end Moeller

namespace Moeller
open Finset PowerSeries
open Polynomial (cyclotomic)
noncomputable section

def normPhi (d : ℕ) : PowerSeries ℚ :=
  if d = 1 then 1 - X else ↑(cyclotomic d ℚ)

lemma norm_zero (d : ℕ) : constantCoeff (normPhi d) = 1 := by
  unfold normPhi
  split
  · simp
  · rename_i h
    by_cases hd : d = 0
    · simp [hd]
    rw [← coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
      Polynomial.cyclotomic_coeff_zero ℚ (by omega)]

def phi (d : ℕ) : (PowerSeries ℚ)ˣ :=
  (isUnit_iff_constantCoeff.mpr (show IsUnit (constantCoeff (normPhi d)) by
    rw [norm_zero]; exact isUnit_one)).unit

lemma val_phi (d : ℕ) : (phi d).val = normPhi d := by
  exact IsUnit.unit_spec _

def up (p : ℕ) (hp : p ≠ 0) : (PowerSeries ℚ)ˣ →* (PowerSeries ℚ)ˣ :=
  Units.map (expand (R := ℚ) p hp).toMonoidHom

lemma up_val (p : ℕ) (hp : p ≠ 0) (f : (PowerSeries ℚ)ˣ) :
    (up p hp f).val = expand p hp f.val := by
  rfl

lemma expand_poly (p : ℕ) (hp : p ≠ 0) (f : Polynomial ℚ) :
    expand p hp (f : PowerSeries ℚ) = ↑(Polynomial.expand ℚ p f) := by
  ext n
  rw [coeff_expand, Polynomial.coeff_coe, Polynomial.coeff_coe,
    Polynomial.coeff_expand (Nat.pos_of_ne_zero hp)]

lemma phi_step {d p : ℕ} (hp : p.Prime) (h : ¬p ∣ d) :
    phi (d*p) = up p hp.ne_zero (phi d) / phi d := by
  rw [eq_div_iff_mul_eq']
  apply Units.ext
  rw [Units.val_mul, up_val, val_phi, val_phi]
  have hdp : d * p ≠ 1 := fun hh => hp.not_dvd_one
    (hh ▸ dvd_mul_left p d : p ∣ 1)
  have he := expand_poly p hp.ne_zero (cyclotomic d ℚ)
  rw [Polynomial.cyclotomic_expand_eq_cyclotomic_mul hp h, Polynomial.coe_mul] at he
  unfold normPhi
  rw [if_neg hdp]
  split
  · rename_i hd
    subst d
    rw [Polynomial.cyclotomic_one, Polynomial.coe_sub, Polynomial.coe_X,
      Polynomial.coe_one] at he
    rw [← neg_sub X 1, map_neg, he, mul_neg]
  · exact he.symm

def binomialUnit (k : ℕ) : (PowerSeries ℚ)ˣ :=
  if h : k = 0 then 1 else up k h (phi 1)

lemma binomial_val {k : ℕ} (hk : k ≠ 0) :
    (binomialUnit k).val = 1 - X ^ k := by
  rw [binomialUnit, dif_neg hk, up_val, val_phi, normPhi, if_pos rfl, map_sub,
    map_one, expand_X]

lemma binomial_step {p k : ℕ} (hp : p ≠ 0) (hk : k ≠ 0) :
    binomialUnit (p*k) = up p hp (binomialUnit k) := by
  apply Units.ext
  rw [binomial_val (mul_ne_zero hp hk), up_val, binomial_val hk, map_sub,
    map_one, map_pow, expand_X, pow_mul]

/-- The signed product over subsets of s. Its inverse accounts for the other orientation. -/
def F (s : Finset ℕ) : (PowerSeries ℚ)ˣ :=
  ∏ u ∈ s.powerset, binomialUnit (∏ p ∈ u, p) ^ ((-1 : ℤ) ^ u.card)

lemma F_step {s : Finset ℕ} {p : ℕ} (hs : ∀ a ∈ s, Nat.Prime a)
    (hp : p.Prime) (h : p ∉ s) :
    F (insert p s) = F s / up p hp.ne_zero (F s) := by
  unfold F
  rw [prod_powerset_insert h, div_eq_mul_inv, map_prod, ← prod_inv_distrib]
  congr 1
  apply prod_congr rfl
  intro u hu
  have hu' := mem_powerset.mp hu
  have hpu := notMem_mono hu' h
  have hv : 0 < ∏ a ∈ u, a := prod_pos fun a ha => (hs a (hu' ha)).pos
  rw [prod_insert hpu, card_insert_of_notMem hpu, binomial_step hp.ne_zero hv.ne',
    map_zpow, pow_succ, mul_neg_one, zpow_neg]

lemma outside {s : Finset ℕ} {p : ℕ} (hs : ∀ a ∈ s, Nat.Prime a)
    (hp : p.Prime) (h : p ∉ s) : ¬p ∣ ∏ a ∈ s, a := by
  have hpos : 0 < ∏ a ∈ s, a := prod_pos fun a ha => (hs a ha).pos
  intro hd
  exact h (Nat.primeFactors_prod hs ▸ hp.mem_primeFactors hd hpos.ne')

lemma orientation (s : Finset ℕ) (hs : ∀ a ∈ s, Nat.Prime a) :
    phi (∏ a ∈ s, a) = F s ∨ phi (∏ a ∈ s, a) = (F s)⁻¹ := by
  induction s using Finset.induction_on with
  | empty =>
    left
    apply Units.ext
    simp [F, binomialUnit, up_val, val_phi]
  | @insert p s h ih =>
    have hp := hs p (mem_insert_self _ _)
    have hs' : ∀ a ∈ s, Nat.Prime a := fun a ha => hs a (mem_insert_of_mem ha)
    rw [prod_insert h, mul_comm p, phi_step hp (outside hs' hp h), F_step hs' hp h]
    rcases ih hs' with hd | hd
    · right
      rw [hd, inv_div]
    · left
      rw [hd, map_inv, inv_div_inv]

lemma low_mul {j p : ℕ} (hp : p ≠ 0) (hj : j < p) (f g : PowerSeries ℚ)
    (hf : constantCoeff f = 1) :
    coeff j (expand p hp f * g) = coeff j g := by
  rw [coeff_mul, sum_eq_single_of_mem (0, j) (by simp)]
  · simp [coeff_zero_eq_constantCoeff_apply, hf]
  intro a ha hne
  obtain ⟨u,v⟩ := a
  have huv := mem_antidiagonal.mp ha
  change u + v = j at huv
  have hu : u ≠ 0 := by
    intro h
    exact hne (Prod.ext h (show v = j by omega))
  have hnd : ¬ p ∣ u := fun h => (show u < p by omega).not_ge
    (Nat.le_of_dvd (Nat.pos_of_ne_zero hu) h)
  simp [coeff_expand, hnd]

lemma low_partner {j d q : ℕ} (hq : q.Prime) (hj : j < q) (hd : ¬ q ∣ d) :
    (cyclotomic (d*q) ℚ).coeff j = coeff j ((phi d)⁻¹).val := by
  have hne : d*q ≠ 1 := fun h => hq.not_dvd_one (h ▸ dvd_mul_left q d : q ∣ 1)
  have hval : (phi (d*q)).val = ↑(cyclotomic (d*q) ℚ) := by
    rw [val_phi, normPhi, if_neg hne]
  rw [← Polynomial.coeff_coe, ← hval, phi_step hq hd, div_eq_mul_inv, Units.val_mul,
    up_val, val_phi, low_mul _ hj _ _ (norm_zero d)]

lemma paired {j q : ℕ} {s : Finset ℕ} (hs : ∀ a ∈ s, Nat.Prime a)
    (hq : q.Prime) (hnq : q ∉ s) (hj : j < q)
    (he : (∏ a ∈ s, a) = 1 → 2 ≤ j) :
    (cyclotomic (∏ a ∈ s, a) ℚ).coeff j +
    (cyclotomic ((∏ a ∈ s, a)*q) ℚ).coeff j =
    coeff j (F s).val + coeff j ((F s)⁻¹).val := by
  let d := ∏ a ∈ s, a
  have hc : (cyclotomic d ℚ).coeff j = coeff j (phi d).val := by
    rw [val_phi, normPhi]
    split
    · rename_i h
      have := he h
      rw [h, Polynomial.cyclotomic_one]
      simp [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_one,
        coeff_X, coeff_one, show 1 ≠ j by omega, show j ≠ 1 by omega, show j ≠ 0 by omega]
    · exact (Polynomial.coeff_coe _ _).symm
  rw [low_partner hq hj (outside hs hq hnq), hc]
  rcases orientation s hs with ho | ho
  · rw [show phi d = F s from ho]
  · rw [show phi d = (F s)⁻¹ from ho, inv_inv, add_comm]

end
end Moeller

namespace Moeller
open Finset PowerSeries
open Polynomial (cyclotomic)
open OMA.S_oeis_a086811_c2
noncomputable section

def row (j : ℕ) (s : Finset ℕ) : ℚ :=
  coeff j (F s).val + coeff j ((F s)⁻¹).val

def weight (n t : ℕ) (s : Finset ℕ) : ℕ :=
  (n / t) * ∏ p ∈ Nat.primesLE n \ s, p

/-- Twice the scaled mean at n, with no dependence on an auxiliary prime. -/
def total (n : ℕ) : ℚ :=
  ∑ t ∈ n.divisors, ∑ s ∈ (Nat.primesLE n).powerset with t.primeFactors ⊆ s,
    (weight n t s : ℚ) * row (n / t) s

/-! Exact averaging of the primes whose products exceed the target degree. -/

def cut (L : ℕ) := Ideal.Quotient.mk (Ideal.span {(X : PowerSeries ℚ) ^ (L + 1)})

def reduceUnit (L : ℕ) := Units.map (cut L).toMonoidHom

def shift (p : ℕ) : (PowerSeries ℚ)ˣ →* (PowerSeries ℚ)ˣ :=
  if h : p = 0 then 1 else up p h

lemma coeff_cut {L : ℕ} {a b : PowerSeries ℚ} (h : cut L a = cut L b) :
    coeff L a = coeff L b := by
  unfold cut at h
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, X_pow_dvd_iff] at h
  simpa [sub_eq_zero] using h L L.lt_succ_self

lemma F_const {s : Finset ℕ} (hs : ∀ a ∈ s, Nat.Prime a) :
    constantCoeff (F s).val = 1 := by
  rcases orientation s hs with ho | ho
  · rw [← ho, val_phi, norm_zero]
  · have h1 := congrArg (constantCoeff (R := ℚ)) (F s).val_inv
    rw [map_mul, map_one, ← show ((F s)⁻¹).val = (F s).inv from rfl,
      ← ho, val_phi, norm_zero, mul_one] at h1
    exact h1

lemma high_shift {L p : ℕ} (hp : L < p) {s : Finset ℕ} (hs : ∀ a ∈ s, Nat.Prime a) :
    reduceUnit L (shift p (F s)) = 1 := by
  have h0 : p ≠ 0 := by omega
  apply Units.ext
  change cut L (shift p (F s)).val = 1
  rw [shift, dif_neg h0, up_val, ← map_one (cut L)]
  unfold cut
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, X_pow_dvd_iff]
  intro i hi
  rw [map_sub, sub_eq_zero, coeff_expand, coeff_one]
  by_cases hi' : i = 0
  · simp [hi', coeff_zero_eq_constantCoeff_apply, F_const hs]
  · rw [if_neg (show ¬ p ∣ i from fun h => (show i < p by omega).not_ge
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hi') h)), if_neg hi']

lemma shift_twice {p q : ℕ} (hp : p ≠ 0) (hq : q ≠ 0) (u : (PowerSeries ℚ)ˣ) :
    shift p (shift q u) = shift (p*q) u := by
  apply Units.ext
  simp only [shift, dif_neg hp, dif_neg hq, dif_neg (mul_ne_zero hp hq),
    up_val]
  exact (PowerSeries.expand_mul p hp q hq u.val).symm

lemma add_prime {p : ℕ} {s : Finset ℕ} (hp : p.Prime) (h : p ∉ s)
    (hs : ∀ a ∈ s, Nat.Prime a) :
    F (insert p s) = F s / shift p (F s) := by
  rw [shift, dif_neg hp.ne_zero, F_step hs hp h]

lemma isolated {p L : ℕ} {s t : Finset ℕ} (hp : p.Prime)
    (hs : ∀ a ∈ s, Nat.Prime a) (ht : ∀ a ∈ t, Nat.Prime a)
    (h : ∀ a ∈ t, L < p*a) (hd : Disjoint t s) :
    reduceUnit L (shift p (F (t ∪ s))) = reduceUnit L (shift p (F s)) := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hap := ht a (mem_insert_self _ _)
    have ht' : ∀ b ∈ t, Nat.Prime b := fun b hb => ht b (mem_insert_of_mem hb)
    have hd' := disjoint_insert_left.mp hd
    have hts : ∀ b ∈ t ∪ s, Nat.Prime b :=
      fun b hb => (mem_union.mp hb).elim (ht' b) (hs b)
    have hna : a ∉ t ∪ s := fun hm => (mem_union.mp hm).elim ha hd'.1
    rw [insert_union, add_prime hap hna hts, map_div, map_div,
      shift_twice hp.ne_zero hap.ne_zero, high_shift (h a (mem_insert_self _ _)) hts,
      div_one, ih ht' (fun b hb => h b (mem_insert_of_mem hb)) hd'.2]

lemma large_product {L : ℕ} {s t : Finset ℕ} (hs : ∀ a ∈ s, Nat.Prime a)
    (ht : ∀ a ∈ t, Nat.Prime a) (hd : Disjoint t s)
    (h : ∀ a ∈ t, ∀ b ∈ t, a ≠ b → L < a*b) :
    reduceUnit L (F (t ∪ s)) =
      reduceUnit L (F s * ∏ p ∈ t, (shift p (F s))⁻¹) := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hap := ht a (mem_insert_self _ _)
    have ht' : ∀ b ∈ t, Nat.Prime b := fun b hb => ht b (mem_insert_of_mem hb)
    have hd' := disjoint_insert_left.mp hd
    have hts : ∀ b ∈ t ∪ s, Nat.Prime b :=
      fun b hb => (mem_union.mp hb).elim (ht' b) (hs b)
    have hna : a ∉ t ∪ s := fun hm => (mem_union.mp hm).elim ha hd'.1
    have hab : ∀ b ∈ t, L < a*b := fun b hb =>
      h a (mem_insert_self _ _) b (mem_insert_of_mem hb) (fun he => ha (he ▸ hb))
    have ih' := ih ht' hd'.2
      (fun b hb c hc => h b (mem_insert_of_mem hb) c (mem_insert_of_mem hc))
    rw [insert_union, add_prime hap hna hts, map_div, ih', isolated hap hs ht' hab hd'.2,
      prod_insert ha, mul_left_comm, mul_comm ((shift a) (F s))⁻¹, map_mul (reduceUnit L) _ ((shift a (F s))⁻¹),
      map_inv,
      div_eq_mul_inv]

lemma signed_product {L : ℕ} {s t : Finset ℕ} (hs : ∀ a ∈ s, Nat.Prime a)
    (ht : ∀ a ∈ t, Nat.Prime a) (hd : Disjoint t s)
    (h : ∀ a ∈ t, ∀ b ∈ t, a ≠ b → L < a*b) (z : ℤ) :
    cut L (F (t ∪ s) ^ z).val =
    cut L ((F s ^ z).val * ∏ p ∈ t, (shift p (F s) ^ (-z)).val) := by
  have hh := congrArg (fun v => v ^ z) (large_product hs ht hd h)
  simp only [← map_zpow (reduceUnit L), mul_zpow, ← prod_zpow, inv_zpow, ← zpow_neg] at hh
  have eqv := congrArg Units.val hh
  change cut L (F (t ∪ s) ^ z).val =
    cut L ((F s ^ z) * ∏ p ∈ t, (shift p (F s)) ^ (-z)).val at eqv
  rw [Units.val_mul, Units.coe_prod] at eqv
  exact eqv

theorem grouped {L : ℕ} {s u : Finset ℕ} (hs : ∀ a ∈ s, Nat.Prime a)
    (hu : ∀ a ∈ u, Nat.Prime a) (hd : Disjoint u s)
    (h : ∀ a ∈ u, ∀ b ∈ u, a ≠ b → L < a*b) (z : ℤ) (skipCost : ℕ → ℕ) :
    coeff L ((F s ^ z).val *
      ∏ p ∈ u, ((shift p (F s) ^ (-z)).val + (skipCost p : PowerSeries ℚ))) =
    coeff L (∑ t ∈ u.powerset, (F (t ∪ s) ^ z).val *
      ∏ p ∈ u \ t, (skipCost p : PowerSeries ℚ)) := by
  apply coeff_cut
  rw [prod_add, mul_sum, map_sum, map_sum]
  apply sum_congr rfl
  intro t ht
  have hsub := mem_powerset.mp ht
  have hd' := Disjoint.mono_left hsub hd
  have ht' : ∀ p ∈ t, Nat.Prime p := fun p hp => hu p (hsub hp)
  have he := signed_product hs ht' hd'
    (fun a ha b hb => h a (hsub ha) b (hsub hb)) z
  rw [← mul_assoc, map_mul, map_mul (cut L) (F (t ∪ s) ^ z).val, he]

lemma weight_mul {n t : ℕ} {s : Finset ℕ} (ht : t ∣ n) (hs : s ⊆ Nat.primesLE n) :
    weight n t s * ((∏ a ∈ s, a) * t) = M n := by
  unfold weight M
  rw [← mul_assoc, mul_assoc (n/t), prod_sdiff hs, mul_right_comm, Nat.div_mul_cancel ht]
  rfl

lemma pair_lift {n t q : ℕ} {s : Finset ℕ}
    (hn : 2 ≤ n) (hq : q.Prime) (h : n < q)
    (ht : t ∈ n.divisors) (hs : s ⊆ Nat.primesLE n) (hs' : t.primeFactors ⊆ s) :
    (cyclotomic ((∏ p ∈ s, p)*t) ℚ).coeff n +
    (cyclotomic ((∏ p ∈ s, p)*t*q) ℚ).coeff n = row (n / t) s := by
  have hp : ∀ a ∈ s, Nat.Prime a := fun _ ha => Nat.prime_of_mem_primesLE (hs ha)
  have hq' : q ∉ s := fun ha => h.not_ge (Nat.le_of_mem_primesLE (hs ha))
  have ht' := Nat.pos_of_mem_divisors ht
  have hd := Nat.dvd_of_mem_divisors ht
  have hD : ∀ p ∈ t.primeFactors, p ∣ ∏ a ∈ s, a :=
    fun p ha => Finset.dvd_prod_of_mem (fun i => i) (hs' ha)
  rw [lift_coeff hd ht' hD, lift_coeff_q hd ht' hD]
  apply paired hp hq hq' (lt_of_le_of_lt (Nat.div_le_self _ _) h)
  intro he
  have hsmall : t ≤ 1 := by
    by_contra! hl
    obtain ⟨p, hpt⟩ := Nat.nonempty_primeFactors.mpr hl
    exact (Nat.prime_of_mem_primeFactors hpt).not_dvd_one (he ▸ hD p hpt)
  rw [show t = 1 by omega, Nat.div_one]
  exact hn

lemma weighted {m d w : ℕ} (a : ℚ) (hm : w*d = m) (hd : 0 < d) :
    2 * (m : ℚ) * (a / (2 * (d : ℚ))) = (w : ℚ) * a := by
  subst m
  have h : 2 * (d : ℚ) ≠ 0 := by positivity
  rw [Nat.cast_mul, show 2 * ((w : ℚ) * d) = w * (2 * (d : ℚ)) by ring,
    mul_assoc, mul_div_cancel₀ a h]

theorem twice_b {n q : ℕ} (hn : 2 ≤ n) (hq : q.Prime) (h : n < q) :
    2 * b n q = total n := by
  rw [b, ← mul_assoc, M, split_sum n (by omega), total, mul_sum]
  apply sum_congr rfl
  intro t ht
  rw [mul_sum]
  apply sum_congr rfl
  intro s hmem
  obtain ⟨hs, hs'⟩ := mem_filter.mp hmem
  have hsub := mem_powerset.mp hs
  have hp : 0 < ∏ p ∈ s, p :=
    prod_pos fun _ ha => (Nat.prime_of_mem_primesLE (hsub ha)).pos
  rw [pair_lift hn hq h ht hsub hs']
  exact weighted _ (weight_mul (Nat.dvd_of_mem_divisors ht) hsub)
    (Nat.mul_pos hp (Nat.pos_of_mem_divisors ht))

end
end Moeller

namespace MeanGrowth
open Finset
noncomputable section

def value (s : Finset ℕ) (r : ℝ) : ℝ :=
  ∏ u ∈ s.powerset, (1 - r ^ (∏ p ∈ u, p)) ^ ((-1 : ℤ)^u.card)

def pair (s : Finset ℕ) (r : ℝ) : ℝ := value s r + (value s r)⁻¹ - 2

def coeffPair (s : Finset ℕ) (i : ℕ) : ℝ :=
  if i = 0 then 0 else (Moeller.row i s : ℝ)

def denominator (N : ℕ) : ℝ := ∏ p ∈ Nat.primesLE N, ((p : ℝ) + 1)

def e (n : ℕ) : ℝ := (Moeller.total n : ℝ) / (2 * (n : ℝ) * denominator n)

def prob (N : ℕ) (s : Finset ℕ) : ℝ :=
  (∏ p ∈ Nat.primesLE N \ s, (p : ℝ)) / denominator N

def wt (N t : ℕ) (s : Finset ℕ) : ℝ :=
  if t.primeFactors ⊆ s then prob N s / (2 * (t : ℝ)) else 0

def sectionCoeff (N n : ℕ) : ℝ :=
  ∑ t ∈ Icc 1 N, ∑ s ∈ (Nat.primesLE N).powerset,
    wt N t s * (if t ∣ n then coeffPair s (n / t) else 0)

def H (N : ℕ) (r : ℝ) : ℝ :=
  ∑ t ∈ Icc 1 N, ∑ s ∈ (Nat.primesLE N).powerset, wt N t s * pair s (r ^ t)

end
end MeanGrowth

/- Dense.lean -/

/-! Arbitrarily many preferred primes on a logarithmic scale. -/
namespace MeanGrowth
open Finset Real ArithmeticFunction.vonMangoldt

private abbrev ap3 (p : ℕ) : Prop := p.Prime ∧ (p : ZMod 8) = 3

private instance : DecidablePred ap3 := fun p =>
  inferInstanceAs (Decidable (p.Prime ∧ (p : ZMod 8) = 3))

private lemma rank_injective :
    Function.Injective (fun p : Subtype ap3 => Nat.count ap3 p.val) := by
  intro p q heq
  exact Subtype.ext (Nat.count_injective (p := ap3) p.property q.property heq)

private lemma rank_bound {C x : ℝ} {j : ℕ} (hc : 0 < C) (hx : 0 < x)
    (hj : (j:ℝ) ≤ C * log x) :
    log x / x ≤ 2 * exp ((j:ℝ) * (-(1/(2*C)))) := by
  rw [div_le_iff₀ hx]
  calc
    log x ≤ 2 * exp (log x / 2) := by linarith [add_one_le_exp (log x / 2)]
    _ ≤ 2 * exp ((j:ℝ) * (-(1/(2*C))) + log x) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.exp_monotone
      field_simp
      linarith
    _ = _ := by rw [exp_add, exp_log hx, mul_assoc]

private lemma rank_summable {C : ℝ} (hc : 0 < C)
    (h : ∀ p : ℕ, ap3 p → (Nat.count ap3 p : ℝ) ≤ C * log p) :
    Summable (fun n : ℕ ↦ (if n.Prime then residueClass (3 : ZMod 8) n else 0) / n) := by
  let f := fun n : ℕ ↦ (if n.Prime then residueClass (3 : ZMod 8) n else 0) / n
  have hs : Function.support f = {p | ap3 p} := support_residueClass_prime_div _
  have hgeom := Real.summable_exp_nat_mul_iff.mpr (show -(1/(2*C)) < 0 by
    exact neg_neg_of_pos (by positivity))
  have hu := (hgeom.comp_injective rank_injective).mul_left (2:ℝ)
  have hd : Summable fun p : Subtype ap3 ↦ f p.val := by
    refine Summable.of_nonneg_of_le ?_ ?_ hu
    · intro p
      simpa only [f, p.property.1, if_true] using
        div_nonneg (residueClass_nonneg (3 : ZMod 8) p.val) (Nat.cast_nonneg _)
    · intro p
      simp only [f, p.property.1, if_true]
      refine (div_le_div_of_nonneg_right (residueClass_le _ _) (Nat.cast_nonneg _)).trans ?_
      rw [ArithmeticFunction.vonMangoldt_apply_prime p.property.1]
      exact rank_bound hc (by exact_mod_cast p.property.1.pos) (h p.val p.property)
  have hi := (summable_subtype_iff_indicator (s := {p | ap3 p}) (f := f)).mp hd
  rwa [Set.indicator_eq_self.mpr hs.subset] at hi

theorem many_preferred (C : ℝ) (hc : 0 < C) :
    ∃ (R : ℕ) (s : Finset ℕ), 2 ≤ R ∧
      (∀ p ∈ s, p.Prime ∧ p ≤ R ∧ ZMod.χ₈ p = -1) ∧ C * Real.log R < (s.card : ℝ) := by
  have hunit : IsUnit (3 : ZMod 8) := by
    simpa using (ZMod.isUnit_iff_coprime 3 8).mpr (by decide)
  by_contra h
  apply not_summable_residueClass_prime_div hunit
  apply rank_summable hc
  intro p hp
  rw [Nat.count_eq_card_filter_range]
  apply le_of_not_gt
  intro hgt
  refine h ⟨p, (range p).filter ap3, hp.1.two_le, ?_, hgt⟩
  intro q hq
  obtain ⟨hlt,hprime,heq⟩ := mem_filter.mp hq
  exact ⟨hprime, (mem_range.mp hlt).le, by rw [heq]; decide⟩

end MeanGrowth

#print axioms MeanGrowth.many_preferred

/- PairSeries.lean -/

/-!
# Real evaluation and a uniform absolute bound for the two oriented series

By @jorisesch with assistance from OpenAI Codex (GPT-6).
-/

namespace MeanGrowth
open Finset PowerSeries
noncomputable section

private def estimates (f : ℕ → ℝ) (v b : ℝ) : Prop :=
  HasSum f v ∧ (∑' i, |f i|) ≤ b

private def powerTerm (r : ℝ) (f : PowerSeries ℚ) (i : ℕ) : ℝ :=
  ((coeff i f : ℚ) : ℝ) * r ^ i

private lemma est_single (d : ℕ) (a : ℝ) :
    estimates (fun i => if i = d then a else 0) a |a| := by
  refine ⟨hasSum_ite_eq d a, ?_⟩
  simp [apply_ite abs]

private lemma est_add {f g : ℕ → ℝ} {v w a b : ℝ}
    (hf : estimates f v a) (hg : estimates g w b) :
    estimates (fun i => f i + g i) (v + w) (a + b) := by
  refine ⟨hf.1.add hg.1, ?_⟩
  have ha := hf.1.summable.abs
  have hb := hg.1.summable.abs
  refine ((hf.1.add hg.1).summable.abs.tsum_le_tsum (fun i => abs_add_le _ _)
    (ha.add hb)).trans ?_
  rw [ha.tsum_add hb]
  exact add_le_add hf.2 hg.2

private lemma est_sub {f g : ℕ → ℝ} {v w a b : ℝ}
    (hf : estimates f v a) (hg : estimates g w b) :
    estimates (fun i => f i - g i) (v - w) (a + b) := by
  refine ⟨hf.1.sub hg.1, ?_⟩
  have ha := hf.1.summable.abs
  have hb := hg.1.summable.abs
  refine ((hf.1.sub hg.1).summable.abs.tsum_le_tsum (fun i => abs_sub _ _)
    (ha.add hb)).trans ?_
  rw [ha.tsum_add hb]
  exact add_le_add hf.2 hg.2

private lemma est_mul {f g : ℕ → ℝ} {v w a b : ℝ}
    (hf : estimates f v a) (hg : estimates g w b) :
    estimates (fun n => ∑ ij ∈ antidiagonal n, f ij.1 * g ij.2) (v * w) (a * b) := by
  have ha := hf.1.summable
  have hb := hg.1.summable
  have hc := summable_sum_mul_antidiagonal_of_summable_norm' ha.norm ha hb.norm hb
  refine ⟨hc.hasSum_iff.mpr ?_, ?_⟩
  · rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ha.norm hb.norm,
      hf.1.tsum_eq, hg.1.tsum_eq]
  have hp := summable_sum_mul_antidiagonal_of_summable_norm'
    ha.abs.norm ha.abs hb.abs.norm hb.abs
  refine (hc.abs.tsum_le_tsum (fun n => ?_) hp).trans ?_
  · simpa only [abs_mul] using
      (abs_sum_le_sum_abs (fun ij : ℕ × ℕ => f ij.1 * g ij.2) (antidiagonal n))
  rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ha.abs.norm hb.abs.norm]
  exact mul_le_mul hf.2 hg.2 (tsum_nonneg fun _ => abs_nonneg _)
    ((tsum_nonneg fun _ => abs_nonneg _).trans hf.2)

private lemma powerTerm_mul (f g : PowerSeries ℚ) (r : ℝ) :
    powerTerm r (f * g) = fun n => ∑ ij ∈ antidiagonal n, powerTerm r f ij.1 * powerTerm r g ij.2 := by
  funext n
  simp only [powerTerm, coeff_mul, Rat.cast_sum, sum_mul, Rat.cast_mul]
  apply sum_congr rfl
  intro ij hij
  rw [← mem_antidiagonal.mp hij, pow_add]
  ring

private lemma est_one (r : ℝ) : estimates (powerTerm r 1) 1 1 := by
  have h : powerTerm r 1 = fun i => if i = 0 then 1 else 0 := by
    funext i
    by_cases hi : i = 0 <;> simp [powerTerm, coeff_one, hi]
  rw [h]
  simpa using est_single 0 1

private lemma est_sub_pow {r : ℝ} (hr : 0 < r) (hr1 : r < 1) {d : ℕ} (hd : 0 < d) :
    estimates (powerTerm r (1 - X^d)) (1-r^d) (1-r^d)⁻¹ := by
  have h : powerTerm r (1 - X^d) = fun i =>
      powerTerm r 1 i - (if i = d then r^d else 0) := by
    funext i
    by_cases hi : i = d <;> simp [powerTerm, coeff_X_pow, hi, sub_mul]
  rw [h]
  have hh := est_sub (est_one r) (est_single d (r^d))
  refine ⟨hh.1, hh.2.trans ?_⟩
  have hp := sub_pos.mpr (pow_lt_one₀ hr.le hr1 hd.ne')
  rw [abs_of_pos (pow_pos hr d), ← one_div, le_div_iff₀ hp]
  nlinarith [sq_nonneg (r^d)]

private lemma binomial_inv {d : ℕ} (hd : 0 < d) :
    ((Moeller.binomialUnit d)⁻¹).val = expand d hd.ne' (PowerSeries.mk 1) := by
  have h := congrArg (expand d hd.ne') (mk_one_mul_one_sub_eq_one ℚ)
  rw [map_mul, map_sub, map_one, expand_X, ← Moeller.binomial_val hd.ne'] at h
  calc
    _ = (expand d hd.ne' (PowerSeries.mk 1) * (Moeller.binomialUnit d).val) *
        ((Moeller.binomialUnit d)⁻¹).val := by rw [h, one_mul]
    _ = _ := by rw [mul_assoc, Units.mul_inv, mul_one]

private lemma binomial_inv_term {d : ℕ} (hd : 0 < d) (r : ℝ) (i : ℕ) :
    powerTerm r ((Moeller.binomialUnit d)⁻¹).val i = if d ∣ i then r ^ i else 0 := by
  rw [powerTerm, binomial_inv hd, coeff_expand]
  by_cases h : d ∣ i <;> simp [h]

private lemma est_inv {r : ℝ} (hr : 0 < r) (hr1 : r < 1) {d : ℕ} (hd : 0 < d) :
    estimates (powerTerm r ((Moeller.binomialUnit d)⁻¹).val) (1-r^d)⁻¹ (1-r^d)⁻¹ := by
  have h : HasSum (powerTerm r ((Moeller.binomialUnit d)⁻¹).val) (1 - r ^ d)⁻¹ := by
    have hi : Function.Injective (fun n => d * n) := fun _ _ => Nat.eq_of_mul_eq_mul_left hd
    apply (hi.hasSum_iff ?_).mp
    · simp only [Function.comp_def, binomial_inv_term hd, dvd_mul_right, if_true, pow_mul]
      exact hasSum_geometric_of_lt_one (pow_nonneg hr.le _) (pow_lt_one₀ hr.le hr1 hd.ne')
    · intro n hn
      have hnd : ¬d ∣ n := fun ⟨k, hk⟩ => hn ⟨k, hk.symm⟩
      rw [binomial_inv_term hd, if_neg hnd]
  refine ⟨h, le_of_eq ?_⟩
  rw [← h.tsum_eq]
  apply tsum_congr
  intro i
  rw [abs_of_nonneg]
  rw [binomial_inv_term hd]
  split <;> positivity

private lemma est_signed {r : ℝ} (hr : 0 < r) (hr1 : r < 1) {d : ℕ} (hd : 0 < d)
    {z : ℤ} (hz : z = 1 ∨ z = -1) :
    estimates (powerTerm r (Moeller.binomialUnit d ^ z).val) ((1-r^d)^z) (1-r^d)⁻¹ := by
  rcases hz with rfl | rfl
  · rw [zpow_one, zpow_one, Moeller.binomial_val hd.ne']
    exact est_sub_pow hr hr1 hd
  · rw [zpow_neg_one, zpow_neg_one]
    exact est_inv hr hr1 hd

private lemma est_product {α : Type} (r : ℝ) (s : Finset α)
    (f : α → PowerSeries ℚ) (v b : α → ℝ)
    (h : ∀ a ∈ s, estimates (powerTerm r (f a)) (v a) (b a)) :
    estimates (powerTerm r (∏ a ∈ s, f a)) (∏ a ∈ s, v a) (∏ a ∈ s, b a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using est_one r
  | @insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, prod_insert ha, powerTerm_mul]
    exact est_mul (h a (mem_insert_self _ _)) (ih fun i hi => h i (mem_insert_of_mem hi))

private lemma est_orientation {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p)
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1) {z : ℤ} (hz : z = 1 ∨ z = -1) :
    estimates (powerTerm r (Moeller.F s ^ z).val) ((value s r)^z)
      (∏ u ∈ s.powerset, (1 - r ^ (∏ p ∈ u, p))⁻¹) := by
  unfold Moeller.F value
  rw [← prod_zpow, ← prod_zpow, Units.coe_prod]
  apply est_product
  intro u hu
  have hd : 0 < ∏ p ∈ u, p := prod_pos fun p hp => (hs p (mem_powerset.mp hu hp)).pos
  rw [← zpow_mul, ← zpow_mul]
  apply est_signed hr hr1 hd
  rcases neg_one_pow_eq_or ℤ u.card with h | h <;>
    rcases hz with rfl | rfl <;> simp [h]

private lemma inv_sub_pow_le_exp {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    {d : ℕ} (hd : 0 < d) :
    (1 - r^d)⁻¹ ≤ Real.exp (r^d * (1-r)⁻¹) := by
  have hp := sub_pos.mpr (pow_lt_one₀ hr.le hr1 hd.ne')
  have h : (1 - r^d)⁻¹ = r^d * (1 - r^d)⁻¹ + 1 := by
    field_simp
    ring
  rw [h]
  refine le_trans ?_ (Real.add_one_le_exp _)
  have hle := pow_le_of_le_one hr.le hr1.le hd.ne'
  have hpos := sub_pos.mpr hr1
  gcongr

private lemma subset_sum_le {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p)
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    (∑ u ∈ s.powerset, r ^ (∏ p ∈ u, p)) ≤ (1 - r)⁻¹ := by
  have hj : Set.InjOn (fun u : Finset ℕ => ∏ p ∈ u, p) (s.powerset : Set (Finset ℕ)) := by
    intro u hu v hv he
    have h := congrArg Nat.primeFactors he
    rw [Nat.primeFactors_prod (fun p hp => hs p (mem_powerset.mp hu hp)),
      Nat.primeFactors_prod (fun p hp => hs p (mem_powerset.mp hv hp))] at h
    exact h
  have hg := hasSum_geometric_of_lt_one hr.le hr1
  rw [← sum_image (f := fun d => r ^ d) hj, ← hg.tsum_eq]
  exact hg.summable.sum_le_tsum _ (fun _ _ => pow_nonneg hr.le _)

private lemma subset_prod_le {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p)
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    (∏ u ∈ s.powerset, (1 - r ^ (∏ p ∈ u, p))⁻¹) ≤ Real.exp ((1-r)⁻¹ ^ 2) := by
  have hd : ∀ u ∈ s.powerset, 0 < ∏ p ∈ u, p :=
    fun u hu => prod_pos fun p hp => (hs p (mem_powerset.mp hu hp)).pos
  calc
    _ ≤ ∏ u ∈ s.powerset, Real.exp (r ^ (∏ p ∈ u, p) * (1-r)⁻¹) := by
      refine prod_le_prod ?_ fun u hu => inv_sub_pow_le_exp hr hr1 (hd u hu)
      exact fun u hu => inv_nonneg.mpr
        (sub_nonneg.mpr (pow_lt_one₀ hr.le hr1 (hd u hu).ne').le)
    _ ≤ _ := by
      rw [← Real.exp_sum, ← sum_mul, pow_two]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (subset_sum_le hs hr hr1)
        (inv_nonneg.mpr (sub_nonneg.mpr hr1.le)))

private lemma pair_terms {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) (r : ℝ) :
    (fun i => coeffPair s i * r ^ i) = fun i =>
      powerTerm r (Moeller.F s).val i + powerTerm r ((Moeller.F s)⁻¹).val i -
      (if i = 0 then 2 else 0) := by
  have h := congrArg (constantCoeff (R := ℚ)) (Moeller.F s).mul_inv
  rw [map_mul, Moeller.F_const hs, one_mul, map_one] at h
  funext i
  by_cases hi : i = 0
  · subst i
    simp [coeffPair, powerTerm, coeff_zero_eq_constantCoeff_apply, h, Moeller.F_const hs]
    norm_num
  · simp [coeffPair, powerTerm, Moeller.row, hi, add_mul]

private lemma pair_estimate {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p)
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    estimates (fun i => coeffPair s i * r ^ i) (pair s r) (2 * Real.exp ((1-r)⁻¹ ^ 2) + 2) := by
  have hp := est_orientation hs hr hr1 (z := 1) (Or.inl rfl)
  have hn := est_orientation hs hr hr1 (z := -1) (Or.inr rfl)
  rw [zpow_one, zpow_one] at hp
  rw [zpow_neg_one, zpow_neg_one] at hn
  have ht := est_sub (est_add hp hn) (est_single 0 2)
  rw [pair_terms hs r]
  refine ⟨ht.1, ht.2.trans ?_⟩
  rw [two_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hb := subset_prod_le hs hr hr1
  exact add_le_add_left (add_le_add hb hb) 2

theorem pair_sum {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p)
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    HasSum (fun i : ℕ => coeffPair s i * r ^ i) (pair s r) := by
  exact (pair_estimate hs hr hr1).1

theorem pair_bound {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p)
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ∑' i : ℕ, |coeffPair s i * r ^ i| ≤ 2 * Real.exp ((1-r)⁻¹ ^ 2) + 2 := by
  exact (pair_estimate hs hr hr1).2

end
end MeanGrowth

/- ComplexSeries.lean -/

/-!
# The paired series on the open unit disk

By @jorisesch with assistance from OpenAI Codex (GPT-6).
-/

namespace MeanGrowth
open Finset PowerSeries
noncomputable section

def cvalue (s : Finset ℕ) (z : ℂ) : ℂ :=
  ∏ u ∈ s.powerset, (1 - z ^ (∏ p ∈ u, p)) ^ ((-1 : ℤ) ^ u.card)

def cpair (s : Finset ℕ) (z : ℂ) : ℂ :=
  cvalue s z + (cvalue s z)⁻¹ - 2

private def cterm (z : ℂ) (f : PowerSeries ℚ) (i : ℕ) : ℂ :=
  ((coeff i f : ℚ) : ℂ) * z ^ i

private lemma cterm_mul {z : ℂ} {f g : PowerSeries ℚ} {a b : ℂ}
    (hf : HasSum (cterm z f) a) (hg : HasSum (cterm z g) b) :
    HasSum (cterm z (f * g)) (a * b) := by
  have he : cterm z (f * g) = fun n =>
      ∑ ij ∈ antidiagonal n, cterm z f ij.1 * cterm z g ij.2 := by
    funext n
    simp only [cterm, coeff_mul, Rat.cast_sum, sum_mul, Rat.cast_mul]
    apply sum_congr rfl
    intro ij hij
    rw [← mem_antidiagonal.mp hij, pow_add]
    ring
  rw [he]
  have hc := summable_sum_mul_antidiagonal_of_summable_norm'
    hf.summable.norm hf.summable hg.summable.norm hg.summable
  rw [hc.hasSum_iff,
    ← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf.summable.norm hg.summable.norm,
    hf.tsum_eq, hg.tsum_eq]

private lemma cterm_one (z : ℂ) : HasSum (cterm z 1) 1 := by
  have h : cterm z 1 = fun i => if i = 0 then 1 else 0 := by
    funext i
    by_cases hi : i = 0 <;> simp [cterm, coeff_one, hi]
  rw [h]
  exact hasSum_ite_eq 0 1

private lemma cterm_sub_pow (z : ℂ) (d : ℕ) :
    HasSum (cterm z (1-X^d)) (1-z^d) := by
  have h : cterm z (1 - X^d) = fun i =>
      cterm z 1 i - (if i = d then z^d else 0) := by
    funext i
    by_cases hi : i = d <;> simp [cterm, coeff_X_pow, hi, sub_mul]
  rw [h]
  exact (cterm_one z).sub (hasSum_ite_eq d (z^d))

private lemma cterm_inverse {d : ℕ} (hd : 0 < d) (z : ℂ) (i : ℕ) :
    cterm z ((Moeller.binomialUnit d)⁻¹).val i = if d ∣ i then z ^ i else 0 := by
  have h := congrArg (expand d hd.ne') (mk_one_mul_one_sub_eq_one ℚ)
  rw [map_mul, map_sub, map_one, expand_X, ← Moeller.binomial_val hd.ne'] at h
  have hi : ((Moeller.binomialUnit d)⁻¹).val = expand d hd.ne' (PowerSeries.mk 1) := by
    calc
      _ = (expand d hd.ne' (PowerSeries.mk 1) * (Moeller.binomialUnit d).val) *
          ((Moeller.binomialUnit d)⁻¹).val := by rw [h, one_mul]
      _ = _ := by rw [mul_assoc, Units.mul_inv, mul_one]
  rw [cterm, hi, coeff_expand]
  by_cases h : d ∣ i <;> simp [h]

private lemma cterm_signed {z : ℂ} (hz : ‖z‖ < 1) {d : ℕ} (hd : 0 < d)
    {a : ℤ} (ha : a = 1 ∨ a = -1) :
    HasSum (cterm z (Moeller.binomialUnit d ^ a).val) ((1-z^d)^a) := by
  rcases ha with rfl | rfl
  · rw [zpow_one, zpow_one, Moeller.binomial_val hd.ne']
    exact cterm_sub_pow z d
  rw [zpow_neg_one, zpow_neg_one]
  have hi : Function.Injective (fun n => d * n) := fun _ _ => Nat.eq_of_mul_eq_mul_left hd
  apply (hi.hasSum_iff ?_).mp
  · simp only [Function.comp_def, cterm_inverse hd, dvd_mul_right, if_true, pow_mul]
    apply hasSum_geometric_of_norm_lt_one
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) hz hd.ne'
  · intro n hn
    have hnd : ¬d ∣ n := fun ⟨k, hk⟩ => hn ⟨k, hk.symm⟩
    rw [cterm_inverse hd, if_neg hnd]

private lemma cterm_product {α : Type} (z : ℂ) (s : Finset α)
    (f : α → PowerSeries ℚ) (v : α → ℂ)
    (h : ∀ a ∈ s, HasSum (cterm z (f a)) (v a)) :
    HasSum (cterm z (∏ a ∈ s, f a)) (∏ a ∈ s, v a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using cterm_one z
  | @insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact cterm_mul (h a (mem_insert_self _ _)) (ih fun i hi => h i (mem_insert_of_mem hi))

private lemma cterm_orientation {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p)
    {z : ℂ} (hz : ‖z‖ < 1) {a : ℤ} (ha : a = 1 ∨ a = -1) :
    HasSum (cterm z (Moeller.F s ^ a).val) ((cvalue s z)^a) := by
  unfold Moeller.F cvalue
  rw [← prod_zpow, ← prod_zpow, Units.coe_prod]
  apply cterm_product
  intro u hu
  have hd : 0 < ∏ p ∈ u, p := prod_pos fun p hp => (hs p (mem_powerset.mp hu hp)).pos
  rw [← zpow_mul, ← zpow_mul]
  apply cterm_signed hz hd
  rcases neg_one_pow_eq_or ℤ u.card with h | h <;>
    rcases ha with rfl | rfl <;> simp [h]

theorem cpair_sum {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p)
    {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun i : ℕ => (coeffPair s i : ℂ) * z ^ i) (cpair s z) := by
  have hp := cterm_orientation hs hz (a := 1) (Or.inl rfl)
  have hn := cterm_orientation hs hz (a := -1) (Or.inr rfl)
  rw [zpow_one, zpow_one] at hp
  rw [zpow_neg_one, zpow_neg_one] at hn
  have h := congrArg (constantCoeff (R := ℚ)) (Moeller.F s).mul_inv
  rw [map_mul, Moeller.F_const hs, one_mul, map_one] at h
  have he : (fun i => (coeffPair s i : ℂ) * z ^ i) = fun i =>
      cterm z (Moeller.F s).val i + cterm z ((Moeller.F s)⁻¹).val i -
      (if i = 0 then 2 else 0) := by
    funext i
    by_cases hi : i = 0
    · subst i
      simp [coeffPair, cterm, coeff_zero_eq_constantCoeff_apply, h, Moeller.F_const hs]
      norm_num
    · simp [coeffPair, cterm, Moeller.row, hi, add_mul]
  rw [he]
  exact (hp.add hn).sub (hasSum_ite_eq 0 2)

theorem cpair_bound {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p)
    {z : ℂ} (hz : ‖z‖ < 1) :
    ∑' i : ℕ, ‖(coeffPair s i : ℂ) * z ^ i‖ ≤ 2 * Real.exp ((1-‖z‖)⁻¹ ^ 2) + 2 := by
  by_cases h : z = 0
  · subst z
    have he : (fun i : ℕ => ‖(coeffPair s i : ℂ) * (0 : ℂ) ^ i‖) = fun _ => (0 : ℝ) := by
      funext i
      by_cases hi : i = 0 <;> simp [coeffPair, hi]
    rw [he, tsum_zero]
    positivity
  refine le_trans (le_of_eq ?_) (pair_bound hs (norm_pos_iff.mpr h) hz)
  apply tsum_congr
  intro i
  simp [norm_pow, abs_mul]

end
end MeanGrowth

/- Eighth.lean -/

/-!
# Finite form of the eighth-root identity in §4 of two-sided.tex

By @jorisesch with assistance from OpenAI Codex (GPT-6).
-/

namespace MeanGrowth
open Finset
noncomputable section

def xi : ℂ := ⟨Real.sqrt 2 / 2, Real.sqrt 2 / 2⟩

/-- The two kernels take the radial power b as argument. -/
def kernelK (b : ℝ) : ℝ :=
  Real.log ((1 + Real.sqrt 2 * b + b ^ 2) / (1 - Real.sqrt 2 * b + b ^ 2)) / 4

def kernelk (b : ℝ) : ℝ := -Real.log (1 + b ^ 4) / 4

lemma xi_sq : xi ^ 2 = Complex.I := by
  apply Complex.ext <;> simp [xi, pow_two]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

lemma xi_four : xi ^ 4 = -1 := by
  rw [show 4 = 2 * 2 by rfl, pow_mul, xi_sq, Complex.I_sq]

lemma xi_eight : xi ^ 8 = 1 := by
  rw [show 8 = 4 * 2 by rfl, pow_mul, xi_four]
  norm_num

lemma xi_normSq : Complex.normSq xi = 1 := by
  rw [Complex.normSq_apply]
  dsimp [xi]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

lemma xi_pow_re {m : ℕ} (hm : Odd m) :
    2 * (xi ^ m).re = (ZMod.χ₈ m : ℝ) * Real.sqrt 2 := by
  have h1 : xi.re = Real.sqrt 2 / 2 := rfl
  have h3 : (xi ^ 3).re = -(Real.sqrt 2 / 2) := by
    rw [pow_succ xi 2, xi_sq, Complex.I_mul_re]
    rfl
  have h5 : (xi ^ 5).re = -(Real.sqrt 2 / 2) := by
    rw [pow_succ xi 4, xi_four, neg_one_mul, Complex.neg_re, h1]
  have h7 : (xi ^ 7).re = Real.sqrt 2 / 2 := by
    rw [show 7 = 4 + 3 by rfl, pow_add, xi_four, neg_one_mul, Complex.neg_re, h3, neg_neg]
  rw [Nat.odd_iff] at hm
  rw [pow_eq_pow_mod m xi_eight, ZMod.χ₈_nat_eq_if_mod_eight, if_neg (by omega)]
  have h : m % 8 = 1 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 7 := by omega
  rcases h with h | h | h | h <;> rw [h] <;> norm_num [h1, h3, h5, h7] <;> ring

private lemma xi_factor_sq {m : ℕ} (hm : Odd m) (b : ℝ) :
    ‖1 - xi ^ m * (b : ℂ)‖ ^ 2 = 1 - (ZMod.χ₈ m : ℝ) * Real.sqrt 2 * b + b ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, map_one, map_mul, map_pow,
    xi_normSq, one_pow, Complex.normSq_ofReal, one_mul, one_mul, Complex.conj_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    ← mul_assoc, xi_pow_re hm]
  ring

private lemma quadratic_pos (b : ℝ) :
    0 < 1 + Real.sqrt 2 * b + b ^ 2 ∧ 0 < 1 - Real.sqrt 2 * b + b ^ 2 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  constructor
  · nlinarith [sq_nonneg (b + Real.sqrt 2 / 2)]
  · nlinarith [sq_nonneg (b - Real.sqrt 2 / 2)]

private lemma quadratic_prod (b : ℝ) :
    (1 + Real.sqrt 2 * b + b ^ 2) * (1 - Real.sqrt 2 * b + b ^ 2) = 1 + b ^ 4 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  linear_combination -(b ^ 2) * hs

private lemma chi8_sign {m : ℕ} (hm : Odd m) :
    (ZMod.χ₈ m : ℝ) = 1 ∨ (ZMod.χ₈ m : ℝ) = -1 := by
  rw [ZMod.χ₈_nat_eq_if_mod_eight, if_neg (by rw [Nat.odd_iff.mp hm]; decide)]
  split <;> simp

private lemma xi_factor_nonzero {m : ℕ} (hm : Odd m) (b : ℝ) :
    ‖1 - xi ^ m * (b : ℂ)‖ ≠ 0 := by
  intro hz
  have he := xi_factor_sq hm b
  rw [hz, sq, zero_mul] at he
  rcases chi8_sign hm with h | h
  · rw [h, one_mul] at he
    exact (quadratic_pos b).2.ne he
  · rw [h, neg_one_mul, neg_mul, sub_neg_eq_add] at he
    exact (quadratic_pos b).1.ne he

lemma xi_factor_log {m : ℕ} (hm : Odd m) (b : ℝ) :
    -Real.log ‖1 - xi ^ m * (b : ℂ)‖ =
      (ZMod.χ₈ m : ℝ) * kernelK b + kernelk b := by
  obtain ⟨hp, hn⟩ := quadratic_pos b
  have he := congrArg Real.log (xi_factor_sq hm b)
  rw [Real.log_pow, Nat.cast_ofNat] at he
  rw [kernelK, kernelk, Real.log_div hp.ne' hn.ne', ← quadratic_prod, Real.log_mul hp.ne' hn.ne']
  rcases chi8_sign hm with h | h
  · rw [h, one_mul] at he ⊢
    linarith
  · rw [h, neg_one_mul, neg_mul, sub_neg_eq_add] at he
    rw [h]
    linarith

private lemma odd_index {s u : Finset ℕ} (hs : ∀ p ∈ s, Odd p) (hu : u ∈ s.powerset) :
    Odd (∏ p ∈ u, p) := by
  induction u using Finset.induction_on with
  | empty => rw [prod_empty]; exact odd_one
  | @insert p u hpu ih =>
    obtain ⟨hp, hu'⟩ := insert_subset_iff.mp (mem_powerset.mp hu)
    rw [prod_insert hpu]
    exact (hs p hp).mul (ih (mem_powerset.mpr hu'))

/-- This identity holds at all real radii because odd powers of `xi` are nonreal.
The minus sign comes from `cvalue` being the reciprocal of the manuscript's A. -/
theorem cvalue_eighth_log {a : ℕ} (ha : Odd a) {s : Finset ℕ}
    (hs : ∀ p ∈ s, Odd p) (r : ℝ) :
    -Real.log ‖cvalue s (xi ^ a * (r : ℂ))‖ =
      (ZMod.χ₈ a : ℝ) * (∑ u ∈ s.powerset,
        (-1 : ℝ) ^ u.card * (ZMod.χ₈ (∏ p ∈ u, p : ℕ) : ℝ) * kernelK (r ^ (∏ p ∈ u, p))) +
      ∑ u ∈ s.powerset, (-1 : ℝ) ^ u.card * kernelk (r ^ (∏ p ∈ u, p)) := by
  rw [cvalue, norm_prod, Real.log_prod]
  · rw [← sum_neg_distrib, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro u hu
    have hj := odd_index hs hu
    rw [norm_zpow, Real.log_zpow, mul_pow, ← pow_mul, ← Complex.ofReal_pow,
      ← mul_neg, xi_factor_log (ha.mul hj), Nat.cast_mul, map_mul]
    push_cast
    ring
  · intro u hu
    rw [norm_zpow, mul_pow, ← pow_mul, ← Complex.ofReal_pow]
    exact zpow_ne_zero _ (xi_factor_nonzero (ha.mul (odd_index hs hu)) _)

lemma kernelK_pos {b : ℝ} (hb : 0 < b) : 0 < kernelK b := by
  apply div_pos (Real.log_pos ?_) (by norm_num)
  rw [one_lt_div (quadratic_pos b).2]
  have h : 0 < Real.sqrt 2 * b := by positivity
  linarith

private lemma chi8_product {s u : Finset ℕ} (hs : ∀ p ∈ s, ZMod.χ₈ p = -1)
    (hu : u ∈ s.powerset) :
    (-1 : ℝ) ^ u.card * (ZMod.χ₈ (∏ p ∈ u, p : ℕ) : ℝ) = 1 := by
  have he : ZMod.χ₈ (∏ p ∈ u, p : ℕ) = (-1 : ℤ) ^ u.card := by
    rw [Nat.cast_prod, map_prod, ← prod_const]
    exact prod_congr rfl (fun p hp => hs p (mem_powerset.mp hu hp))
  rw [he, Int.cast_pow, Int.cast_neg, Int.cast_one, ← mul_pow]
  simp

theorem cvalue_eighth_preferred {s : Finset ℕ}
    (hs : ∀ p ∈ s, ZMod.χ₈ p = -1) (r : ℝ) :
    -Real.log ‖cvalue s (xi * (r : ℂ))‖ =
      (∑ u ∈ s.powerset, kernelK (r ^ (∏ p ∈ u, p))) +
      ∑ u ∈ s.powerset, (-1 : ℝ) ^ u.card * kernelk (r ^ (∏ p ∈ u, p)) := by
  have hodd : ∀ p ∈ s, Odd p := by
    intro p hp
    have hx := hs p hp
    rw [Nat.odd_iff]
    rw [ZMod.χ₈_nat_eq_if_mod_eight] at hx
    split at hx <;> omega
  have he := cvalue_eighth_log (a := 1) odd_one hodd r
  rw [pow_one, Nat.cast_one, map_one, Int.cast_one, one_mul] at he
  rw [he]
  congr 1
  apply sum_congr rfl
  intro u hu
  rw [chi8_product hs hu, one_mul]

lemma xi_norm : ‖xi‖ = 1 := by
  have he := xi_normSq
  rw [Complex.normSq_eq_norm_sq] at he
  nlinarith [norm_nonneg xi]

lemma kernel_lower {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1) (n : ℕ) :
    b / 5 ≤ kernelK b + (-1 : ℝ) ^ n * kernelk b := by
  have hk : kernelk b ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (Real.log_nonneg (by linarith [show 0 ≤ b ^ 4 by positivity])))
      (by norm_num)
  have ht : kernelk b ≤ (-1 : ℝ) ^ n * kernelk b := by
    rcases neg_one_pow_eq_or ℝ n with h | h <;> rw [h] <;> linarith
  refine le_trans (b := kernelK b + kernelk b) ?_ (by linarith)
  obtain ⟨hp, hn⟩ := quadratic_pos b
  rw [kernelK, kernelk, Real.log_div hp.ne' hn.ne', ← quadratic_prod, Real.log_mul hp.ne' hn.ne']
  have hs : 7 / 5 ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  nlinarith [Real.log_le_sub_one_of_pos hn, mul_le_mul_of_nonneg_right hs hb]

/-- A positive contribution from every subset when the character is -1 on s. -/
theorem cvalue_eighth_lower {s : Finset ℕ}
    (hs : ∀ p ∈ s, ZMod.χ₈ p = -1) {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    (∑ u ∈ s.powerset, r ^ (∏ p ∈ u, p)) / 5 ≤ -Real.log ‖cvalue s (xi * (r : ℂ))‖ := by
  rw [cvalue_eighth_preferred hs, ← sum_add_distrib, sum_div]
  apply sum_le_sum
  intro u _
  exact kernel_lower (pow_nonneg hr _) (pow_le_one₀ hr hr1) _

end
end MeanGrowth

/- MeanWeights.lean -/

namespace MeanGrowth
open Finset
noncomputable section

lemma denominator_pos (N : ℕ) : 0 < denominator N := by
  exact prod_pos fun _ _ => by positivity

lemma normalized_eq {n q : ℕ} (hn : 2 ≤ n) (hq : q.Prime) (hlt : n < q) :
    e n = (OMA.S_oeis_a086811_c2.b n q : ℝ) / (n * denominator n) := by
  unfold e
  rw [← Moeller.twice_b hn hq hlt]
  push_cast
  rw [mul_assoc, mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]

lemma prob_sum (N : ℕ) :
    ∑ s ∈ (Nat.primesLE N).powerset, prob N s = 1 := by
  unfold prob
  rw [← sum_div]
  have a := prod_add (fun _ : ℕ => (1:ℝ)) (fun p => (p:ℝ)) (Nat.primesLE N)
  simp only [prod_const_one, one_mul, add_comm (1:ℝ)] at a
  rw [← a]
  exact div_self (denominator_pos N).ne'

lemma prob_nonneg (N : ℕ) (s : Finset ℕ) : 0 ≤ prob N s := by
  exact div_nonneg (prod_nonneg fun _ _ => by positivity) (denominator_pos N).le

lemma wt_nonneg (N t : ℕ) (s : Finset ℕ) : 0 ≤ wt N t s := by
  unfold wt
  split
  · exact div_nonneg (prob_nonneg _ _) (by positivity)
  · exact le_rfl

lemma wt_sum (N : ℕ) {t : ℕ} (ht : 1 ≤ t) :
    ∑ s ∈ (Nat.primesLE N).powerset, wt N t s ≤ 1 := by
  refine le_trans (b := ∑ s ∈ (Nat.primesLE N).powerset, prob N s) ?_ (prob_sum N).le
  apply sum_le_sum
  intro s _
  unfold wt
  split
  · have ht' : 1 ≤ (t:ℝ) := by exact_mod_cast ht
    exact div_le_self (prob_nonneg _ _) (by linarith)
  · exact prob_nonneg _ _

lemma telescope_nat (N : ℕ) :
    ∏ i ∈ Icc 1 N, (((i : ℝ)+1)/i) = (N : ℝ)+1 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [show Icc 1 (n+1) = insert (n+1) (Icc 1 n) by ext; simp; omega,
      prod_insert (by simp), ih]
    push_cast
    rw [div_mul_cancel₀ _ (by positivity : (n:ℝ)+1 ≠ 0)]

lemma denominator_le (N : ℕ) :
    denominator N ≤ ((N : ℝ)+1) * ∏ p ∈ Nat.primesLE N, (p : ℝ) := by
  have hsub : Nat.primesLE N ⊆ Icc 1 N := fun p hp =>
    mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hp).pos, Nat.le_of_mem_primesLE hp⟩
  have hl : ∏ p ∈ Nat.primesLE N, (((p:ℝ)+1)/p) ≤ (N:ℝ)+1 := by
    rw [← telescope_nat]
    refine prod_le_prod_of_subset_of_one_le hsub (fun _ _ => by positivity) ?_
    intro p hp _
    have hp' : 0 < (p:ℝ) := by exact_mod_cast (mem_Icc.mp hp).1
    exact (one_le_div hp').mpr (by linarith)
  rw [prod_div_distrib] at hl
  have hpos : 0 < ∏ p ∈ Nat.primesLE N, (p:ℝ) :=
    prod_pos fun p hp => Nat.cast_pos.mpr (Nat.prime_of_mem_primesLE hp).pos
  exact (div_le_iff₀ hpos).mp hl

lemma prob_lower {N : ℕ} {s : Finset ℕ} (hs : s ⊆ Nat.primesLE N) :
    1 ≤ (((N : ℝ)+1) * (∏ p ∈ s, (p : ℝ))) * prob N s := by
  rw [prob, ← mul_div_assoc, le_div_iff₀ (denominator_pos N), one_mul, mul_assoc,
    mul_comm (∏ p ∈ s, (p:ℝ)), prod_sdiff hs]
  exact denominator_le N

lemma val_pos {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p)
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1) : 0 < value s r := by
  apply prod_pos
  intro u hu
  have hu' : 0 < ∏ p ∈ u, p :=
    prod_pos fun p hp => (hs p (mem_powerset.mp hu hp)).pos
  exact zpow_pos (sub_pos.mpr (pow_lt_one₀ hr.le hr1 hu'.ne')) _

lemma pair_nn {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p)
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1) : 0 ≤ pair s r := by
  have hv := val_pos hs hr hr1
  unfold pair
  rw [← mul_nonneg_iff_of_pos_right hv]
  rw [sub_mul, add_mul, inv_mul_cancel₀ hv.ne']
  nlinarith [sq_nonneg (value s r - 1)]

lemma pair_le_H {N : ℕ} (hN : 1 ≤ N) {s : Finset ℕ} (hs : s ⊆ Nat.primesLE N)
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    prob N s / 2 * pair s r ≤ H N r := by
  have hnn (t : ℕ) (ht : t ∈ Icc 1 N) (u : Finset ℕ)
      (hu : u ∈ (Nat.primesLE N).powerset) : 0 ≤ wt N t u * pair u (r^t) := by
    have hu' : ∀ p ∈ u, Nat.Prime p := fun p hp =>
      Nat.prime_of_mem_primesLE (mem_powerset.mp hu hp)
    exact mul_nonneg (wt_nonneg ..) (pair_nn hu' (pow_pos hr t)
      (pow_lt_one₀ hr.le hr1 (Nat.ne_of_gt (mem_Icc.mp ht).1)))
  have h₁ : 1 ∈ Icc 1 N := mem_Icc.mpr ⟨le_rfl, hN⟩
  have h₂ := (single_le_sum (hnn 1 h₁) (mem_powerset.mpr hs)).trans
    (single_le_sum (fun t ht => sum_nonneg (hnn t ht)) h₁)
  simpa only [H, wt, Nat.primeFactors_one, empty_subset, if_true, Nat.cast_one,
    mul_one, pow_one] using h₂

lemma inv_le_H {N : ℕ} (hN : 1 ≤ N) {s : Finset ℕ} (hs : s ⊆ Nat.primesLE N)
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    (value s r)⁻¹ ≤ 2 + 2 * (((N : ℝ)+1) * (∏ p ∈ s, (p : ℝ))) * H N r := by
  have hp : ∀ p ∈ s, Nat.Prime p := fun p h => Nat.prime_of_mem_primesLE (hs h)
  have hv := val_pos hp hr hr1
  have hh := mul_le_mul_of_nonneg_right (prob_lower hs) (pair_nn hp hr hr1)
  have h₁ := mul_le_mul_of_nonneg_left (pair_le_H hN hs hr hr1)
    (show 0 ≤ 2 * (((N : ℝ)+1) * (∏ p ∈ s, (p : ℝ))) by positivity)
  unfold pair at hh h₁
  linarith only [hh, h₁, hv]

end
end MeanGrowth

/- Preferred.lean -/

/-! A single preferred summand grows faster than any fixed power of R
on a whole interval of radii. This concerns its absolute value. -/
namespace MeanGrowth
open Finset Real
noncomputable section

private lemma radial_half {R j : ℕ} (hR : 2 ≤ R) (hj : j ≤ R^2)
    {r : ℝ} (hr : 1 - 1 / (2 * (R:ℝ)^2) ≤ r) (hu : r ≤ 1) :
    (1:ℝ)/2 ≤ r ^ j := by
  have h : (2:ℝ) ≤ R := by exact_mod_cast hR
  have hl : (1:ℝ) / (2 * (R:ℝ)^2) ≤ 1/2 := by
    gcongr
    nlinarith
  have hr0 : 0 ≤ r := by linarith
  have hb := one_add_mul_le_pow (a := -(1 / (2 * (R:ℝ)^2))) (by linarith) (R^2)
  have hx : ((R^2 : ℕ):ℝ) * (1 / (2 * (R:ℝ)^2)) = 1/2 := by
    have hp : (0:ℝ) < R := by linarith
    rw [Nat.cast_pow]
    field_simp
  refine le_trans ?_ (pow_le_pow_of_le_one hr0 hu hj)
  refine le_trans ?_ (pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ 1 - 1 / (2 * (R:ℝ)^2)) hr (R^2))
  rw [sub_eq_add_neg]
  linarith

private lemma preferred_log {R : ℕ} {s : Finset ℕ} (hR : 2 ≤ R)
    (hs : ∀ p ∈ s, p ≤ R ∧ ZMod.χ₈ p = -1)
    {r : ℝ} (hr : 1 - 1 / (2 * (R:ℝ)^2) ≤ r) (hu : r ≤ 1) :
    (s.card:ℝ) * (s.card - 1:ℝ) / 20 ≤ -Real.log ‖cvalue s (xi * (r:ℂ))‖ := by
  have hr0 : 0 ≤ r := by
    have h : (2:ℝ) ≤ R := by exact_mod_cast hR
    have hi : (1:ℝ) / (2 * (R:ℝ)^2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith
    linarith
  refine le_trans ?_ (cvalue_eighth_lower (fun p hp => (hs p hp).2) hr0 hu)
  have hp : (∑ _u ∈ s.powersetCard 2, (1:ℝ)/2) ≤
      ∑ u ∈ s.powerset, r ^ (∏ p ∈ u, p) := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (show s.powersetCard 2 ⊆ s.powerset from fun u h =>
        mem_powerset.mpr (mem_powersetCard.mp h).1) (fun _ _ _ => by positivity))
    apply sum_le_sum
    intro u h
    obtain ⟨hu', hcard⟩ := mem_powersetCard.mp h
    apply radial_half hR _ hr hu
    exact (prod_le_pow_card u id R (fun p h => (hs p (hu' h)).1)).trans (by rw [hcard])
  rw [sum_const, nsmul_eq_mul, card_powersetCard, Nat.cast_choose_two] at hp
  linarith

private lemma beat_log {R h k : ℕ} (hR : 2 ≤ R)
    (hc : 1000 * ((k:ℝ)+50) * Real.log R < (h:ℝ)) :
    Real.log ((R:ℝ)^(h+k+50)) < (h:ℝ) * (h - 1:ℝ) / 20 := by
  have hr : (2:ℝ) ≤ R := by exact_mod_cast hR
  have hl : (1:ℝ)/2 ≤ Real.log R := by
    refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (by linarith : (0:ℝ) < R))
    have := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) hr
    rw [one_div (R:ℝ)] at this
    linarith
  have hk : (0:ℝ) ≤ k := by positivity
  have he : (k:ℝ)+50 < h := by nlinarith
  have hf : 0 < (h:ℝ)-1-40*Real.log R := by nlinarith
  rw [Real.log_pow]
  push_cast
  nlinarith [mul_pos (show (0:ℝ) < h by linarith) hf,
    mul_pos (sub_pos.mpr he) (show 0 < Real.log R by linarith)]

private lemma pair_large {u : ℂ} {x : ℝ} (hx : 1 ≤ x)
    (h : Real.log x < -Real.log ‖u‖) : x < ‖u + u⁻¹ - 2‖ + 3 := by
  have hx' : 0 < x := by linarith
  have hn : 0 < -Real.log ‖u‖ := (Real.log_nonneg hx).trans_lt h
  have hp : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg _) (by
    intro hz
    simp [← hz] at hn)
  have hu : ‖u‖ ≤ 1 := by
    by_contra! hh
    linarith [Real.log_nonneg hh.le]
  rw [← Real.log_inv, Real.log_lt_log_iff hx' (by positivity), ← norm_inv] at h
  have he : u⁻¹ = (u + u⁻¹ - 2) - u + 2 := by abel
  have ht := norm_add_le (u + u⁻¹ - 2 - u) 2
  rw [← he, Complex.norm_ofNat] at ht
  linarith [norm_sub_le (u + u⁻¹ - 2) u]

private lemma weight_scale {R h k : ℕ} (hR : 2 ≤ R) {N : ℕ}
    (hN : N ≤ R^30) :
    2 * ((N:ℝ) + 1) * (R:ℝ)^h * (R:ℝ)^k + 3 ≤ (R:ℝ)^(h+k+50) := by
  have hr : (2:ℝ) ≤ R := by exact_mod_cast hR
  have hx : (1:ℝ) ≤ R := by linarith
  have hb : (N:ℝ) ≤ (R:ℝ)^30 := by exact_mod_cast hN
  have ha : (1:ℝ) ≤ (R:ℝ)^30 := one_le_pow₀ hx
  have hc : (8:ℝ) ≤ (R:ℝ)^20 := by
    exact le_trans (by norm_num : (8:ℝ) ≤ (2:ℝ)^20) (by gcongr)
  rw [pow_add, show 50 = 30 + 20 from rfl, pow_add (R:ℝ) 30]
  have hd : 2 * ((N:ℝ)+1) + 3 ≤ (R:ℝ)^30 * (R:ℝ)^20 :=
    by nlinarith [mul_le_mul_of_nonneg_left hc (pow_nonneg (by linarith : (0:ℝ) ≤ R) 30)]
  have he := mul_le_mul_of_nonneg_left hd (pow_nonneg (by linarith : (0:ℝ) ≤ R) (h+k))
  have hf : (1:ℝ) ≤ (R:ℝ)^(h+k) := one_le_pow₀ hx
  rw [pow_add] at he hf ⊢
  linarith

lemma preferred_large {R k : ℕ} {s : Finset ℕ} (hR : 2 ≤ R)
    (hs : ∀ p ∈ s, p ≤ R ∧ ZMod.χ₈ p = -1)
    (hc : 1000 * ((k:ℝ)+50) * Real.log R < (s.card:ℝ))
    {N : ℕ} (hN : N ≤ R^30) (hp : s ⊆ Nat.primesLE N)
    {r : ℝ} (hr : 1 - 1 / (2 * (R:ℝ)^2) ≤ r) (hu : r ≤ 1) :
    (R:ℝ)^k < wt N 1 s * ‖cpair s (xi * (r:ℂ))‖ := by
  have h1 : (1:ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R by omega)
  have hx := pair_large (one_le_pow₀ h1)
    ((beat_log hR hc).trans_le (preferred_log hR hs hr hu))
  have hy : 2 * ((N:ℝ) + 1) * (R:ℝ)^s.card * (R:ℝ)^k < ‖cpair s (xi * (r:ℂ))‖ := by
    unfold cpair
    linarith only [hx, weight_scale (h:=s.card) (k:=k) hR hN]
  have hd : (∏ p ∈ s, (p:ℝ)) ≤ (R:ℝ)^s.card := by
    rw [← Nat.cast_prod, ← Nat.cast_pow]
    exact Nat.cast_le.mpr (prod_le_pow_card s id R (fun p h => (hs p h).1))
  have hq := (prob_lower hp).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by positivity)) (prob_nonneg N s))
  have hb : 0 < prob N s := pos_of_mul_pos_right (zero_lt_one.trans_le hq) (by positivity)
  simp only [wt, Nat.primeFactors_one, empty_subset, if_true, Nat.cast_one, mul_one]
  have ht := mul_lt_mul_of_pos_left hy hb
  have hv := mul_le_mul_of_nonneg_right hq (show (0:ℝ) ≤ (R:ℝ)^k by positivity)
  linarith only [ht,hv]

private lemma card_forces_scale {R k : ℕ} {s : Finset ℕ} (hR : 2 ≤ R)
    (hs : ∀ p ∈ s, p.Prime ∧ p ≤ R ∧ ZMod.χ₈ p = -1)
    (hc : 1000 * ((k:ℝ)+50) * Real.log R < (s.card:ℝ)) : k ≤ R := by
  have hr : (2:ℝ) ≤ R := by exact_mod_cast hR
  have hl : (1:ℝ)/2 ≤ Real.log R := by
    refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (by linarith : (0:ℝ) < R))
    have := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) hr
    rw [one_div (R:ℝ)] at this
    linarith
  have ht : s ⊆ range (R+1) := fun p h => mem_range.mpr (Nat.lt_succ_iff.mpr (hs p h).2.1)
  have hh : (k:ℝ) < s.card := by nlinarith [Nat.cast_nonneg (α:=ℝ) k]
  have hle := card_le_card ht
  rw [card_range] at hle
  have he : k < s.card := by exact_mod_cast hh
  omega

theorem large_preferred_term (k : ℕ) : ∃ (R : ℕ) (s : Finset ℕ),
    2 ≤ R ∧ k ≤ R ∧ s ∈ ((Nat.primesLE ((8 * R^2)^6)).erase 2).powerset ∧
    ∀ r : ℝ, 1 - 1 / (2 * (R:ℝ)^2) ≤ r → r ≤ 1 →
    (R:ℝ)^k < wt ((8 * R^2)^6) 1 s * ‖cpair s (xi * (r:ℂ))‖ := by
  obtain ⟨R,s,hR,hs,hc⟩ := many_preferred (1000 * ((k:ℝ)+50)) (by positivity)
  have hsmall : R ≤ (8 * R^2)^6 := by
    exact (Nat.le_self_pow (by decide : 2 ≠ 0) R).trans
      ((Nat.le_mul_of_pos_left _ (by decide : 0 < 8)).trans
        (Nat.le_self_pow (by decide : 6 ≠ 0) _))
  have hbig : (8 * R^2)^6 ≤ R^30 := by
    have h8 : 8 ≤ R^3 := le_trans (by decide : 8 ≤ 2^3) (by gcongr)
    calc
      _ ≤ (R^3 * R^2)^6 := by gcongr
      _ = R^30 := by ring
  have hp : s ⊆ Nat.primesLE ((8 * R^2)^6) := by
    intro p h
    exact Nat.mem_primesLE.mpr ⟨(hs p h).2.1.trans hsmall, (hs p h).1⟩
  have hk := card_forces_scale hR hs hc
  refine ⟨R,s,hR,hk,mem_powerset.mpr ?_,fun r hr hu =>
    preferred_large hR (fun p h => (hs p h).2) hc hbig hp hr hu⟩
  intro p h
  refine mem_erase.mpr ⟨?_,hp h⟩
  rintro rfl
  exact (by decide : ZMod.χ₈ (2 : ℕ) ≠ -1) (hs _ h).2.2

end
end MeanGrowth

#print axioms MeanGrowth.large_preferred_term

/- MeanTail.lean -/

namespace MeanGrowth
open Finset Real
noncomputable section

def radius (m : ℕ) : ℝ := 1 - 1/(m:ℝ)
def larger (m : ℕ) : ℝ := 1 - 1/(2*(m:ℝ))

lemma radius_pos {m : ℕ} (hm : 2 ≤ m) : 0 < radius m := by
  have h : (1:ℝ) < m := by exact_mod_cast (show 1 < m from hm)
  exact sub_pos.mpr ((div_lt_one (by linarith : (0:ℝ) < m)).mpr h)

lemma radius_lt {m : ℕ} (hm : 2 ≤ m) : radius m < 1 := by
  have h : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  exact sub_lt_self _ (by positivity)

lemma larger_pos {m : ℕ} (hm : 2 ≤ m) : 0 < larger m := by
  have h : (1:ℝ) < m := by exact_mod_cast (show 1 < m from hm)
  exact sub_pos.mpr ((div_lt_one (by linarith : (0:ℝ)<2*m)).mpr (by linarith))

lemma larger_lt {m : ℕ} (hm : 2 ≤ m) : larger m < 1 := by
  have h : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  exact sub_lt_self _ (by positivity)

lemma radius_le {m : ℕ} (hm : 2 ≤ m) :
    radius m ≤ larger m * exp (-(1/(2*(m:ℝ)))) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (larger_pos hm).le)
  unfold radius larger
  have h : 1/(m:ℝ) = 2 * (1/(2*(m:ℝ))) := by ring
  rw [h]
  nlinarith [sq_nonneg (1/(2*(m:ℝ)))]

lemma exp_decay {m n : ℕ} (hm : 2 ≤ m) (hn : m^6 ≤ n) :
    radius m ^ n ≤ larger m ^ n * exp (-(2*(m:ℝ))^2) := by
  refine (pow_le_pow_left₀ (radius_pos hm).le (radius_le hm) n).trans ?_
  rw [mul_pow, ← Real.exp_nat_mul]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (larger_pos hm).le _)
  rw [Real.exp_le_exp]
  have h : (2:ℝ) ≤ m := by exact_mod_cast hm
  have h₁ : (m:ℝ)^6 ≤ n := by exact_mod_cast hn
  have h₂ : (2:ℝ)^3 ≤ (m:ℝ)^3 := pow_le_pow_left₀ (by norm_num) h _
  have h₃ := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ (m:ℝ)^3 by positivity)
  rw [mul_neg, neg_le_neg_iff, ← mul_div_assoc, mul_one, le_div_iff₀ (by linarith)]
  linarith

lemma larger_est {m t : ℕ} (hm : 2 ≤ m) (ht : 1 ≤ t) :
    (1 - larger m ^ t)⁻¹ ^ 2 ≤ (2*(m:ℝ))^2 := by
  have h : larger m ^ t ≤ larger m :=
    pow_le_of_le_one (larger_pos hm).le (larger_lt hm).le (Nat.ne_of_gt ht)
  have h₁ : 0 < 1 - larger m := sub_pos.mpr (larger_lt hm)
  have h₂ := one_div_le_one_div_of_le h₁ (sub_le_sub_left h 1)
  simp only [one_div] at h₂
  have h₃ : (1-larger m)⁻¹ = 2*(m:ℝ) := by simp [larger]
  rw [h₃] at h₂
  exact pow_le_pow_left₀ (inv_nonneg.mpr (h₁.le.trans (sub_le_sub_left h 1))) h₂ 2

lemma tail_term {m t j : ℕ} (hm : 2 ≤ m) (ht : 1 ≤ t)
    (hj : j ∉ Icc 1 (m^6 / t)) (s : Finset ℕ) :
    coeffPair s j * (radius m ^ t) ^ j ≤
    exp (-(2*(m:ℝ))^2) * |coeffPair s j * (larger m ^ t) ^ j| := by
  by_cases h : j = 0
  · simp [h, coeffPair]
  have hj' : m ^ 6 ≤ t*j := by
    by_contra! h₀
    exact hj (mem_Icc.mpr ⟨Nat.pos_of_ne_zero h, (Nat.le_div_iff_mul_le ht).mpr
      (Nat.mul_comm t j ▸ h₀.le)⟩)
  rw [← pow_mul, ← pow_mul, abs_mul, abs_of_pos (pow_pos (larger_pos hm) _)]
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_of_pos (pow_pos (radius_pos hm) _), ← mul_assoc, mul_comm (exp _),
    mul_assoc]
  rw [mul_comm (exp _)]
  exact mul_le_mul_of_nonneg_left (exp_decay hm hj') (abs_nonneg _)

lemma tail_total {m t : ℕ} (hm : 2 ≤ m) (ht : 1 ≤ t) {s : Finset ℕ}
    (hp : HasSum (fun j : ℕ => coeffPair s j * (radius m ^ t) ^ j) (pair s (radius m ^ t)))
    (hg : Summable fun j : ℕ => |coeffPair s j * (larger m ^ t) ^ j|)
    (hb : ∑' j : ℕ, |coeffPair s j * (larger m ^ t) ^ j| ≤
        2 * exp ((1 - larger m ^ t)⁻¹ ^ 2) + 2) :
    pair s (radius m ^ t) ≤
      (∑ j ∈ Icc 1 (m^6 / t), coeffPair s j * (radius m ^ t) ^ j) + 4 := by
  let S := Icc 1 (m^6 / t)
  let f := fun j : ℕ => coeffPair s j * (radius m ^ t) ^ j
  let c := exp (-(2*(m:ℝ))^2)
  have hp' : HasSum (fun j => if j ∈ S then f j else 0) (∑ j ∈ S, f j) := by
    have aux : ∀ j ∉ S, (if j ∈ S then f j else 0) = 0 :=
      fun _ hn => if_neg hn
    have he : ∑ j ∈ S, (if j ∈ S then f j else 0) = ∑ j ∈ S, f j :=
      sum_congr rfl fun _ hj => if_pos hj
    rw [← he]
    exact hasSum_sum_of_ne_finset_zero aux
  refine (hasSum_le ?_ hp (hp'.add (hg.hasSum.mul_left c))).trans ?_
  · intro j
    by_cases hj : j ∈ S
    · rw [if_pos hj]
      exact le_add_of_nonneg_right (mul_nonneg (exp_pos _).le (abs_nonneg _))
    · rw [if_neg hj, zero_add]
      exact tail_term hm ht hj s
  · apply add_le_add_right
    refine (mul_le_mul_of_nonneg_left hb (exp_pos _).le).trans ?_
    have h := Real.exp_le_exp.mpr (larger_est hm ht)
    have h' := (Real.add_one_le_exp ((2*(m:ℝ))^2))
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    nlinarith [sq_nonneg (2*(m:ℝ))]

lemma sum_expand (N : ℕ) {t : ℕ} (ht : 1 ≤ t) (s : Finset ℕ) (r : ℝ) :
    ∑ j ∈ Icc 1 (N/t), coeffPair s j * (r ^ t) ^ j =
    ∑ n ∈ Icc 1 N, (if t ∣ n then coeffPair s (n/t) else 0) * r ^ n := by
  simp only [ite_mul, zero_mul, ← sum_filter]
  refine sum_bij' (fun j _ => t*j) (fun n _ => n/t) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    obtain ⟨hj1, hj2⟩ := mem_Icc.mp hj
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos ht hj1,
      (Nat.mul_comm j t) ▸ (Nat.le_div_iff_mul_le ht).mp hj2⟩, dvd_mul_right t j⟩
  · intro n hn
    obtain ⟨hn', hd⟩ := mem_filter.mp hn
    obtain ⟨hn1, hn2⟩ := mem_Icc.mp hn'
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn1 hd) ht, Nat.div_le_div_right hn2⟩
  · exact fun _ _ => Nat.mul_div_cancel_left _ ht
  · exact fun _ hn => Nat.mul_div_cancel' (mem_filter.mp hn).2
  · intro i hi
    rw [Nat.mul_div_cancel_left _ ht, pow_mul]

lemma section_sum (N : ℕ) (r : ℝ) :
    ∑ n ∈ Icc 1 N, sectionCoeff N n * r ^ n =
      ∑ t ∈ Icc 1 N, ∑ s ∈ (Nat.primesLE N).powerset,
        wt N t s * ∑ j ∈ Icc 1 (N/t), coeffPair s j * (r ^ t) ^ j := by
  simp only [sectionCoeff, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun t ht => ?_
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_expand N (mem_Icc.mp ht).1, mul_sum]
  exact sum_congr rfl fun _ _ => mul_assoc ..

end
end MeanGrowth

/- Coherence.lean -/

/-! The finite products give the normalized means through the cutoff. -/

namespace MeanGrowth
open Finset
noncomputable section

private lemma coeffPair_insert {p j : ℕ} {s : Finset ℕ}
    (hs : ∀ a ∈ s, Nat.Prime a) (hp : p.Prime) (hps : p ∉ s) (hj : j < p) :
    coeffPair (insert p s) j = coeffPair s j := by
  have he : Moeller.reduceUnit j (Moeller.F (insert p s)) =
      Moeller.reduceUnit j (Moeller.F s) := by
    rw [Moeller.add_prime hp hps hs, map_div, Moeller.high_shift hj hs, div_one]
  have hi := congrArg Inv.inv he
  rw [← map_inv, ← map_inv] at hi
  have h₁ := Moeller.coeff_cut (L := j) (a := (Moeller.F (insert p s)).val)
    (b := (Moeller.F s).val) (congrArg Units.val he)
  have h₂ := Moeller.coeff_cut (L := j) (a := ((Moeller.F (insert p s))⁻¹).val)
    (b := ((Moeller.F s)⁻¹).val) (congrArg Units.val hi)
  rw [coeffPair, coeffPair, Moeller.row, Moeller.row, h₁, h₂]

/-- When a prime enters the cutoff, each old support splits into two supports. -/
private lemma prob_insert {N : ℕ} {s : Finset ℕ}
    (hp : (N + 1).Prime) (hs : s ⊆ Nat.primesLE N) :
    prob (N + 1) s + prob (N + 1) (insert (N + 1) s) = prob N s := by
  have hN := Nat.notMem_primesLE N
  have hs' := notMem_mono hs hN
  have hd : N + 1 ∉ Nat.primesLE N \ s := fun hm => hN (mem_sdiff.mp hm).1
  have hp1 : ((N + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
  unfold prob denominator
  rw [Nat.primesLE_succ, if_pos hp, insert_sdiff_insert, sdiff_insert_of_notMem hN,
    insert_sdiff_of_notMem _ hs', prod_insert hN, prod_insert hd, ← add_div,
    ← add_one_mul, mul_div_mul_left _ _ hp1]

private lemma wt_insert {N t : ℕ} {s : Finset ℕ}
    (hp : (N + 1).Prime) (hs : s ⊆ Nat.primesLE N) (ht : t ≤ N) :
    wt (N + 1) t s + wt (N + 1) t (insert (N + 1) s) = wt N t s := by
  have hp' : N + 1 ∉ t.primeFactors := fun h =>
    (Nat.lt_succ_self N).not_ge ((Nat.le_of_mem_primeFactors h).trans ht)
  unfold wt
  simp only [subset_insert_iff_of_notMem hp']
  split
  · rw [← add_div, prob_insert hp hs]
  · rw [add_zero]

private lemma support_succ {N t j : ℕ} (ht : t ≤ N) (hj : j ≤ N) :
    (∑ s ∈ (Nat.primesLE (N + 1)).powerset, wt (N + 1) t s * coeffPair s j) =
      ∑ s ∈ (Nat.primesLE N).powerset, wt N t s * coeffPair s j := by
  rw [Nat.primesLE_succ]
  split
  · rename_i hp
    rw [sum_powerset_insert (Nat.notMem_primesLE N), ← sum_add_distrib]
    apply sum_congr rfl
    intro s hs
    have hs' := mem_powerset.mp hs
    have hpr : ∀ a ∈ s, Nat.Prime a := fun _ ha => Nat.prime_of_mem_primesLE (hs' ha)
    rw [coeffPair_insert hpr hp (notMem_mono hs' (Nat.notMem_primesLE N))
      (Nat.lt_succ_of_le hj), ← add_mul, wt_insert hp hs' ht]
  · rename_i hp
    simp only [wt, prob, denominator, Nat.primesLE_succ, if_neg hp]

private lemma support_eq {n N t : ℕ} (hnN : n ≤ N) (ht : t ≤ n) :
    (∑ s ∈ (Nat.primesLE N).powerset, wt N t s * coeffPair s (n / t)) =
      ∑ s ∈ (Nat.primesLE n).powerset, wt n t s * coeffPair s (n / t) := by
  induction N, hnN using Nat.le_induction with
  | base => rfl
  | succ N hN ih =>
    rw [support_succ (ht.trans hN) ((Nat.div_le_self n t).trans hN), ih]

private lemma sectionCoeff_divisors {N n : ℕ} (hn : 0 < n) (hnN : n ≤ N) :
    sectionCoeff N n =
      ∑ t ∈ n.divisors, ∑ s ∈ (Nat.primesLE N).powerset, wt N t s * coeffPair s (n / t) := by
  have hsub : n.divisors ⊆ Icc 1 N := by
    intro t ht
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors ht,
      (Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors ht)).trans hnN⟩
  rw [sectionCoeff, ← sum_subset hsub]
  · apply sum_congr rfl
    intro t ht
    simp only [if_pos (Nat.dvd_of_mem_divisors ht)]
  · intro t _ ht
    have hnd : ¬ t ∣ n := fun h => ht (Nat.mem_divisors.mpr ⟨h, hn.ne'⟩)
    simp [hnd]

private lemma support_normalized {n t : ℕ} (hn : 0 < n) (ht : t ∈ n.divisors) :
    (∑ s ∈ (Nat.primesLE n).powerset, wt n t s * coeffPair s (n / t)) =
      ∑ s ∈ (Nat.primesLE n).powerset with t.primeFactors ⊆ s,
        ((Moeller.weight n t s : ℝ) * (Moeller.row (n / t) s : ℝ)) /
          (2 * (n : ℝ) * denominator n) := by
  have ht0 := Nat.pos_of_mem_divisors ht
  have hd := Nat.dvd_of_mem_divisors ht
  have hj := Nat.div_pos (Nat.le_of_dvd hn hd) ht0
  have he : ((n / t : ℕ) : ℝ) * (t : ℝ) = n := by
    exact_mod_cast Nat.div_mul_cancel hd
  have hD : 0 < denominator n := prod_pos fun _ _ => by positivity
  rw [sum_filter]
  apply sum_congr rfl
  intro s _
  unfold wt
  split
  · rw [coeffPair, if_neg hj.ne', Moeller.weight, Nat.cast_mul, Nat.cast_prod, prob,
      ← he]
    field_simp
  · rw [zero_mul]

/-- For each positive degree through the cutoff, the finite coefficient equals the mean. -/
theorem sectionCoeff_eq {N n : ℕ} (hn : 0 < n) (hnN : n ≤ N) :
    sectionCoeff N n = e n := by
  rw [sectionCoeff_divisors hn hnN, e, Moeller.total]
  simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_natCast, sum_div]
  apply sum_congr rfl
  intro t ht
  rw [support_eq hnN (Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors ht))]
  exact support_normalized hn ht

end
end MeanGrowth

/- ComplexTransfer.lean -/

/-!
# Comparison of the complex aggregate and the first N normalized means

By @jorisesch with assistance from OpenAI Codex (GPT-6).
-/

namespace MeanGrowth
open Finset Real
noncomputable section

def CH (N : ℕ) (z : ℂ) : ℂ :=
  ∑ t ∈ Icc 1 N, ∑ s ∈ (Nat.primesLE N).powerset, (wt N t s : ℂ) * cpair s (z^t)

private def partialPair (N t : ℕ) (s : Finset ℕ) (z : ℂ) : ℂ :=
  ∑ j ∈ Icc 1 (N/t), (coeffPair s j : ℂ) * (z ^ t) ^ j

private lemma ctail_term {m t j : ℕ} (hm : 2 ≤ m) (ht : 1 ≤ t)
    {z : ℂ} (hz : ‖z‖ ≤ radius m) (hj : j ∉ Icc 1 (m^6 / t)) (s : Finset ℕ) :
    ‖(coeffPair s j : ℂ) * (z ^ t) ^ j‖ ≤
    exp (-(2*(m:ℝ))^2) * |coeffPair s j * (larger m ^ t) ^ j| := by
  by_cases h : j = 0
  · simp [h, coeffPair]
  have hj' : m ^ 6 ≤ t*j := by
    by_contra! h₀
    exact hj (mem_Icc.mpr ⟨Nat.pos_of_ne_zero h, (Nat.le_div_iff_mul_le ht).mpr
      ((Nat.mul_comm t j) ▸ h₀.le)⟩)
  rw [← pow_mul, ← pow_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    norm_pow, abs_mul, abs_of_pos (pow_pos (larger_pos hm) _), mul_left_comm, mul_comm (exp _)]
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg z) hz _).trans
    (exp_decay hm hj')) (abs_nonneg _)

private lemma scaled_sum {m t : ℕ} (hm : 2 ≤ m) (ht : 1 ≤ t)
    {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) :
    exp (-(2*(m:ℝ))^2) * (∑' j : ℕ, |coeffPair s j * (larger m ^ t) ^ j|) ≤ 4 := by
  have hb := pair_bound hs (pow_pos (larger_pos hm) t)
    (pow_lt_one₀ (larger_pos hm).le (larger_lt hm) (Nat.ne_of_gt ht))
  refine (mul_le_mul_of_nonneg_left hb (exp_pos _).le).trans ?_
  have h := Real.exp_le_exp.mpr (larger_est hm ht)
  have h' := Real.add_one_le_exp ((2*(m:ℝ))^2)
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  nlinarith [sq_nonneg (2*(m:ℝ))]

private lemma ctail_total {m t : ℕ} (hm : 2 ≤ m) (ht : 1 ≤ t)
    {z : ℂ} (hz : ‖z‖ ≤ radius m) {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) :
    ‖cpair s (z ^ t) - partialPair (m^6) t s z‖ ≤ 4 := by
  let S := Icc 1 (m^6 / t)
  let f := fun j : ℕ => (coeffPair s j : ℂ) * (z ^ t) ^ j
  have hp : HasSum f (cpair s (z^t)) := by
    apply cpair_sum hs
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (hz.trans_lt (radius_lt hm)) (Nat.ne_of_gt ht)
  have hq : HasSum (fun j => if j ∈ S then f j else 0) (partialPair (m^6) t s z) := by
    have he : ∑ j ∈ S, (if j ∈ S then f j else 0) = partialPair (m^6) t s z :=
      sum_congr rfl fun _ hj => if_pos hj
    rw [← he]
    exact hasSum_sum_of_ne_finset_zero fun _ hn => if_neg hn
  have hg := (pair_sum hs (pow_pos (larger_pos hm) t)
    (pow_lt_one₀ (larger_pos hm).le (larger_lt hm) (Nat.ne_of_gt ht))).summable.abs
  refine le_trans ?_ (scaled_sum hm ht hs)
  apply (hp.sub hq).norm_le_of_bounded (hg.hasSum.mul_left _)
  intro j
  by_cases hj : j ∈ S
  · rw [if_pos hj, sub_self, norm_zero]
    exact mul_nonneg (exp_pos _).le (abs_nonneg _)
  · rw [if_neg hj, sub_zero]
    exact ctail_term hm ht hz hj s

private lemma csum_expand (N : ℕ) {t : ℕ} (ht : 1 ≤ t) (s : Finset ℕ) (z : ℂ) :
    partialPair N t s z =
    ∑ n ∈ Icc 1 N, ((if t ∣ n then coeffPair s (n/t) else 0 : ℝ) : ℂ) * z ^ n := by
  unfold partialPair
  simp only [apply_ite Complex.ofReal, Complex.ofReal_zero, ite_mul, zero_mul, ← sum_filter]
  refine sum_bij' (fun j _ => t*j) (fun n _ => n/t) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    obtain ⟨hj1, hj2⟩ := mem_Icc.mp hj
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos ht hj1,
      (Nat.mul_comm j t) ▸ (Nat.le_div_iff_mul_le ht).mp hj2⟩, dvd_mul_right t j⟩
  · intro n hn
    obtain ⟨hn', hd⟩ := mem_filter.mp hn
    obtain ⟨hn1, hn2⟩ := mem_Icc.mp hn'
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn1 hd) ht, Nat.div_le_div_right hn2⟩
  · exact fun _ _ => Nat.mul_div_cancel_left _ ht
  · exact fun _ hn => Nat.mul_div_cancel' (mem_filter.mp hn).2
  · intro i hi
    rw [Nat.mul_div_cancel_left _ ht, pow_mul]

private lemma csection_sum (N : ℕ) (z : ℂ) :
    ∑ n ∈ Icc 1 N, (e n : ℂ) * z ^ n =
      ∑ t ∈ Icc 1 N, ∑ s ∈ (Nat.primesLE N).powerset,
        (wt N t s : ℂ) * partialPair N t s z := by
  trans ∑ n ∈ Icc 1 N, (sectionCoeff N n : ℂ) * z ^ n
  · apply sum_congr rfl
    intro n hn
    rw [sectionCoeff_eq (mem_Icc.mp hn).1 (mem_Icc.mp hn).2]
  simp only [sectionCoeff, Complex.ofReal_sum, Complex.ofReal_mul, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun t ht => ?_
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [csum_expand N (mem_Icc.mp ht).1, mul_sum]
  exact sum_congr rfl fun _ _ => mul_assoc ..

lemma CH_sub_le {m : ℕ} (hm : 2 ≤ m) {z : ℂ} (hz : ‖z‖ ≤ radius m) :
    ‖CH (m^6) z - ∑ n ∈ Icc 1 (m^6), (e n : ℂ) * z ^ n‖ ≤ (m:ℝ)^6 * 4 := by
  rw [csection_sum, CH, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _t ∈ Icc 1 (m^6), (4:ℝ) := by
      apply sum_le_sum
      intro t ht
      rw [← sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ s ∈ (Nat.primesLE (m^6)).powerset, wt (m^6) t s * 4 := by
          apply sum_le_sum
          intro s hs
          have hp : ∀ p ∈ s, Nat.Prime p := fun _ h =>
            Nat.prime_of_mem_primesLE (mem_powerset.mp hs h)
          rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (wt_nonneg _ _ _)]
          exact mul_le_mul_of_nonneg_left (ctail_total hm (mem_Icc.mp ht).1 hz hp)
            (wt_nonneg _ _ _)
        _ ≤ _ := by
          rw [← sum_mul]
          simpa only [one_mul] using mul_le_mul_of_nonneg_right
            (wt_sum (m^6) (mem_Icc.mp ht).1) (show (0:ℝ) ≤ 4 by norm_num)
    _ = _ := by simp [Nat.card_Icc]

theorem CH_le_sum {m : ℕ} (hm : 2 ≤ m) {z : ℂ} (hz : ‖z‖ ≤ radius m) :
    ‖CH (m^6) z‖ ≤ (∑ n ∈ Icc 1 (m^6), |e n| * radius m ^ n) + (m:ℝ)^6 * 4 := by
  let S := ∑ n ∈ Icc 1 (m^6), (e n : ℂ) * z ^ n
  have hS : ‖S‖ ≤ ∑ n ∈ Icc 1 (m^6), |e n| * radius m ^ n := by
    refine (norm_sum_le _ _).trans ?_
    apply sum_le_sum
    intro n _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz _) (abs_nonneg _)
  calc
    _ = ‖S + (CH (m^6) z - S)‖ := by rw [add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add hS (CH_sub_le hm hz))

end
end MeanGrowth

/- MeanLower.lean -/

/-!
A conditional theorem for the negative direction. The remaining analytic
hypothesis concerns explicit finite products and includes no bound on e.
-/

namespace MeanGrowth
open Finset
noncomputable section

def ComplexGap : Prop :=
  ∀ A : ℝ, ∃ m : ℕ, 2 ≤ m ∧ ∃ z : ℂ, ‖z‖ ≤ radius m ∧
    ‖CH (m^6) (radius m)‖ + A*(m:ℝ)^6 < ‖CH (m^6) z‖

lemma real_partial_le {m : ℕ} (hm : 2 ≤ m) :
    ∑ n ∈ Icc 1 (m^6), e n * radius m ^ n ≤
    ‖CH (m^6) (radius m)‖ + (m:ℝ)^6 * 4 := by
  let S := ∑ n ∈ Icc 1 (m^6), e n * radius m ^ n
  let z : ℂ := radius m
  have hz : ‖z‖ ≤ radius m := by
    simp [z, abs_of_pos (radius_pos hm)]
  have hdiff := CH_sub_le hm hz
  have he : (S : ℂ) = ∑ n ∈ Icc 1 (m^6), (e n : ℂ) * z ^ n := by
    unfold S z
    push_cast
    rfl
  rw [← he] at hdiff
  calc
    S ≤ ‖(S : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]; exact le_abs_self _
    _ = ‖CH (m^6) z - (CH (m^6) z - (S : ℂ))‖ := by rw [sub_sub_cancel]
    _ ≤ _ := (norm_sub_le ..).trans (add_le_add_right hdiff _)

lemma abs_partial_le {m : ℕ} (hm : 2 ≤ m) {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ n, -B ≤ e n) :
    ∑ n ∈ Icc 1 (m^6), |e n| * radius m ^ n ≤
    (∑ n ∈ Icc 1 (m^6), e n * radius m ^ n) + (m:ℝ)^6 * (2*B) := by
  have hB : (m:ℝ)^6 * (2*B) = ∑ _n ∈ Icc 1 (m^6), 2*B := by simp [Nat.card_Icc]
  rw [hB, ← sum_add_distrib]
  apply sum_le_sum
  intro n _
  have ha : |e n| ≤ e n + 2*B := abs_le.mpr (by constructor <;> linarith [h n])
  have hr := pow_le_one₀ (radius_pos hm).le (radius_lt hm).le (n := n)
  refine (mul_le_mul_of_nonneg_right ha (pow_nonneg (radius_pos hm).le n)).trans ?_
  rw [add_mul]
  exact add_le_add_right (mul_le_of_le_one_right (by positivity) hr) _

lemma below_global_of_gap (gap : ComplexGap) (B : ℝ) : ∃ n : ℕ, e n < B := by
  by_contra! h
  have hh : ∀ n, -|B| ≤ e n := fun n => (neg_abs_le B).trans (h n)
  obtain ⟨m,hm,z,hz,hlarge⟩ := gap (2*|B| + 8)
  have hc := CH_le_sum hm hz
  have ha := abs_partial_le hm (abs_nonneg B) hh
  have hr := real_partial_le hm
  linarith only [hlarge,hc,ha,hr]

theorem unbounded_below_of_gap (gap : ComplexGap) (B : ℝ) (K : ℕ) :
    ∃ n : ℕ, K ≤ n ∧ e n < B := by
  let s := (range K).image e
  obtain ⟨C,hC⟩ := s.finite_toSet.bddBelow
  obtain ⟨n,hn⟩ := below_global_of_gap gap (min B C)
  refine ⟨n, le_of_not_gt (fun h => ?_), hn.trans_le (min_le_left _ _)⟩
  exact (hn.trans_le (min_le_right _ _)).not_ge (hC (mem_image_of_mem _ (mem_range.mpr h)))

theorem divisor_below_of_gap (gap : ComplexGap) (B : ℝ) (K : ℕ) :
    ∃ n : ℕ, 2 ≤ n ∧ K ≤ n ∧ ∀ q : ℕ, q.Prime → n < q →
      (OMA.S_oeis_a086811_c2.b n q : ℝ) / (n * denominator n) < B := by
  obtain ⟨n,hn,he⟩ := unbounded_below_of_gap gap B (max 2 K)
  obtain ⟨hn₂, hnK⟩ := max_le_iff.mp hn
  refine ⟨n,hn₂,hnK, fun q hq hlt => ?_⟩
  rwa [← normalized_eq hn₂ hq hlt]

end
end MeanGrowth

#print axioms MeanGrowth.unbounded_below_of_gap
#print axioms MeanGrowth.divisor_below_of_gap

/- OddSplit.lean -/

/-!
# Separation of even and odd squarefree supports

By @jorisesch with assistance from OpenAI Codex (GPT-6).
-/

namespace MeanGrowth
open Finset
noncomputable section

def oddSum (N : ℕ) (z : ℂ) : ℂ :=
  ∑ s ∈ ((Nat.primesLE N).erase 2).powerset, (wt N 1 s : ℂ) * cpair s z

def repeated (N : ℕ) (z : ℂ) : ℂ :=
  ∑ t ∈ Icc 2 N, ∑ s ∈ (Nat.primesLE N).powerset, (wt N t s : ℂ) * cpair s (z ^ t)

private lemma odd_product {u : Finset ℕ} (hu : ∀ p ∈ u, Odd p) :
    Odd (∏ p ∈ u, p) := by
  induction u using Finset.induction_on with
  | empty => rw [prod_empty]; exact odd_one
  | @insert p u hp ih =>
    rw [prod_insert hp]
    exact (hu p (mem_insert_self _ _)).mul (ih fun q hq => hu q (mem_insert_of_mem hq))

private lemma double_factor {j : ℕ} (hj : Odd j) {z : ℂ} (hz : ‖z‖ < 1) (a : ℤ) :
    (1 - z ^ j) ^ a * (1 - z ^ (2 * j)) ^ (-a) = ((1 - (-z) ^ j) ^ a)⁻¹ := by
  have hn : 1 - z ^ j ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    have hlt : ‖z ^ j‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hz hj.pos.ne'
    rw [← he, norm_one] at hlt
    exact lt_irrefl _ hlt
  have hd : 1 - z ^ (2 * j) = (1 - z ^ j) * (1 + z ^ j) := by
    rw [Nat.mul_comm, pow_mul]
    ring
  rw [hj.neg_pow z, sub_neg_eq_add, hd, mul_zpow, zpow_neg, zpow_neg,
    ← mul_assoc, mul_inv_cancel₀ (zpow_ne_zero a hn), one_mul]

lemma cvalue_insert_two {s : Finset ℕ} (hs : ∀ p ∈ s, Odd p) {z : ℂ} (hz : ‖z‖ < 1) :
    cvalue (insert 2 s) z = (cvalue s (-z))⁻¹ := by
  have h2 : 2 ∉ s := fun h => (by decide : ¬ Odd (2 : ℕ)) (hs 2 h)
  unfold cvalue
  rw [prod_powerset_insert h2, ← prod_mul_distrib, ← prod_inv_distrib]
  apply prod_congr rfl
  intro u hu
  have hsub := mem_powerset.mp hu
  have h2u := notMem_mono hsub h2
  have hj := odd_product (u := u) (fun p h => hs p (hsub h))
  rw [prod_insert h2u, card_insert_of_notMem h2u, pow_succ, mul_neg_one,
    double_factor hj hz]

lemma cpair_insert_two {s : Finset ℕ} (hs : ∀ p ∈ s, Odd p) {z : ℂ} (hz : ‖z‖ < 1) :
    cpair (insert 2 s) z = cpair s (-z) := by
  rw [cpair, cpair, cvalue_insert_two hs hz, inv_inv, add_comm]

private lemma wt_insert_two {N : ℕ} (hN : 2 ≤ N) {s : Finset ℕ} (hs : 2 ∉ s) :
    wt N 1 (insert 2 s) = (1 / 2 : ℝ) * wt N 1 s := by
  have h2 : 2 ∈ Nat.primesLE N \ s :=
    mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hN, Nat.prime_two⟩, hs⟩
  simp only [wt, Nat.primeFactors_one, empty_subset, if_true, prob,
    sdiff_insert, ← mul_prod_erase _ (fun p : ℕ => (p : ℝ)) h2, Nat.cast_ofNat]
  ring

private lemma squarefree_split {N : ℕ} (hN : 2 ≤ N) {z : ℂ} (hz : ‖z‖ < 1) :
    (∑ s ∈ (Nat.primesLE N).powerset, (wt N 1 s : ℂ) * cpair s z) =
      oddSum N z + (1 / 2 : ℂ) * oddSum N (-z) := by
  have h2 : 2 ∈ Nat.primesLE N := Nat.mem_primesLE.mpr ⟨hN, Nat.prime_two⟩
  rw [← insert_erase h2, sum_powerset_insert (notMem_erase _ _), oddSum, oddSum, mul_sum]
  congr 1
  apply sum_congr rfl
  intro s hs
  have hsub := mem_powerset.mp hs
  have hs2 := notMem_mono hsub (notMem_erase _ _)
  have hodd : ∀ p ∈ s, Odd p := by
    intro p hp
    obtain ⟨hp2, hpN⟩ := mem_erase.mp (hsub hp)
    exact (Nat.prime_of_mem_primesLE hpN).odd_of_ne_two hp2
  rw [cpair_insert_two hodd hz, wt_insert_two hN hs2, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, mul_assoc]

/-- The squarefree orders split into odd supports and their doubles. -/
theorem CH_split {N : ℕ} (hN : 2 ≤ N) {z : ℂ} (hz : ‖z‖ < 1) :
    CH N z = oddSum N z + (1 / 2 : ℂ) * oddSum N (-z) + repeated N z := by
  have he : Icc 1 N = insert 1 (Icc 2 N) := by
    ext i
    simp only [mem_Icc, mem_insert]
    omega
  rw [CH, he, sum_insert (by simp), repeated]
  simp only [pow_one, squarefree_split hN hz]

end
end MeanGrowth

/- EighthTransfer.lean -/

/-! Exact separation of the analytic estimate from the coefficient argument. -/
namespace MeanGrowth
open Finset
noncomputable section

def PairCap (N lo : ℕ) (z : ℂ) (V : ℝ) : Prop :=
  ∀ t ∈ Icc lo N, ∀ s ∈ (Nat.primesLE N).powerset, ‖cpair s (z^t)‖ ≤ V

/-- The outstanding analytic estimate stated using finite products alone. -/
def EighthEstimate : Prop :=
  ∀ A : ℝ, ∃ (m : ℕ) (r V : ℝ), 2 ≤ m ∧ 0 < r ∧ r ≤ radius m ∧ 0 ≤ V ∧
    PairCap (m^6) 1 (radius m) V ∧
    PairCap (m^6) 2 (xi * (r : ℂ)) V ∧ PairCap (m^6) 2 (-(xi * (r : ℂ))) V ∧
    2 * (m:ℝ)^6 * (2 * V + A) < ‖oddSum (m^6) (xi * (r : ℂ))‖

lemma cap_sum {N lo : ℕ} (hl : 1 ≤ lo) {z : ℂ} {V : ℝ} (hv : 0 ≤ V)
    (hc : PairCap N lo z V) :
    ‖∑ t ∈ Icc lo N, ∑ s ∈ (Nat.primesLE N).powerset,
      (wt N t s : ℂ) * cpair s (z^t)‖ ≤ (N:ℝ) * V := by
  refine (norm_sum_le ..).trans ?_
  calc
    _ ≤ ∑ _t ∈ Icc lo N, V := by
      apply sum_le_sum
      intro t ht
      refine (norm_sum_le ..).trans ?_
      calc
        _ ≤ ∑ s ∈ (Nat.primesLE N).powerset, wt N t s * V := by
          refine sum_le_sum fun s hs => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (wt_nonneg ..)]
          exact mul_le_mul_of_nonneg_left (hc t ht s hs) (wt_nonneg ..)
        _ ≤ V := by
          rw [← sum_mul]
          exact mul_le_of_le_one_left hv (wt_sum N (hl.trans (mem_Icc.mp ht).1))
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, Nat.card_Icc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show N + 1 - lo ≤ N by omega)) hv

lemma split_norm {N : ℕ} (hN : 2 ≤ N) {z : ℂ} (hz : ‖z‖ < 1)
    {V : ℝ} (hv : 0 ≤ V) (hc : PairCap N 2 z V) :
    ‖oddSum N z‖ ≤ ‖CH N z‖ + ‖oddSum N (-z)‖ / 2 + (N:ℝ) * V := by
  have h₁ : ‖repeated N z‖ ≤ (N:ℝ) * V := cap_sum (by decide) hv hc
  have h₂ : oddSum N z = CH N z - (1 / 2 : ℂ) * oddSum N (-z) - repeated N z := by
    rw [CH_split hN hz]
    abel
  rw [h₂]
  refine (norm_sub_le ..).trans (add_le_add ?_ h₁)
  refine (norm_sub_le ..).trans (le_of_eq ?_)
  rw [norm_mul, norm_div, norm_one, Complex.norm_ofNat]
  ring

lemma large_angle {N : ℕ} (hN : 2 ≤ N) {z : ℂ} (hz : ‖z‖ < 1)
    {V A : ℝ} (hv : 0 ≤ V) (hc : PairCap N 2 z V) (hd : PairCap N 2 (-z) V)
    (ho : 2 * (N:ℝ) * (2 * V + A) < ‖oddSum N z‖) :
    (N:ℝ) * V + A * (N:ℝ) < ‖CH N z‖ ∨ (N:ℝ) * V + A * (N:ℝ) < ‖CH N (-z)‖ := by
  have h₁ := split_norm hN hz hv hc
  have h₂ := split_norm hN (z := -z) (by rwa [norm_neg]) hv hd
  rw [neg_neg] at h₂
  by_contra! h
  linarith only [h.1, h.2, h₁, h₂, ho]

theorem gap_of_eighth (he : EighthEstimate) : ComplexGap := by
  intro A
  obtain ⟨m,r,V,hm,hr,hrm,hv,hre,hc,hd,ho⟩ := he A
  let z := xi * (r:ℂ)
  have hz : ‖z‖ ≤ radius m := by
    simpa [z, norm_mul, xi_norm, abs_of_pos hr] using hrm
  have hN : 2 ≤ m^6 := hm.trans (Nat.le_self_pow (by decide) _)
  have hr' : ‖CH (m^6) (radius m)‖ ≤ ((m^6:ℕ):ℝ) * V :=
    cap_sum (by decide) hv hre
  have ho' : 2 * ((m^6:ℕ):ℝ) * (2 * V + A) < ‖oddSum (m^6) z‖ := by
    rw [Nat.cast_pow]
    exact ho
  refine ⟨m,hm,?_⟩
  rcases large_angle hN (hz.trans_lt (radius_lt hm)) hv hc hd ho' with h|h
  · refine ⟨z,hz,?_⟩
    rw [Nat.cast_pow] at h hr'
    exact lt_of_le_of_lt (add_le_add_left hr' _) h
  · refine ⟨-z,by rwa [norm_neg],?_⟩
    rw [Nat.cast_pow] at h hr'
    exact lt_of_le_of_lt (add_le_add_left hr' _) h

theorem below_of_eighth (he : EighthEstimate) (B : ℝ) (K : ℕ) :
    ∃ n : ℕ, K ≤ n ∧ e n < B := by
  exact unbounded_below_of_gap (gap_of_eighth he) B K

end
end MeanGrowth

#print axioms MeanGrowth.below_of_eighth

/- Relative.lean -/

namespace MeanGrowth
open Finset
noncomputable section

/-- Outstanding comparison of one weighted term with the complete odd sum.
The variable R sets m = 8 R² and N = m⁶. -/
def RelativeEstimate : Prop :=
  ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R →
    let m := 8 * R^2
    let N := m^6
    ∃ r V : ℝ, 0 < r ∧ 1 - 1 / (2 * (R:ℝ)^2) ≤ r ∧ r ≤ radius m ∧ 0 ≤ V ∧
      PairCap N 1 (radius m) V ∧
      PairCap N 2 (xi * (r:ℂ)) V ∧ PairCap N 2 (-(xi * (r:ℂ))) V ∧
      ∀ s ∈ ((Nat.primesLE N).erase 2).powerset,
        wt N 1 s * ‖cpair s (xi * (r:ℂ))‖ * (1 + V)^2 ≤ ‖oddSum N (xi * (r:ℂ))‖^2

private lemma scale_bound {R A V : ℝ} (hr : 2 ≤ R) (ha : A ≤ R) (hv : 0 ≤ V) :
    2 * (8 * R^2)^6 * (2*V + A) ≤ R^32 * (1+V) := by
  have hr0 : 0 ≤ R := by linarith
  have h8 : 8 ≤ R^3 := le_trans (by norm_num : (8:ℝ) ≤ 2^3) (by gcongr)
  have hm : (8 * R^2)^6 ≤ R^30 := calc
    _ ≤ (R^3 * R^2)^6 := by gcongr
    _ = R^30 := by ring
  have h₁ : 2 * V + A ≤ R * (1 + V) := by nlinarith
  calc
    _ ≤ 2 * (8 * R^2)^6 * (R * (1+V)) := by gcongr
    _ ≤ R * R^30 * (R * (1+V)) := by gcongr
    _ = _ := by ring

private lemma compare_square {R A V T U : ℝ} (hr : 2 ≤ R) (ha : A ≤ R) (hv : 0 ≤ V)
    (hu : 0 ≤ U) (ht : R^64 < T) (he : T * (1 + V)^2 ≤ U^2) :
    2 * (8 * R^2)^6 * (2*V + A) < U := by
  refine (scale_bound hr ha hv).trans_lt (lt_of_pow_lt_pow_left₀ 2 hu ?_)
  have ht' := mul_lt_mul_of_pos_right ht (by positivity : 0 < (1 + V)^2)
  rw [mul_pow, ← pow_mul]
  exact ht'.trans_le he

theorem eighth_of_relative (h : RelativeEstimate) : EighthEstimate := by
  intro A
  obtain ⟨R₀,hR₀⟩ := h
  obtain ⟨n,hn⟩ := exists_nat_gt A
  let k := max 64 (max n R₀)
  obtain ⟨R,s,hR,hk,hs,ht⟩ := large_preferred_term k
  have ha : A ≤ (R:ℝ) := hn.le.trans (by exact_mod_cast (show n ≤ R by omega))
  obtain ⟨r,V,hr,hl,hu,hv,hre,hc,hd,he⟩ := hR₀ R (by omega)
  have hm : 2 ≤ 8 * R^2 := by nlinarith
  refine ⟨8 * R^2,r,V,hm,hr,hu,hv,hre,hc,hd,?_⟩
  have hr' : (2:ℝ) ≤ R := by exact_mod_cast hR
  have hx : (R:ℝ)^64 ≤ (R:ℝ)^k := pow_le_pow_right₀ (by linarith) (le_max_left ..)
  push_cast
  exact compare_square hr' ha hv (norm_nonneg _) (hx.trans_lt (ht r hl
    (hu.trans (radius_lt hm).le))) (he s hs)

theorem below_of_relative (h : RelativeEstimate) (B : ℝ) (K : ℕ) :
    ∃ n : ℕ, K ≤ n ∧ e n < B := by
  exact below_of_eighth (eighth_of_relative h) B K

end
end MeanGrowth

#print axioms MeanGrowth.below_of_relative
