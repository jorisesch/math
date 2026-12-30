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

/- PrimeProduct.lean -/

/-! A lower bound on one reciprocal product, obtained using 42 primes
in successive dyadic intervals between k³ and k⁴. -/

namespace MeanGrowth
open Finset

private lemma prime_block (b : ℕ) (hb : 0 < b) (n : ℕ) :
    ∃ s : Finset ℕ, s.card = n ∧ ∀ p ∈ s, p.Prime ∧ b < p ∧ p ≤ 2^n * b := by
  induction n with
  | zero => exact ⟨∅, by simp⟩
  | succ n ih =>
    obtain ⟨s, hc, hs⟩ := ih
    obtain ⟨p, hp, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (2^n * b) (by positivity)
    have hnew : p ∉ s := fun h ↦ (not_le.mpr hlo) (hs p h).2.2
    have hbase : b ≤ 2^n * b := Nat.le_mul_of_pos_left b (by positivity)
    refine ⟨insert p s, by rw [card_insert_of_notMem hnew, hc], ?_⟩
    intro q hq
    rw [pow_succ', mul_assoc]
    rcases mem_insert.mp hq with rfl | hq
    · exact ⟨hp, hbase.trans_lt hlo, hhi⟩
    · exact ⟨(hs q hq).1, (hs q hq).2.1, (hs q hq).2.2.trans (hlo.le.trans hhi)⟩

private lemma power_half {m : ℕ} (hm : 1 < (m:ℝ)) :
    (1 - 1/(m:ℝ))^m ≤ 1/2 := by
  have hm' : 0 < (m:ℝ) := by linarith
  have hr : 0 ≤ 1 - 1/(m:ℝ) := sub_nonneg.mpr ((div_le_iff₀ hm').mpr (by linarith))
  have ht : 0 < 1/(m:ℝ) := by positivity
  have htwo : (2 : ℝ) ≤ (1 + 1/(m:ℝ))^m := by
    calc
      (2 : ℝ) = 1 + (m:ℝ) * (1/(m:ℝ)) := by field_simp; ring
      _ ≤ _ := one_add_mul_le_pow (by linarith) m
  have hid : (1 + 1/(m:ℝ)) * (1 - 1/(m:ℝ)) = 1 - (1/(m:ℝ))^2 := by ring
  have hmul : (1 + 1/(m:ℝ)) * (1 - 1/(m:ℝ)) ≤ 1 := by
    rw [hid]
    exact sub_le_self _ (sq_nonneg _)
  have h : 2 * (1 - 1/(m:ℝ))^m ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right htwo (pow_nonneg hr m)).trans ?_
    rw [← mul_pow]
    exact pow_le_one₀ (by positivity) hmul
  linarith

private lemma pair_lower {k m d : ℕ} (hk : 0 < k) (hm : 1 < (m:ℝ)) (hd : 0 < d)
    (hdm : d * k ≤ m) :
    (k:ℝ) ≤ (1 - (1 - 1/(m:ℝ))^d)⁻¹ := by
  have hm' : 0 < (m:ℝ) := by linarith
  have hk' : 0 < (k:ℝ) := by positivity
  have ht : 0 < 1/(m:ℝ) := by positivity
  have hr : 0 ≤ 1 - 1/(m:ℝ) := sub_nonneg.mpr ((div_le_iff₀ hm').mpr (by linarith))
  have hpos : 0 < 1 - (1 - 1/(m:ℝ))^d :=
    sub_pos.mpr (pow_lt_one₀ hr (by linarith) hd.ne')
  apply (le_inv_comm₀ hk' hpos).mpr
  have h := one_add_mul_le_pow (a := -(1/(m:ℝ))) (by linarith) d
  calc
    1 - (1 - 1/(m:ℝ))^d ≤ (d:ℝ) / m := by
      rw [sub_eq_add_neg 1 (1 / (m:ℝ)), div_eq_mul_one_div (d:ℝ)]
      linarith
    _ ≤ (k:ℝ)⁻¹ := by
      rw [← one_div, div_le_div_iff₀ hm' hk', one_mul]
      exact_mod_cast hdm

/-- Each pair gains a factor k. Singletons may cost a factor m.
We also allow a factor 2 for every subset. -/
private lemma factor_lower {k m d : ℕ} (j : ℕ) (hk : 0 < k) (hm : 1 < (m:ℝ))
    (hd : 0 < d) (hp : j = 2 → d * k ≤ m) (ht : 3 ≤ j → m ≤ d) :
    1/2 * (if j = 1 then (m:ℝ)⁻¹ else 1) * (if j = 2 then (k:ℝ) else 1) ≤
      ((1 - (1 - 1/(m:ℝ))^d) ^ ((-1 : ℤ)^j))⁻¹ := by
  have hm' : 0 < (m:ℝ) := by linarith
  have hr : 0 ≤ 1 - 1/(m:ℝ) := sub_nonneg.mpr ((div_le_iff₀ hm').mpr (by linarith))
  have hr' : 1 - 1/(m:ℝ) < 1 := sub_lt_self _ (by positivity)
  have hhalf : (1:ℝ)/2 ≤ 1 := by norm_num
  by_cases h1 : j = 1
  · subst j
    rw [if_pos rfl, if_neg (by decide : (1:ℕ) ≠ 2), mul_one, pow_one, zpow_neg_one, inv_inv]
    calc
      _ ≤ (m:ℝ)⁻¹ := mul_le_of_le_one_left (by positivity) hhalf
      _ ≤ _ := by
        have hh := pow_le_pow_of_le_one hr hr'.le hd
        rw [pow_one, one_div] at hh
        rw [one_div]
        linarith
  by_cases h2 : j = 2
  · rw [if_neg h1, if_pos h2, h2]
    norm_num only [neg_sq, one_pow, zpow_one, mul_one]
    exact (mul_le_of_le_one_left (by positivity) hhalf).trans (pair_lower hk hm hd (hp h2))
  rw [if_neg h1, if_neg h2, mul_one, mul_one]
  rcases Nat.even_or_odd j with he | ho
  · rw [he.neg_one_pow, zpow_one]
    refine hhalf.trans ((one_le_inv₀ (sub_pos.mpr (pow_lt_one₀ hr hr' hd.ne'))).mpr ?_)
    exact sub_le_self _ (pow_nonneg hr _)
  · rw [ho.neg_one_pow, zpow_neg_one, inv_inv]
    have hj : 3 ≤ j := by obtain ⟨t, ht⟩ := ho; omega
    have hh := (pow_le_pow_of_le_one hr hr'.le (ht hj)).trans (power_half hm)
    linarith

private lemma subset_bounds {k : ℕ} (hk : 0 < k) {u : Finset ℕ}
    (hu : ∀ p ∈ u, k^3 ≤ p ∧ p ≤ k^4) :
    0 < ∏ p ∈ u, p ∧ (u.card = 2 → (∏ p ∈ u, p) * k ≤ k^9) ∧
      (3 ≤ u.card → k^9 ≤ ∏ p ∈ u, p) := by
  have hlo : (k^3)^u.card ≤ ∏ p ∈ u, p :=
    Finset.pow_card_le_prod u id (k^3) fun p hp ↦ (hu p hp).1
  refine ⟨lt_of_lt_of_le (by positivity) hlo, ?_, ?_⟩
  · intro h
    have hhi : (∏ p ∈ u, p) ≤ (k^4)^u.card :=
      Finset.prod_le_pow_card u id (k^4) fun p hp ↦ (hu p hp).2
    rw [h] at hhi
    refine (Nat.mul_le_mul_right k hhi).trans ?_
    rw [← pow_mul, ← pow_succ]
  · intro h
    rw [← pow_mul] at hlo
    exact (Nat.pow_le_pow_right hk (by omega)).trans hlo

private lemma card_prod (s : Finset ℕ) (n : ℕ) (a : ℝ) :
    (∏ u ∈ s.powerset, if u.card = n then a else 1) = a^(s.card.choose n) := by
  rw [← prod_filter (fun u : Finset ℕ ↦ u.card = n) (fun _ ↦ a),
      ← powersetCard_eq_filter, prod_const, card_powersetCard]

private lemma inverse_bound {k : ℕ} (hk : 1 < k) {s : Finset ℕ}
    (hs : ∀ p ∈ s, k^3 ≤ p ∧ p ≤ k^4) :
    (1/2:ℝ)^(2^s.card) * ((↑(k^9 : ℕ):ℝ)⁻¹)^s.card * (k:ℝ)^(s.card.choose 2) ≤
      (value s (1 - 1/(↑(k^9 : ℕ):ℝ)))⁻¹ := by
  have hpos : 0 < k := by omega
  have hm : 1 < (↑(k^9 : ℕ):ℝ) := by
    exact_mod_cast hk.trans_le (Nat.le_self_pow (by decide : 9 ≠ 0) k)
  rw [value, ← prod_inv_distrib]
  calc
    _ = ∏ u ∈ s.powerset, 1/2 * (if u.card = 1 then (↑(k^9 : ℕ):ℝ)⁻¹ else 1) *
        (if u.card = 2 then (k:ℝ) else 1) := by
      rw [prod_mul_distrib, prod_mul_distrib, prod_const, card_powerset, card_prod, card_prod,
          Nat.choose_one_right]
    _ ≤ _ := by
      refine prod_le_prod (fun u hu ↦ ?_) ?_
      · split_ifs <;> positivity
      · intro u hu
        obtain ⟨hd, hp, ht⟩ := subset_bounds hpos (u := u)
          (fun p h ↦ hs p (mem_powerset.mp hu h))
        exact factor_lower u.card hpos hm hd hp ht

/-- The net exponent of k after paying every cost is 861 − 9·42 − 4·42 − 9·30 = 45. -/
private lemma growth_bound {A C x : ℝ} (hx : 1 ≤ x) (hc : 0 < C) (ha : |A| < C * x) :
    |A| * (x^9)^30 * (x^4)^42 < C * ((x^9)⁻¹)^42 * x^861 := by
  have hx' : 0 < x := by linarith
  have ha' : |A| < C * x^45 := by
    refine ha.trans_le (mul_le_mul_of_nonneg_left ?_ hc.le)
    simpa using (pow_le_pow_right₀ hx (by decide : 1 ≤ 45))
  rw [inv_pow, ← div_eq_mul_inv, div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
  calc
    _ < (C * x^45) * (x^9)^30 * (x^4)^42 * (x^9)^42 := by
      apply mul_lt_mul_of_pos_right _ (by positivity)
      apply mul_lt_mul_of_pos_right _ (by positivity)
      exact mul_lt_mul_of_pos_right ha' (by positivity)
    _ = _ := by ring

private lemma large_block (k : ℕ) (hk : 2^42 ≤ k) :
    ∃ s : Finset ℕ, s.card = 42 ∧ s ⊆ Nat.primesLE ((k^9)^6) ∧
      ∀ p ∈ s, k^3 ≤ p ∧ p ≤ k^4 := by
  have hk' : 0 < k := lt_of_lt_of_le (by positivity) hk
  obtain ⟨s, hc, hs⟩ := prime_block (k^3) (by positivity) 42
  have h4 : ∀ p ∈ s, p ≤ k^4 := by
    intro p hp
    rw [pow_succ' k 3]
    exact (hs p hp).2.2.trans (Nat.mul_le_mul_right _ hk)
  refine ⟨s, hc, ?_, fun p hp ↦ ⟨(hs p hp).2.1.le, h4 p hp⟩⟩
  intro p hp
  refine Nat.mem_primesLE.mpr ⟨(h4 p hp).trans ?_, (hs p hp).1⟩
  rw [← pow_mul]
  exact Nat.pow_le_pow_right hk' (by decide)

/-- A prime support with a large reciprocal value on the positive real axis. -/
theorem large_product (A : ℝ) : ∃ m : ℕ, 2 ≤ m ∧ ∃ s : Finset ℕ,
    s ⊆ Nat.primesLE (m^6) ∧ A * (m:ℝ)^30 * (∏ p ∈ s, (p:ℝ)) <
      (value s (1 - 1/(m:ℝ)))⁻¹ := by
  let C : ℝ := (1/2:ℝ)^(2^42 : ℕ)
  have hC : 0 < C := pow_pos (by norm_num : (0:ℝ) < 1/2) _
  obtain ⟨k, h⟩ := exists_nat_gt (max ((2:ℝ)^42) (|A| / C))
  obtain ⟨hk, ha⟩ := max_lt_iff.mp h
  have hk' : 2^42 ≤ k := by exact_mod_cast hk.le
  have hx : 1 < k := lt_of_lt_of_le (by decide) hk'
  have ha' : |A| < C * k := by rw [mul_comm]; exact (div_lt_iff₀ hC).mp ha
  obtain ⟨s, hc, hsub, hs⟩ := large_block k hk'
  refine ⟨k^9, Nat.le_trans hx (Nat.le_self_pow (by decide) k), s, hsub, ?_⟩
  have hprod : (∏ p ∈ s, (p:ℝ)) ≤ ((k:ℝ)^4)^42 := by
    have hb := prod_le_pow_card s id (k^4) (fun p hp ↦ (hs p hp).2)
    rw [hc] at hb
    rw [← Nat.cast_prod (fun p ↦ p)]
    exact_mod_cast hb
  have hinv := inverse_bound hx hs
  have hn : Nat.choose 42 2 = 861 := by rw [Nat.choose_two_right]
  rw [hc, hn, Nat.cast_pow] at hinv
  rw [Nat.cast_pow]
  calc
    _ ≤ |A| * ((k:ℝ)^9)^30 * ((k:ℝ)^4)^42 := by
      exact mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
        hprod (prod_nonneg fun _ _ ↦ by positivity) (by positivity)
    _ < _ := (growth_bound (by exact_mod_cast hx.le) hC ha').trans_le hinv

end MeanGrowth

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

/- MeanUpper.lean -/

namespace MeanGrowth
open Finset Real
noncomputable section

lemma one_tail {m t : ℕ} (hm : 2 ≤ m) (ht : 1 ≤ t) {s : Finset ℕ}
    (hs : ∀ p ∈ s, Nat.Prime p) :
    pair s (radius m ^ t) ≤
      (∑ j ∈ Icc 1 (m^6 / t), coeffPair s j * (radius m ^ t) ^ j) + 4 := by
  have hr := pow_pos (radius_pos hm) t
  have hr' := pow_lt_one₀ (radius_pos hm).le (radius_lt hm) (Nat.ne_of_gt ht)
  have hy := pow_pos (larger_pos hm) t
  have hy' := pow_lt_one₀ (larger_pos hm).le (larger_lt hm) (Nat.ne_of_gt ht)
  exact tail_total hm ht (pair_sum hs hr hr') (pair_sum hs hy hy').summable.abs
    (pair_bound hs hy hy')

lemma H_le_sum {m : ℕ} (hm : 2 ≤ m) :
    H (m^6) (radius m) ≤ (∑ n ∈ Icc 1 (m^6), e n * radius m ^ n) + (m:ℝ)^6 * 4 := by
  have he : (∑ n ∈ Icc 1 (m^6), e n * radius m ^ n) =
      ∑ n ∈ Icc 1 (m^6), sectionCoeff (m^6) n * radius m ^ n := by
    apply sum_congr rfl
    intro n hn
    rw [sectionCoeff_eq (mem_Icc.mp hn).1 (mem_Icc.mp hn).2]
  have h4 : (m:ℝ)^6 * 4 = ∑ _t ∈ Icc 1 (m^6), (4:ℝ) := by simp [Nat.card_Icc]
  rw [he, section_sum, h4, ← sum_add_distrib]
  refine sum_le_sum fun t ht => ?_
  have ht' := (mem_Icc.mp ht).1
  refine le_trans (b := _ + (∑ s ∈ (Nat.primesLE (m^6)).powerset, wt (m^6) t s) * 4) ?_
    (add_le_add_right (mul_le_of_le_one_left (by norm_num) (wt_sum _ ht')) _)
  rw [sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun s hs => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (one_tail hm ht' fun p h =>
    Nat.prime_of_mem_primesLE (mem_powerset.mp hs h)) (wt_nonneg ..)

lemma H_le_of_bound {m : ℕ} (hm : 2 ≤ m) {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ n, e n ≤ B) : H (m^6) (radius m) ≤ (m:ℝ)^6 * (B + 4) := by
  refine (H_le_sum hm).trans ?_
  rw [mul_add]
  refine add_le_add_left ?_ _
  calc
    _ ≤ ∑ _i ∈ Icc 1 (m^6), B := by
      refine sum_le_sum fun i _ => ?_
      exact (mul_le_mul_of_nonneg_right (h i) (pow_nonneg (radius_pos hm).le i)).trans
        (mul_le_of_le_one_right hb (pow_le_one₀ (radius_pos hm).le (radius_lt hm).le))
    _ = _ := by simp [Nat.card_Icc]

lemma poly_estimate {x P B : ℝ} (hx : 1 ≤ x) (hp : 1 ≤ P) (hb : 0 ≤ B) :
    2 + 2 * ((x^6 + 1)*P) * (x^6 * (B+4)) ≤ (4*(B+4)+2)*x^30*P := by
  have hx' : 0 ≤ x := by linarith
  have hp' : 0 ≤ P := by linarith
  have h₁ := one_le_pow₀ (n := 30) hx
  have h₂ := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hx (by decide : 12 ≤ 30)) (show 0 ≤ (B+4) * P by positivity)
  have h₃ := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hx (by decide : 6 ≤ 30)) (show 0 ≤ (B+4) * P by positivity)
  have h₄ := one_le_mul_of_one_le_of_one_le h₁ hp
  linarith only [h₂,h₃,h₄]

lemma above_global (B : ℝ) : ∃ n : ℕ, B < e n := by
  by_contra! h
  let b₀ := max B 0
  have hb : 0 ≤ b₀ := le_max_right _ _
  obtain ⟨m,hm,s,hs,hlarge⟩ := large_product (4*(b₀+4)+2)
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hN : 1 ≤ m^6 := one_le_pow₀ (by omega)
  have hp : 1 ≤ ∏ p ∈ s, (p:ℝ) :=
    one_le_prod (fun p hps => by exact_mod_cast (Nat.prime_of_mem_primesLE (hs hps)).one_le)
  have hi := inv_le_H hN hs (radius_pos hm) (radius_lt hm)
  rw [Nat.cast_pow] at hi
  have hh := H_le_of_bound hm hb (fun n => (h n).trans (le_max_left B 0))
  apply hlarge.not_ge
  refine hi.trans (le_trans ?_ (poly_estimate hm' hp hb))
  gcongr

theorem unbounded_above (B : ℝ) (K : ℕ) : ∃ n : ℕ, K ≤ n ∧ B < e n := by
  let s := (range K).image e
  obtain ⟨C,hC⟩ := s.finite_toSet.bddAbove
  obtain ⟨n,hn⟩ := above_global (max B C)
  refine ⟨n, le_of_not_gt (fun h => ?_), (le_max_left _ _).trans_lt hn⟩
  exact ((le_max_right _ _).trans_lt hn).not_ge (hC (mem_image_of_mem _ (mem_range.mpr h)))

theorem divisor_above (B : ℝ) (K : ℕ) : ∃ n : ℕ, 2 ≤ n ∧ K ≤ n ∧
    ∀ q : ℕ, q.Prime → n < q →
      B < (OMA.S_oeis_a086811_c2.b n q : ℝ) / (n * denominator n) := by
  obtain ⟨n,hn,he⟩ := unbounded_above B (max 2 K)
  obtain ⟨hn₂, hnK⟩ := max_le_iff.mp hn
  refine ⟨n,hn₂,hnK, fun q hq hlt => ?_⟩
  rwa [← normalized_eq hn₂ hq hlt]

end
end MeanGrowth

#print axioms MeanGrowth.unbounded_above
#print axioms MeanGrowth.divisor_above
