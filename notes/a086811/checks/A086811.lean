import OMAStatements.S_oeis_a086811_c2

/-!
# A086811-C2. Reduction of a counterexample to one explicit finite sum

The identity twice_b applies for every admissible n and q. It removes q, the
cyclotomic polynomials, and repeated prime factors. The numerical evaluation
of scan 3076 is external. The final theorem is conditional on its sign.
-/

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

theorem negative_iff {q : ℕ} (hq : q.Prime) (h : 3076 < q) :
    b 3076 q < 0 ↔ total 3076 < 0 := by
  rw [← twice_b (by decide : 2 ≤ 3076) hq h]
  constructor <;> intro h₁ <;> linarith

/-- A certificate for the finite sign would refute the exact upstream proposition. -/
theorem refute_of_negative (h : total 3076 < 0) :
    ¬ (type_of% @OMA.S_oeis_a086811_c2.main) := by
  intro proposed
  have hq : Nat.Prime 3079 := by norm_num
  exact ((negative_iff hq (by decide)).mpr h).not_ge
    (proposed 3076 3079 (by decide) hq (by decide))

/-! A smaller finite expression. Only subsets of primes with square at most L are enumerated. -/

def cost (t p : ℕ) : ℕ := if p ∈ t.primeFactors then 0 else p

def part (L t : ℕ) (s u : Finset ℕ) (z : ℤ) : ℚ :=
  coeff L ((F s ^ z).val *
    ∏ p ∈ u, ((shift p (F s) ^ (-z)).val + (cost t p : PowerSeries ℚ)))

def compressed (L t : ℕ) (a u : Finset ℕ) : ℚ :=
  ∑ s ∈ a.powerset, (↑L * (∏ p ∈ a \ s, (cost t p : ℚ))) *
    (part L t s u 1 + part L t s u (-1))

def scan (n : ℕ) : ℚ :=
  ∑ t ∈ n.divisors,
    let u := (Nat.primesLE n).filter (fun p => n / t < p*p)
    compressed (n / t) t (Nat.primesLE n \ u) u

lemma split_subsets {a u : Finset ℕ} (hd : Disjoint u a) (g : Finset ℕ → ℚ) :
    (∑ r ∈ (u ∪ a).powerset, g r) = ∑ s ∈ a.powerset, ∑ v ∈ u.powerset, g (v ∪ s) := by
  rw [← sum_product a.powerset u.powerset (fun x => g (x.2 ∪ x.1))]
  symm
  refine sum_bij' (fun x _ => x.2 ∪ x.1) (fun r _ => (r ∩ a, r ∩ u))
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x hx
    simp only [mem_product, mem_powerset] at hx
    exact mem_powerset.mpr (union_subset_union hx.2 hx.1)
  · intro r _
    simp [inter_subset_right]
  · rintro ⟨s,v⟩ h
    simp only [mem_product, mem_powerset] at h
    have h₁ := disjoint_left.mp hd
    apply Prod.ext <;> ext p <;> simp only [mem_inter, mem_union] <;> grind
  · intro r hr
    have hr' := mem_powerset.mp hr
    ext p
    simp only [mem_inter, mem_union]
    have aux : p ∈ r → p ∈ u ∪ a := fun hp => hr' hp
    simp only [mem_union] at aux
    tauto

lemma split_cost {a u v s : Finset ℕ} (hd : Disjoint u a) (hs : s ⊆ a) (hv : v ⊆ u)
    (t : ℕ) : (∏ p ∈ (u ∪ a) \ (v ∪ s), (cost t p : ℚ)) =
      (∏ p ∈ u \ v, (cost t p : ℚ)) * ∏ p ∈ a \ s, (cost t p : ℚ) := by
  have h : (u ∪ a) \ (v ∪ s) = (u \ v) ∪ (a \ s) := by
    have h₁ := disjoint_left.mp hd
    ext p
    simp only [mem_sdiff, mem_union]
    grind
  rw [h, prod_union (Disjoint.mono sdiff_subset sdiff_subset hd)]

lemma forced {P : Finset ℕ} {t : ℕ} (h : t.primeFactors ⊆ P) (s : Finset ℕ) :
    (∏ p ∈ P \ s, (cost t p : ℚ)) =
      if t.primeFactors ⊆ s then ((∏ p ∈ P \ s, p : ℕ) : ℚ) else 0 := by
  split
  · rename_i hsub
    rw [Nat.cast_prod]
    apply prod_congr rfl
    intro p hp
    rw [cost, if_neg (show p ∉ t.primeFactors from
      fun ha => (mem_sdiff.mp hp).2 (hsub ha))]
  · rename_i hsub
    obtain ⟨p, hpt, hn⟩ := Finset.not_subset.mp hsub
    exact prod_eq_zero (mem_sdiff.mpr ⟨h hpt, hn⟩) (by simp [cost, hpt])

lemma const_coeff_product (j : ℕ) (f : PowerSeries ℚ) (v : Finset ℕ) (t : ℕ) :
    coeff j (f * ∏ p ∈ v, (cost t p : PowerSeries ℚ)) =
      coeff j f * ∏ p ∈ v, (cost t p : ℚ) := by
  have h : (∏ p ∈ v, (cost t p : PowerSeries ℚ)) =
      C (∏ p ∈ v, (cost t p : ℚ)) := by rw [map_prod]; simp
  rw [h, coeff_mul_C]

lemma part_sum {L : ℕ} {s u : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p)
    (hu : ∀ p ∈ u, Nat.Prime p) (hd : Disjoint u s)
    (h : ∀ p ∈ u, L < p*p) (t : ℕ) :
    part L t s u 1 + part L t s u (-1) =
      ∑ v ∈ u.powerset, row L (v ∪ s) * ∏ p ∈ u \ v, (cost t p : ℚ) := by
  have hpq : ∀ p ∈ u, ∀ q ∈ u, p ≠ q → L < p*q := by
    intro p hp q hq _
    rcases le_total p q with hh | hh
    · exact lt_of_lt_of_le (h p hp) (Nat.mul_le_mul_left p hh)
    · exact lt_of_lt_of_le (h q hq) (Nat.mul_le_mul_right q hh)
  unfold part
  rw [grouped hs hu hd hpq, grouped hs hu hd hpq, map_sum, map_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  rw [const_coeff_product, const_coeff_product, ← add_mul]
  simp [row]

lemma compressed_eq {L t : ℕ} {a u : Finset ℕ} (ha : ∀ p ∈ a, Nat.Prime p)
    (hu : ∀ p ∈ u, Nat.Prime p) (hd : Disjoint u a)
    (h : ∀ p ∈ u, L < p*p) :
    compressed L t a u =
      ∑ r ∈ (u ∪ a).powerset, (↑L * (∏ p ∈ (u ∪ a) \ r, (cost t p : ℚ))) * row L r := by
  rw [split_subsets hd, compressed]
  apply sum_congr rfl
  intro s hs
  have hs' := mem_powerset.mp hs
  have hp : ∀ p ∈ s, Nat.Prime p := fun p hp => ha p (hs' hp)
  rw [part_sum hp hu (Disjoint.mono_right hs' hd) h, mul_sum]
  apply sum_congr rfl
  intro v hv
  rw [split_cost hd hs' (mem_powerset.mp hv)]
  ring

lemma all_choices {n t : ℕ} (ht : t ∈ n.divisors) :
    (∑ s ∈ (Nat.primesLE n).powerset, (↑(n / t) * (∏ p ∈ Nat.primesLE n \ s,
      (cost t p : ℚ))) * row (n / t) s) =
    ∑ s ∈ (Nat.primesLE n).powerset with t.primeFactors ⊆ s,
      (weight n t s : ℚ) * row (n / t) s := by
  have h : t.primeFactors ⊆ Nat.primesLE n := by
    intro p hp
    have hpn := (Nat.dvd_of_mem_primeFactors hp).trans (Nat.dvd_of_mem_divisors ht)
    exact Nat.mem_primesLE.mpr
      ⟨Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisors ht)) hpn,
        Nat.prime_of_mem_primeFactors hp⟩
  rw [sum_filter]
  apply sum_congr rfl
  intro s _
  rw [forced h]
  split <;> simp [weight]

theorem scan_eq_total (n : ℕ) : scan n = total n := by
  unfold scan total
  apply sum_congr rfl
  intro t ht
  let u := (Nat.primesLE n).filter (fun p => n / t < p*p)
  have hsub : u ⊆ Nat.primesLE n := filter_subset _ _
  have hu : ∀ p ∈ u, Nat.Prime p := fun _ hp => Nat.prime_of_mem_primesLE (hsub hp)
  have ha : ∀ p ∈ Nat.primesLE n \ u, Nat.Prime p := fun _ hp =>
    Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1
  have hh : ∀ p ∈ u, n / t < p*p := fun _ hp => (mem_filter.mp hp).2
  rw [compressed_eq ha hu disjoint_sdiff hh, union_sdiff_of_subset hsub, all_choices ht]

theorem twice_b_scan {n q : ℕ} (hn : 2 ≤ n) (hq : q.Prime) (h : n < q) :
    2 * b n q = scan n := by
  rw [scan_eq_total, twice_b hn hq h]

/-- The remaining hypothesis concerns just the compressed finite calculation. -/
theorem refute_of_scan (h : scan 3076 < 0) :
    ¬ (type_of% @OMA.S_oeis_a086811_c2.main) := by
  rw [scan_eq_total] at h
  exact refute_of_negative h

end
end Moeller

