/-
Kaplan's lemma rewritten so that q, r and k enter only through a few residues and two
rational numbers X = α/q and Y = b/q (notes/lean-proven-bounds, appendix on M(p)).
-/
import Math.NumberTheory.Cyclotomic.M17.Kaplan

open Polynomial Finset

namespace M17

/-- `z mod p` for a rational `z`, in `[0, p)`. -/
def qmod (p : ℕ) (z : ℚ) : ℚ := z - p * ⌊z / p⌋

/-- t_{ih} = (X − iY − hv) mod p. -/
def tv (p : ℕ) (X Y : ℚ) (v i h : ℕ) : ℚ := qmod p (X - i * Y - h * v)

/-- j_{ih} = (u(a − iv) − hv) mod p. -/
def jj (p u v a i h : ℕ) : ℕ := (((u : ℤ) * ((a : ℤ) - i * v) - h * v) % p).toNat

/-- j'_{ih} = (j_{ih} − u) mod p. -/
def jp (p u v a i h : ℕ) : ℕ := (((jj p u v a i h : ℤ) - u) % p).toNat

/-- the weight [⌊t⌋ ≥ j] − [⌊t⌋ ≥ j']. -/
def wt (p u v a i h : ℕ) (fl : ℤ) : ℤ :=
  (if (jj p u v a i h : ℤ) ≤ fl then 1 else 0) - (if (jp p u v a i h : ℤ) ≤ fl then 1 else 0)

/-- the signed, gated sum of formula (*). -/
def F (p u v a : ℕ) (X Y G : ℚ) : ℤ :=
  ∑ h ∈ range 2, ∑ i ∈ range p,
    (-1) ^ h * (if tv p X Y v i h ≤ G then wt p u v a i h ⌊tv p X Y v i h⌋ else 0)

/-- q⁻¹ mod p as a natural number. -/
def inv (p q : ℕ) : ℕ := ((q : ZMod p)⁻¹).val

/-- b = r⁻¹ mod pq. -/
def bq (p q r : ℕ) : ℕ := ((r : ZMod (p * q))⁻¹).val

/-- α = k b mod pq. -/
def alpha (p q r k : ℕ) : ℕ := (k * bq p q r) % (p * q)

lemma qmod_intCast_div (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (z : ℤ) :
    qmod p ((z : ℚ) / q) = ((z % ((p * q : ℕ) : ℤ) : ℤ) : ℚ) / q := by
  unfold qmod
  have hfl : ⌊(z : ℚ) / q / p⌋ = z / ((p * q : ℕ) : ℤ) := by
    rw [div_div, show (q : ℚ) * p = ((p * q : ℕ) : ℚ) by push_cast; ring]
    exact Rat.floor_intCast_div_natCast z (p * q)
  rw [hfl, Int.emod_def]
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  push_cast
  field_simp

lemma floor_natCast_div (f q : ℕ) : ⌊(f : ℚ) / q⌋ = ((f / q : ℕ) : ℤ) := by
  rw [Rat.floor_natCast_div_natCast]; push_cast; rfl

/-- Lam–Leung in residue form: `g ∈ ℕp + ℕq` iff `J q ≤ g`, where `J ≡ g q⁻¹ (mod p)`. -/
lemma rep_iff (p q : ℕ) [Fact p.Prime] (hq : (q : ZMod p) ≠ 0) (g J : ℕ) (hJ : J < p)
    (hJg : (J : ZMod p) * q = g) :
    (∃ j, j < p ∧ j * q ≤ g ∧ p ∣ g - j * q) ↔ J * q ≤ g := by
  constructor
  · rintro ⟨j, hj, hle, hd⟩
    have h1 : ((g - j * q : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hd
    rw [Nat.cast_sub hle, sub_eq_zero] at h1
    push_cast at h1
    have h2 : (j : ZMod p) = J := mul_right_cancel₀ hq (by rw [hJg, h1])
    have h3 : j = J := by
      have := (ZMod.natCast_eq_natCast_iff' j J p).1 h2
      rwa [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hJ] at this
    rw [← h3]; exact hle
  · intro h
    refine ⟨J, hJ, h, (ZMod.natCast_eq_zero_iff _ _).1 ?_⟩
    rw [Nat.cast_sub h, sub_eq_zero]
    push_cast
    exact hJg.symm

/-- the coefficient of Φ_pq at `f < pq` as a difference of two floor tests. -/
lemma coeff_pq_eq (p q : ℕ) [hp : Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q) (f : ℕ)
    (hf : f < p * q) (J J' : ℕ) (hJ : J < p) (hJ' : J' < p) (hJf : (J : ZMod p) * q = f)
    (hJ'f : (J' : ZMod p) * q = f - 1) :
    (cyclotomic (p * q) ℤ).coeff f =
      (if (J : ℤ) ≤ ((f / q : ℕ) : ℤ) then 1 else 0) -
        (if (J' : ℤ) ≤ ((f / q : ℕ) : ℤ) then 1 else 0) := by
  have hq0 : (q : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact hpq ((Nat.prime_dvd_prime_iff_eq hp.out (Fact.out : q.Prime)).1 h)
  have hqpos : 0 < q := (Fact.out : q.Prime).pos
  rw [cyclotomic_pq_coeff_eq_rep p q hpq f hf]
  have eA := rep_iff p q hq0 f J hJ hJf
  have e1 : (J : ℤ) ≤ ((f / q : ℕ) : ℤ) ↔ J * q ≤ f := by
    rw [Nat.cast_le, Nat.le_div_iff_mul_le hqpos]
  have hne : J' * q ≠ f := by
    intro h
    have : ((J' * q : ℕ) : ZMod p) = f := by rw [h]
    push_cast at this
    rw [hJ'f] at this
    have h1 : (1 : ZMod p) = 0 := by linear_combination -this
    exact one_ne_zero h1
  have e2 : (1 ≤ f ∧ ∃ j, j < p ∧ j * q ≤ f - 1 ∧ p ∣ f - 1 - j * q) ↔
      (J' : ℤ) ≤ ((f / q : ℕ) : ℤ) := by
    rw [Nat.cast_le, Nat.le_div_iff_mul_le hqpos]
    rcases Nat.eq_zero_or_pos f with h0 | h0
    · subst h0
      constructor
      · rintro ⟨h, -⟩; omega
      · intro h
        exfalso
        have hJ0 : J' = 0 := by
          rcases Nat.eq_zero_or_pos J' with h' | h'
          · exact h'
          · nlinarith
        subst hJ0
        simp at hJ'f
    · have hc : ((f - 1 : ℕ) : ZMod p) = (f : ZMod p) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      rw [← hc] at hJ'f
      have := rep_iff p q hq0 (f - 1) J' hJ' hJ'f
      constructor
      · rintro ⟨-, h⟩
        have := this.1 h
        omega
      · intro h
        exact ⟨h0, this.2 (by omega)⟩
  have key1 : (if ∃ j, j < p ∧ j * q ≤ f ∧ p ∣ f - j * q then (1 : ℤ) else 0) =
      if (J : ℤ) ≤ ((f / q : ℕ) : ℤ) then 1 else 0 := by
    by_cases h : J * q ≤ f
    · rw [if_pos (eA.2 h), if_pos (e1.2 h)]
    · rw [if_neg (mt eA.1 h), if_neg (mt e1.1 h)]
  have key2 : (if 1 ≤ f ∧ ∃ j, j < p ∧ j * q ≤ f - 1 ∧ p ∣ f - 1 - j * q then (1 : ℤ) else 0) =
      if (J' : ℤ) ≤ ((f / q : ℕ) : ℤ) then 1 else 0 := by
    by_cases h : (J' : ℤ) ≤ ((f / q : ℕ) : ℤ)
    · rw [if_pos (e2.2 h), if_pos h]
    · rw [if_neg (mt e2.1 h), if_neg h]
  rw [key1, key2]

lemma toNat_emod_cast (p : ℕ) [NeZero p] (w : ℤ) : (((w % p).toNat : ℕ) : ZMod p) = (w : ZMod p) := by
  have h0 : 0 ≤ w % (p : ℤ) := Int.emod_nonneg _ (by exact_mod_cast NeZero.ne p)
  rw [← Int.cast_natCast, Int.toNat_of_nonneg h0, ZMod.intCast_mod]

lemma toNat_emod_lt (p : ℕ) [NeZero p] (w : ℤ) : (w % p).toNat < p := by
  have h1 : w % (p : ℤ) < p := Int.emod_lt_of_pos _ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p))
  have h0 : 0 ≤ w % (p : ℤ) := Int.emod_nonneg _ (by exact_mod_cast NeZero.ne p)
  omega

lemma inv_cast_val (p : ℕ) [NeZero p] (q : ℕ) : ((inv p q : ℕ) : ZMod p) = (q : ZMod p)⁻¹ := by
  unfold inv; rw [ZMod.natCast_zmod_val]

section
variable (p q r : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime] [hr : Fact r.Prime]

instance : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.out.ne_zero hq.out.ne_zero⟩

lemma r_mul_inv (hpr : p ≠ r) (hqr : q ≠ r) : (r : ZMod (p * q)) * (r : ZMod (p * q))⁻¹ = 1 :=
  ZMod.coe_mul_inv_eq_one r (coprime_r_pq p q r hpr hqr)

/-- b = r⁻¹ mod pq reduces to r⁻¹ mod p. -/
lemma bq_cast (hpr : p ≠ r) (hqr : q ≠ r) : ((bq p q r : ℕ) : ZMod p) = (r : ZMod p)⁻¹ := by
  unfold bq
  rw [ZMod.natCast_val, ← ZMod.castHom_apply (h := dvd_mul_right p q)]
  apply eq_inv_of_mul_eq_one_left
  have hr0 := congrArg (ZMod.castHom (dvd_mul_right p q) (ZMod p)) (r_mul_inv p q r hpr hqr)
  rw [map_mul, map_one, map_natCast] at hr0
  rw [mul_comm]; exact hr0

lemma qb_eq_qv (hpr : p ≠ r) (hqr : q ≠ r) :
    ((q * bq p q r : ℕ) : ZMod (p * q)) = ((q * inv p r : ℕ) : ZMod (p * q)) := by
  rw [ZMod.natCast_eq_natCast_iff', mul_comm p q, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left]
  congr 1
  have := (bq_cast p q r hpr hqr).trans (inv_cast_val p r).symm
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).1 this

/-- the Kaplan residue function f(n) = n r⁻¹ mod pq. -/
def fK (n : ℕ) : ℕ := ((n : ZMod (p * q)) * (r : ZMod (p * q))⁻¹).val

lemma fK_spec (hpr : p ≠ r) (hqr : q ≠ r) (n : ℕ) :
    fK p q r n < p * q ∧ r * fK p q r n ≡ n [MOD p * q] := by
  refine ⟨ZMod.val_lt _, ?_⟩
  unfold fK
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, ZMod.natCast_zmod_val,
    mul_comm (n : ZMod (p * q)), ← mul_assoc, r_mul_inv p q r hpr hqr, one_mul]

/-- One term of Kaplan's sum in the variables of formula (*). -/
lemma term_eq (hpq : p < q) (hpr : p ≠ r) (hqr : q ≠ r) (k i h : ℕ) (hi : i < p) (hh : h < 2) :
    kaplanB p q r (fK p q r) k (i + h * q) =
      if tv p ((alpha p q r k : ℚ) / q) ((bq p q r : ℚ) / q) (inv p r) i h ≤ (k : ℚ) / (q * r) then
        wt p (inv p q) (inv p r) (alpha p q r k % p) i h
          ⌊tv p ((alpha p q r k : ℚ) / q) ((bq p q r : ℚ) / q) (inv p r) i h⌋
      else 0 := by
  have hp2 := hp.out.two_le
  have hq2 := hq.out.two_le
  have hr2 := hr.out.two_le
  have hqpos : 0 < q := hq.out.pos
  have hrpos : 0 < r := hr.out.pos
  have hpq' : p ≠ q := hpq.ne
  have hh1 : h ≤ 1 := by omega
  have ht : i + h * q < p * q := by
    have : h * q ≤ q := by nlinarith
    nlinarith
  rw [kaplanB_alt p q r (coprime_r_pq p q r hpr hqr) (fK p q r) (fK_spec p q r hpr hqr) k _ ht]
  set b := bq p q r with hb
  set v := inv p r with hv
  set u := inv p q with hu
  set α := alpha p q r k with hα
  set N := k + p * q - (i + h * q) with hN
  set f := fK p q r N with hf
  -- f as an integer residue
  set z : ℤ := (α : ℤ) - i * b - h * q * v with hz
  have hzN : ((N : ZMod (p * q)) * (r : ZMod (p * q))⁻¹) = (z : ZMod (p * q)) := by
    have e1 : (N : ZMod (p * q)) = (k : ZMod (p * q)) - (i + h * q : ℕ) := by
      rw [hN, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero]
    have e2 : (α : ZMod (p * q)) = (k : ZMod (p * q)) * (r : ZMod (p * q))⁻¹ := by
      rw [hα, alpha, ZMod.natCast_mod, Nat.cast_mul, bq, ZMod.natCast_zmod_val]
    have e3 : (b : ZMod (p * q)) = (r : ZMod (p * q))⁻¹ := by rw [hb, bq, ZMod.natCast_zmod_val]
    have e4 := qb_eq_qv p q r hpr hqr
    push_cast at e4
    rw [← hb, ← hv] at e4
    rw [hz, e1]
    push_cast
    rw [mul_assoc (h : ZMod (p * q)), ← e4, e2, e3]
    ring
  have hfz : (f : ℤ) = z % ((p * q : ℕ) : ℤ) := by
    rw [hf, fK, hzN, ZMod.val_intCast]
  have hflt : f < p * q := (fK_spec p q r hpr hqr N).1
  -- t as f / q
  have htv : tv p ((α : ℚ) / q) ((b : ℚ) / q) v i h = (f : ℚ) / q := by
    unfold tv
    have : (α : ℚ) / q - i * ((b : ℚ) / q) - h * v = ((z : ℤ) : ℚ) / q := by
      rw [hz]; push_cast; field_simp
    rw [this, qmod_intCast_div p q hp.out.pos hqpos z, ← hfz]
    push_cast; rfl
  have hfl : ⌊(f : ℚ) / q⌋ = ((f / q : ℕ) : ℤ) := floor_natCast_div f q
  have hgate : r * f ≤ k ↔ (f : ℚ) / q ≤ (k : ℚ) / (q * r) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    constructor
    · intro h'
      have : ((r * f : ℕ) : ℚ) ≤ k := by exact_mod_cast h'
      push_cast at this
      nlinarith
    · intro h'
      have : (r : ℚ) * f ≤ k := by
        have hq' : (0 : ℚ) < q := by exact_mod_cast hqpos
        nlinarith
      exact_mod_cast this
  -- residues mod p
  have hq0 : (q : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h'
    exact hpq' ((Nat.prime_dvd_prime_iff_eq hp.out hq.out).1 h')
  have hfp : (f : ZMod p) = ((z : ℤ) : ZMod p) := by
    rw [hf, fK, hzN, ZMod.natCast_val, ZMod.cast_intCast (dvd_mul_right p q)]
  have hbp : (b : ZMod p) = (r : ZMod p)⁻¹ := bq_cast p q r hpr hqr
  have hvp : (v : ZMod p) = (r : ZMod p)⁻¹ := inv_cast_val p r
  have hup : (u : ZMod p) = (q : ZMod p)⁻¹ := inv_cast_val p q
  have hαp : (α : ZMod p) = (k : ZMod p) * (r : ZMod p)⁻¹ := by
    rw [hα, alpha]
    rw [show ((k * b % (p * q) : ℕ) : ZMod p) = ((k * b : ℕ) : ZMod p) from
      (ZMod.natCast_eq_natCast_iff' _ _ _).2 (Nat.mod_mod_of_dvd _ (dvd_mul_right p q))]
    push_cast; rw [bq_cast p q r hpr hqr]
  have hJ : ((jj p u v (α % p) i h : ℕ) : ZMod p) * q = f := by
    rw [jj, toNat_emod_cast, hfp, hz]
    push_cast
    rw [hαp, hup, hvp, hbp]
    field_simp
  have hJ' : ((jp p u v (α % p) i h : ℕ) : ZMod p) * q = f - 1 := by
    rw [jp, toNat_emod_cast]
    push_cast
    rw [sub_mul, hJ, hup, inv_mul_cancel₀ hq0]
  rw [htv, hfl, wt]
  by_cases hg : (f : ℚ) / q ≤ (k : ℚ) / (q * r)
  · rw [if_pos (hgate.2 hg), if_pos hg]
    exact coeff_pq_eq p q hpq' f hflt _ _ (toNat_emod_lt p _) (toNat_emod_lt p _) hJ hJ'
  · rw [if_neg (mt hgate.1 hg), if_neg hg]

/-- **Formula (*)**: the k-th coefficient of Φ_pqr equals `F` at u = q⁻¹, v = r⁻¹ mod p,
a = α mod p, X = α/q, Y = b/q and G = k/(qr), where b = r⁻¹ mod pq and α = kb mod pq. -/
theorem coeff_eq_F (hpq : p < q) (hpr : p ≠ r) (hqr : q ≠ r) (k : ℕ) :
    (cyclotomic (p * q * r) ℤ).coeff k =
      F p (inv p q) (inv p r) (alpha p q r k % p) ((alpha p q r k : ℚ) / q) ((bq p q r : ℚ) / q)
        ((k : ℚ) / (q * r)) := by
  rw [kaplan_formula p q r hpq.ne hpr hqr (fK p q r) (fK_spec p q r hpr hqr) k, F]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one, one_mul,
    neg_one_mul, sub_eq_add_neg, Finset.sum_add_distrib]
  conv_rhs => rw [← Finset.sum_add_distrib]
  conv_lhs => rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have h0 := term_eq p q r hpq hpr hqr k i 0 (Finset.mem_range.1 hi) (by norm_num)
  have h1 := term_eq p q r hpq hpr hqr k i 1 (Finset.mem_range.1 hi) (by norm_num)
  simp only [zero_mul, add_zero, one_mul] at h0 h1
  rw [h0, h1]

end

end M17
