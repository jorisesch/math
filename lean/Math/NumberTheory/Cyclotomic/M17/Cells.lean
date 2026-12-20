/-
The cell argument (notes/lean-proven-bounds, appendix on M(p)): the gated sums `F` at a point
(X, Y) agree with those at a sample point of the same cell, chosen from a finite list that does
not depend on q or r.
-/
import M17Checker
import Math.NumberTheory.Cyclotomic.M17.Formula

open Finset

namespace M17

open M17C

/-! ### Floors and fractional parts of `qmod` -/

lemma floor_qmod (p : ℕ) (hp : 0 < p) (w : ℚ) : ⌊qmod p w⌋ = ⌊w⌋ % (p : ℤ) := by
  unfold qmod
  have : ⌊w / p⌋ = ⌊w⌋ / (p : ℤ) := Int.floor_div_natCast w p
  rw [this, show (p : ℚ) * ((⌊w⌋ / (p : ℤ) : ℤ) : ℚ) = (((p : ℤ) * (⌊w⌋ / (p : ℤ)) : ℤ) : ℚ) by
    push_cast; ring, Int.floor_sub_intCast, Int.emod_def]

lemma fract_qmod (p : ℕ) (w : ℚ) : Int.fract (qmod p w) = Int.fract w := by
  unfold qmod
  rw [show (p : ℚ) * (⌊w / p⌋ : ℚ) = (((p : ℤ) * ⌊w / p⌋ : ℤ) : ℚ) by push_cast; ring,
    Int.fract_sub_intCast]

lemma le_iff_floor_fract (a b : ℚ) :
    a ≤ b ↔ ⌊a⌋ < ⌊b⌋ ∨ (⌊a⌋ = ⌊b⌋ ∧ Int.fract a ≤ Int.fract b) := by
  have ha := Int.floor_add_fract a
  have hb := Int.floor_add_fract b
  have fa := Int.fract_nonneg a
  have fa' := Int.fract_lt_one a
  have fb := Int.fract_nonneg b
  have fb' := Int.fract_lt_one b
  constructor
  · intro h
    rcases lt_trichotomy ⌊a⌋ ⌊b⌋ with h1 | h1 | h1
    · exact Or.inl h1
    · right; refine ⟨h1, ?_⟩
      rw [← ha, ← hb, h1] at h; linarith
    · exfalso
      have : (⌊b⌋ : ℚ) + 1 ≤ ⌊a⌋ := by exact_mod_cast h1
      linarith
  · rintro (h1 | ⟨h1, h2⟩)
    · have : (⌊a⌋ : ℚ) + 1 ≤ ⌊b⌋ := by exact_mod_cast h1
      linarith
    · rw [← ha, ← hb, h1]; linarith

/-! ### Pattern invariance -/

/-- If the floors of all `t_{ih}` agree and their order agrees, every gated sum at (X, Y) is
a gated sum at (X', Y'). -/
lemma F_transfer (p : ℕ) (X Y X' Y' : ℚ) (v : ℕ)
    (hfl : ∀ i < p, ∀ h < 2, ⌊tv p X Y v i h⌋ = ⌊tv p X' Y' v i h⌋)
    (hord : ∀ i < p, ∀ h < 2, ∀ i' < p, ∀ h' < 2,
      (tv p X Y v i h ≤ tv p X Y v i' h' ↔ tv p X' Y' v i h ≤ tv p X' Y' v i' h'))
    (hnn : ∀ i < p, ∀ h < 2, 0 ≤ tv p X' Y' v i h) (G : ℚ) :
    ∃ G' : ℚ, ∀ u a, F p u v a X Y G = F p u v a X' Y' G' := by
  set S := (range 2 ×ˢ range p).filter (fun e : ℕ × ℕ => tv p X Y v e.2 e.1 ≤ G) with hS
  have key : ∃ G' : ℚ, ∀ i < p, ∀ h < 2, (tv p X Y v i h ≤ G ↔ tv p X' Y' v i h ≤ G') := by
    by_cases hne : S.Nonempty
    · refine ⟨S.sup' hne (fun e => tv p X' Y' v e.2 e.1), ?_⟩
      intro i hi h hh
      constructor
      · intro hle
        exact Finset.le_sup' (f := fun e : ℕ × ℕ => tv p X' Y' v e.2 e.1) (b := (h, i))
          (mem_filter.2 ⟨mem_product.2 ⟨mem_range.2 hh, mem_range.2 hi⟩, hle⟩)
      · intro hle
        obtain ⟨e, he, heq⟩ := Finset.exists_mem_eq_sup' hne (fun e => tv p X' Y' v e.2 e.1)
        obtain ⟨he1, he2⟩ := mem_filter.1 he
        obtain ⟨he3, he4⟩ := mem_product.1 he1
        rw [heq] at hle
        exact le_trans ((hord i hi h hh e.2 (mem_range.1 he4) e.1 (mem_range.1 he3)).2 hle) he2
    · refine ⟨-1, ?_⟩
      intro i hi h hh
      constructor
      · intro hle
        exact absurd ⟨(h, i), mem_filter.2 ⟨mem_product.2 ⟨mem_range.2 hh, mem_range.2 hi⟩, hle⟩⟩ hne
      · intro hle
        have := hnn i hi h hh
        linarith
  obtain ⟨G', hG'⟩ := key
  refine ⟨G', fun u a => ?_⟩
  unfold F
  apply sum_congr rfl
  intro h hh
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.1 hi
  have hh' := mem_range.1 hh
  by_cases hg : tv p X Y v i h ≤ G
  · rw [if_pos hg, if_pos ((hG' i hi' h hh').1 hg), hfl i hi' h hh']
  · rw [if_neg hg, if_neg (mt (hG' i hi' h hh').2 hg)]

lemma tv_nonneg (p : ℕ) (hp : 0 < p) (X Y : ℚ) (v i h : ℕ) : 0 ≤ tv p X Y v i h := by
  unfold tv qmod
  have hp' : (0 : ℚ) < p := by exact_mod_cast hp
  have := Int.floor_le ((X - i * Y - h * v) / p)
  have h2 : (p : ℚ) * ⌊(X - i * Y - h * v) / p⌋ ≤ p * ((X - i * Y - h * v) / p) :=
    mul_le_mul_of_nonneg_left this hp'.le
  rw [mul_div_cancel₀ _ hp'.ne'] at h2
  linarith

/-- Pattern invariance from the floors and the order of the fractional parts of X − iY. -/
lemma F_transfer' (p : ℕ) (hp : 0 < p) (X Y X' Y' : ℚ)
    (P1 : ∀ i < p, ⌊X - i * Y⌋ = ⌊X' - i * Y'⌋)
    (P2 : ∀ i < p, ∀ j < p,
      (Int.fract (X - i * Y) ≤ Int.fract (X - j * Y) ↔ Int.fract (X' - i * Y') ≤ Int.fract (X' - j * Y')))
    (v : ℕ) (G : ℚ) : ∃ G' : ℚ, ∀ u a, F p u v a X Y G = F p u v a X' Y' G' := by
  have hfloor : ∀ (X Y : ℚ) i h, ⌊tv p X Y v i h⌋ = (⌊X - i * Y⌋ - (h * v : ℕ)) % (p : ℤ) := by
    intro X Y i h
    unfold tv
    rw [floor_qmod p hp, show X - i * Y - h * v = (X - i * Y) - ((h * v : ℕ) : ℤ) by push_cast; ring,
      Int.floor_sub_intCast]
  have hfract : ∀ (X Y : ℚ) i h, Int.fract (tv p X Y v i h) = Int.fract (X - i * Y) := by
    intro X Y i h
    unfold tv
    rw [fract_qmod, show X - i * Y - h * v = (X - i * Y) - ((h * v : ℕ) : ℤ) by push_cast; ring,
      Int.fract_sub_intCast]
  apply F_transfer p X Y X' Y' v
  · intro i hi h _
    rw [hfloor, hfloor, P1 i hi]
  · intro i hi h _ i' hi' h' _
    rw [le_iff_floor_fract (tv p X Y v i h), le_iff_floor_fract (tv p X' Y' v i h), hfloor, hfloor,
      hfloor X' Y', hfloor X' Y',
      hfract, hfract, hfract X' Y', hfract X' Y', P1 i hi, P1 i' hi', P2 i hi i' hi']
  · intro i _ h _
    exact tv_nonneg p hp X' Y' v i h

/-! ### The Farey cell of y -/

lemma mem_cand (p c d : ℕ) : (c, d) ∈ cand p ↔ d < p ∧ c ≤ d ∧ 0 < d ∧ Nat.gcd c d = 1 := by
  unfold cand
  simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap, Option.ite_none_right_eq_some,
    Option.some.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨d0, hd0, c0, hc0, ⟨h1, h2⟩, rfl, rfl⟩
    exact ⟨hd0, by omega, h1, h2⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨d, h1, c, by omega, ⟨h3, h4⟩, rfl, rfl⟩

/-- a fraction n/m in [0, 1] with 0 < m < p is the value of an entry of `cand p`. -/
lemma frac_mem_cand (p : ℕ) (n : ℤ) (m : ℕ) (hm : 0 < m) (hmp : m < p)
    (h0 : 0 ≤ (n : ℚ) / m) (h1 : (n : ℚ) / m ≤ 1) :
    ∃ c d, (c, d) ∈ cand p ∧ (n : ℚ) / m = (c : ℚ) / d := by
  set x : ℚ := (n : ℚ) / m with hx
  have hden : x.den ≤ m := by
    have h := Rat.den_dvd n m
    rw [Rat.divInt_eq_div] at h
    push_cast at h
    rw [← hx] at h
    exact Nat.le_of_dvd hm (by exact_mod_cast h)
  have hnum : 0 ≤ x.num := Rat.num_nonneg.2 h0
  refine ⟨x.num.toNat, x.den, (mem_cand p _ _).2 ⟨by omega, ?_, x.den_pos, ?_⟩, ?_⟩
  · have : x.num ≤ x.den := by
      have := Rat.num_div_den x
      have hd : (0 : ℚ) < x.den := by exact_mod_cast x.den_pos
      have : (x.num : ℚ) ≤ x.den := by
        rw [← this] at h1
        exact (div_le_one hd).1 h1
      exact_mod_cast this
    omega
  · have := x.reduced
    have e : x.num.toNat = x.num.natAbs := by omega
    rw [e]; exact this
  · have e : ((x.num.toNat : ℕ) : ℚ) = x.num := by exact_mod_cast Int.toNat_of_nonneg hnum
    rw [e, Rat.num_div_den]

def cval (e : ℕ × ℕ) : ℚ := (e.1 : ℚ) / e.2

/-- y avoids all fractions with denominator below p. -/
def Avoids (p : ℕ) (y : ℚ) : Prop := ∀ (n : ℤ) (m : ℕ), 0 < m → m < p → y ≠ (n : ℚ) / m

/-- y and y' lie on the same side of every entry of `cand p`, and y' is none of them. -/
def SameCell (p : ℕ) (y y' : ℚ) : Prop :=
  ∀ e ∈ cand p, (cval e < y ↔ cval e < y') ∧ cval e ≠ y'

lemma same_side (p : ℕ) (y y' : ℚ) (hy0 : 0 < y) (hy1 : y < 1) (hy0' : 0 < y') (hy1' : y' < 1)
    (hav : Avoids p y) (hcell : SameCell p y y') (n : ℤ) (m : ℕ) (hm : 0 < m) (hmp : m < p) :
    (y < (n : ℚ) / m ↔ y' < (n : ℚ) / m) ∧ y' ≠ (n : ℚ) / m := by
  by_cases h0 : (n : ℚ) / m < 0
  · exact ⟨⟨fun h => by linarith, fun h => by linarith⟩, by intro h; linarith⟩
  by_cases h1 : 1 < (n : ℚ) / m
  · exact ⟨⟨fun _ => by linarith, fun _ => by linarith⟩, by intro h; linarith⟩
  rw [not_lt] at h0 h1
  obtain ⟨c, d, hcd, heq⟩ := frac_mem_cand p n m hm hmp h0 h1
  obtain ⟨hs, hne⟩ := hcell (c, d) hcd
  simp only [cval] at hs hne
  rw [heq]
  have hyne : y ≠ (c : ℚ) / d := heq ▸ hav n m hm hmp
  refine ⟨?_, fun h => hne h.symm⟩
  constructor
  · intro h
    rcases lt_or_gt_of_ne hne with h' | h'
    · exact absurd (hs.2 h') (by intro h''; linarith)
    · exact h'
  · intro h
    rcases lt_or_gt_of_ne hyne with h' | h'
    · exact h'
    · exact absurd (hs.1 h') (by intro h''; linarith)

/-- The Farey gap around y, as a pair of entries of `cand p` that `isGap` accepts. -/
lemma exists_ygap (p : ℕ) (hp : 2 ≤ p) (y : ℚ) (hy0 : 0 < y) (hy1 : y < 1) (hav : Avoids p y) :
    ∃ c d c' d', (c, d) ∈ cand p ∧ (c', d') ∈ cand p ∧ isGap p c d c' d' = true ∧
      SameCell p y (((c : ℚ) / d + (c' : ℚ) / d') / 2) := by
  classical
  set Cs := (cand p).toFinset
  have h01 : ((0 : ℕ), (1 : ℕ)) ∈ Cs := List.mem_toFinset.2 ((mem_cand p 0 1).2 ⟨by omega, by omega, by omega, by simp⟩)
  have h11 : ((1 : ℕ), (1 : ℕ)) ∈ Cs := List.mem_toFinset.2 ((mem_cand p 1 1).2 ⟨by omega, by omega, by omega, by simp⟩)
  have hlow : (Cs.filter fun e => cval e < y).Nonempty := ⟨(0, 1), mem_filter.2 ⟨h01, by simp [cval, hy0]⟩⟩
  have hup : (Cs.filter fun e => y < cval e).Nonempty := ⟨(1, 1), mem_filter.2 ⟨h11, by simp [cval, hy1]⟩⟩
  obtain ⟨L, hL, hLmax⟩ := exists_max_image _ cval hlow
  obtain ⟨U, hU, hUmin⟩ := exists_min_image _ cval hup
  obtain ⟨hLC, hLy⟩ := mem_filter.1 hL
  obtain ⟨hUC, hUy⟩ := mem_filter.1 hU
  have hLc := List.mem_toFinset.1 hLC
  have hUc := List.mem_toFinset.1 hUC
  obtain ⟨c, d⟩ := L
  obtain ⟨c', d'⟩ := U
  have hd := ((mem_cand p c d).1 hLc).2.2.1
  have hd' := ((mem_cand p c' d').1 hUc).2.2.1
  simp only [cval] at hLy hUy
  -- every entry is ≤ L or ≥ U
  have split : ∀ e ∈ cand p, cval e ≤ (c : ℚ) / d ∨ (c' : ℚ) / d' ≤ cval e := by
    intro e he
    rcases lt_trichotomy (cval e) y with h | h | h
    · exact Or.inl (hLmax e (mem_filter.2 ⟨List.mem_toFinset.2 he, h⟩))
    · exfalso
      obtain ⟨e1, e2⟩ := e
      have he' := (mem_cand p e1 e2).1 he
      exact hav e1 e2 he'.2.2.1 he'.1 (by simp only [cval] at h; rw [← h]; push_cast; rfl)
    · exact Or.inr (hUmin e (mem_filter.2 ⟨List.mem_toFinset.2 he, h⟩))
  refine ⟨c, d, c', d', hLc, hUc, ?_, ?_⟩
  · unfold isGap
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
      Bool.and_eq_false_iff, decide_eq_false_iff_not, not_lt]
    have hdq : (0 : ℚ) < d := by exact_mod_cast hd
    have hdq' : (0 : ℚ) < d' := by exact_mod_cast hd'
    refine ⟨?_, ?_⟩
    · have : (c : ℚ) / d < (c' : ℚ) / d' := by linarith
      rw [div_lt_div_iff₀ hdq hdq'] at this
      exact_mod_cast this
    · rintro ⟨e, g⟩ he
      have hg := ((mem_cand p e g).1 he).2.2.1
      have hgq : (0 : ℚ) < g := by exact_mod_cast hg
      rcases split (e, g) he with h | h <;> simp only [cval] at h
      · left
        rw [div_le_div_iff₀ hgq hdq] at h
        exact_mod_cast h
      · right
        rw [div_le_div_iff₀ hdq' hgq] at h
        exact_mod_cast h
  · intro e he
    have hmid1 : (c : ℚ) / d < ((c : ℚ) / d + (c' : ℚ) / d') / 2 := by linarith
    have hmid2 : ((c : ℚ) / d + (c' : ℚ) / d') / 2 < (c' : ℚ) / d' := by linarith
    rcases split e he with h | h
    · exact ⟨⟨fun _ => by linarith, fun _ => by linarith⟩, by intro h'; linarith⟩
    · exact ⟨⟨fun h' => by linarith, fun h' => by linarith⟩, by intro h'; linarith⟩

section cell
variable (p : ℕ) (y y' : ℚ) (hy0 : 0 < y) (hy1 : y < 1) (hy0' : 0 < y') (hy1' : y' < 1)
  (hav : Avoids p y) (hcell : SameCell p y y')
include hy0 hy1 hy0' hy1' hav hcell

lemma floor_mul_eq (i : ℕ) (hi : i < p) : ⌊(i : ℚ) * y⌋ = ⌊(i : ℚ) * y'⌋ := by
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · simp
  have hiq : (0 : ℚ) < i := by exact_mod_cast hi0
  set n := ⌊(i : ℚ) * y⌋ with hn
  have h1 := Int.floor_le ((i : ℚ) * y)
  have h2 := Int.lt_floor_add_one ((i : ℚ) * y)
  rw [← hn] at h1 h2
  have s1 := same_side p y y' hy0 hy1 hy0' hy1' hav hcell n i hi0 hi
  have s2 := same_side p y y' hy0 hy1 hy0' hy1' hav hcell (n + 1) i hi0 hi
  have a1 : ¬ y < (n : ℚ) / i := by
    rw [lt_div_iff₀ hiq]; linarith
  have a2 : y < ((n + 1 : ℤ) : ℚ) / i := by
    rw [lt_div_iff₀ hiq]; push_cast; linarith
  have b1 : ¬ y' < (n : ℚ) / i := fun h => a1 (s1.1.2 h)
  have b2 : y' < ((n + 1 : ℤ) : ℚ) / i := s2.1.1 a2
  rw [lt_div_iff₀ hiq] at b1 b2
  push_cast at b2
  symm
  rw [Int.floor_eq_iff]
  constructor <;> linarith

lemma fract_lt_iff (i j : ℕ) (hi : i < p) (hj : j < p) :
    Int.fract ((i : ℚ) * y) < Int.fract ((j : ℚ) * y) ↔
      Int.fract ((i : ℚ) * y') < Int.fract ((j : ℚ) * y') := by
  have fi := floor_mul_eq p y y' hy0 hy1 hy0' hy1' hav hcell i hi
  have fj := floor_mul_eq p y y' hy0 hy1 hy0' hy1' hav hcell j hj
  unfold Int.fract
  rw [fi, fj]
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = ⌊(i : ℚ) * y'⌋ - ⌊(j : ℚ) * y'⌋ := ⟨_, rfl⟩
  have hmq : (m : ℚ) = (⌊(i : ℚ) * y'⌋ : ℚ) - ⌊(j : ℚ) * y'⌋ := by rw [hm]; push_cast; ring
  rcases lt_trichotomy i j with hij | rfl | hij
  · -- i < j:  (j - i) y > -m
    have hd : 0 < j - i := by omega
    have hdq : (0 : ℚ) < ((j - i : ℕ) : ℚ) := by exact_mod_cast hd
    have hc : ((j - i : ℕ) : ℚ) = (j : ℚ) - i := by push_cast [Nat.cast_sub hij.le]; ring
    have s := same_side p y y' hy0 hy1 hy0' hy1' hav hcell (-m) (j - i) hd (by omega)
    have hne : y ≠ ((-m : ℤ) : ℚ) / ((j - i : ℕ) : ℚ) := hav (-m) (j - i) hd (by omega)
    have e1 : (i : ℚ) * y - ⌊(i : ℚ) * y'⌋ < j * y - ⌊(j : ℚ) * y'⌋ ↔
        ((-m : ℤ) : ℚ) / ((j - i : ℕ) : ℚ) < y := by
      rw [div_lt_iff₀ hdq, hc]; push_cast; constructor <;> intro h <;> linarith [hmq]
    have e2 : (i : ℚ) * y' - ⌊(i : ℚ) * y'⌋ < j * y' - ⌊(j : ℚ) * y'⌋ ↔
        ((-m : ℤ) : ℚ) / ((j - i : ℕ) : ℚ) < y' := by
      rw [div_lt_iff₀ hdq, hc]; push_cast; constructor <;> intro h <;> linarith [hmq]
    rw [e1, e2]
    constructor
    · intro h
      rcases lt_or_gt_of_ne s.2 with h' | h'
      · exact absurd (s.1.2 h') (by intro h''; linarith)
      · exact h'
    · intro h
      rcases lt_or_gt_of_ne hne with h' | h'
      · exact absurd (s.1.1 h') (by intro h''; linarith)
      · exact h'
  · simp
  · have hd : 0 < i - j := by omega
    have hdq : (0 : ℚ) < ((i - j : ℕ) : ℚ) := by exact_mod_cast hd
    have hc : ((i - j : ℕ) : ℚ) = (i : ℚ) - j := by push_cast [Nat.cast_sub hij.le]; ring
    have s := same_side p y y' hy0 hy1 hy0' hy1' hav hcell m (i - j) hd (by omega)
    have e1 : (i : ℚ) * y - ⌊(i : ℚ) * y'⌋ < j * y - ⌊(j : ℚ) * y'⌋ ↔
        y < (m : ℚ) / ((i - j : ℕ) : ℚ) := by
      rw [lt_div_iff₀ hdq, hc]; push_cast; constructor <;> intro h <;> linarith [hmq]
    have e2 : (i : ℚ) * y' - ⌊(i : ℚ) * y'⌋ < j * y' - ⌊(j : ℚ) * y'⌋ ↔
        y' < (m : ℚ) / ((i - j : ℕ) : ℚ) := by
      rw [lt_div_iff₀ hdq, hc]; push_cast; constructor <;> intro h <;> linarith [hmq]
    rw [e1, e2]
    exact s.1

/-- the values φ_i = {iy} for i < p, and φ_p = 1. -/
def phiQ (p : ℕ) (y : ℚ) (i : ℕ) : ℚ := if i < p then Int.fract ((i : ℚ) * y) else 1

omit hy0 hy1 hy0' hy1' hav hcell in
lemma phiQ_nonneg (i : ℕ) : 0 ≤ phiQ p y i := by
  unfold phiQ; split_ifs <;> simp [Int.fract_nonneg]

omit hy0 hy1 hy0' hy1' hav hcell in
lemma phiQ_le_one (i : ℕ) : phiQ p y i ≤ 1 := by
  unfold phiQ; split_ifs
  · exact (Int.fract_lt_one _).le
  · rfl

lemma phiQ_lt_iff (i j : ℕ) (hi : i ≤ p) (hj : j ≤ p) :
    phiQ p y i < phiQ p y j ↔ phiQ p y' i < phiQ p y' j := by
  unfold phiQ
  by_cases hi' : i < p <;> by_cases hj' : j < p <;> simp only [hi', hj', ↓reduceIte]
  · exact fract_lt_iff p y y' hy0 hy1 hy0' hy1' hav hcell i j hi' hj'
  · exact ⟨fun _ => Int.fract_lt_one _, fun _ => Int.fract_lt_one _⟩
  · exact ⟨fun h => absurd h (not_lt.2 (Int.fract_lt_one _).le),
      fun h => absurd h (not_lt.2 (Int.fract_lt_one _).le)⟩

lemma exists_xgap (hp : 0 < p) (x : ℚ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ∃ a b, a ≤ p ∧ b ≤ p ∧ phiQ p y' a < phiQ p y' b ∧
      (∀ k ≤ p, ¬ (phiQ p y' a < phiQ p y' k ∧ phiQ p y' k < phiQ p y' b)) ∧
      ∀ i < p, (x < phiQ p y i ↔ (phiQ p y' a + phiQ p y' b) / 2 < phiQ p y' i) := by
  classical
  set A := (range (p + 1)).filter fun i => phiQ p y i ≤ x
  set B := (range (p + 1)).filter fun i => x < phiQ p y i
  have hA : A.Nonempty := ⟨0, mem_filter.2 ⟨mem_range.2 (by omega), by
    simp [phiQ, hp, hx0]⟩⟩
  have hB : B.Nonempty := ⟨p, mem_filter.2 ⟨mem_range.2 (by omega), by simp [phiQ, hx1]⟩⟩
  obtain ⟨a, ha, hamax⟩ := exists_max_image A (phiQ p y) hA
  obtain ⟨b, hb, hbmin⟩ := exists_min_image B (phiQ p y) hB
  obtain ⟨ha1, ha2⟩ := mem_filter.1 ha
  obtain ⟨hb1, hb2⟩ := mem_filter.1 hb
  have hap : a ≤ p := by have := mem_range.1 ha1; omega
  have hbp : b ≤ p := by have := mem_range.1 hb1; omega
  have hab : phiQ p y' a < phiQ p y' b :=
    (phiQ_lt_iff p y y' hy0 hy1 hy0' hy1' hav hcell a b hap hbp).1 (by linarith)
  refine ⟨a, b, hap, hbp, hab, ?_, ?_⟩
  · intro k hk ⟨h1, h2⟩
    have g1 := (phiQ_lt_iff p y y' hy0 hy1 hy0' hy1' hav hcell a k hap hk).2 h1
    have g2 := (phiQ_lt_iff p y y' hy0 hy1 hy0' hy1' hav hcell k b hk hbp).2 h2
    by_cases hkx : phiQ p y k ≤ x
    · have := hamax k (mem_filter.2 ⟨mem_range.2 (by omega), hkx⟩); linarith
    · have := hbmin k (mem_filter.2 ⟨mem_range.2 (by omega), by linarith⟩); linarith
  · intro i hi
    constructor
    · intro h
      have h1 := hbmin i (mem_filter.2 ⟨mem_range.2 (by omega), h⟩)
      have h2 : ¬ phiQ p y' i < phiQ p y' b := fun h' =>
        absurd ((phiQ_lt_iff p y y' hy0 hy1 hy0' hy1' hav hcell i b (by omega) hbp).2 h') (by linarith)
      linarith
    · intro h
      by_contra hx
      rw [not_lt] at hx
      have h1 := hamax i (mem_filter.2 ⟨mem_range.2 (by omega), hx⟩)
      have h2 : ¬ phiQ p y' a < phiQ p y' i := fun h' =>
        absurd ((phiQ_lt_iff p y y' hy0 hy1 hy0' hy1' hav hcell a i hap (by omega)).2 h') (by linarith)
      linarith

end cell

/-! ### Putting the cell together -/

def gfr (x φ : ℚ) : ℚ := if x < φ then x - φ + 1 else x - φ

lemma floor_fract_decomp (N : ℤ) (x φ : ℚ) (hx0 : 0 ≤ x) (hx1 : x < 1) (hφ0 : 0 ≤ φ)
    (hφ1 : φ < 1) :
    ⌊(N : ℚ) + (x - φ)⌋ = N - (if x < φ then 1 else 0) ∧
      Int.fract ((N : ℚ) + (x - φ)) = gfr x φ := by
  have hfl : ⌊(N : ℚ) + (x - φ)⌋ = N - (if x < φ then 1 else 0) := by
    rw [Int.floor_eq_iff]
    by_cases h : x < φ <;> simp only [h, if_true, if_false] <;> push_cast <;>
      constructor <;> linarith
  refine ⟨hfl, ?_⟩
  unfold Int.fract gfr
  rw [hfl]
  by_cases h : x < φ <;> simp only [h, if_true, if_false] <;> push_cast <;> ring

lemma gfr_le_iff (x a b : ℚ) (ha0 : 0 ≤ a) (ha1 : a < 1) (hb0 : 0 ≤ b) (hb1 : b < 1) :
    gfr x a ≤ gfr x b ↔ ((x < a ↔ x < b) ∧ b ≤ a) ∨ (¬ x < a ∧ x < b) := by
  unfold gfr
  by_cases h1 : x < a <;> by_cases h2 : x < b <;> simp only [h1, h2, if_true, if_false] <;>
    constructor <;> intro h <;> first
      | (simp_all; linarith) | (simp_all) | linarith | (left; exact ⟨by simp_all, by linarith⟩)
      | (rcases h with ⟨_, h⟩ | ⟨h, _⟩ <;> first | linarith | simp_all)

/-- **The cell lemma.** Every admissible point (X, Y) has a sample point, enumerated by
`M17C.check`, with the same floors of X − iY and the same order of their fractional parts. -/
theorem exists_sample (p : ℕ) (hp : 2 ≤ p) (X Y : ℚ) (hX0 : 0 ≤ X) (hXp : X < p) (hY0 : 0 ≤ Y)
    (hYp : Y < p) (hY : ∀ (n : ℤ) (m : ℕ), 0 < m → m < p → (m : ℚ) * Y ≠ n) :
    ∃ c d c' d' Y0 a b X0, (X0 = ⌊X⌋.toNat ∧ Y0 = ⌊Y⌋.toNat) ∧ (c, d) ∈ cand p ∧ (c', d') ∈ cand p ∧ isGap p c d c' d' = true ∧
      Y0 < p ∧ a < p + 1 ∧ b < p + 1 ∧
      xgap p ((Y0 : ℤ) * (2 * d * d') + c * d' + c' * d) (2 * d * d') a b = true ∧ X0 < p ∧
      (∀ i < p, ⌊X - i * Y⌋ = ⌊(((X0 : ℤ) * (2 * (2 * d * d')) +
          phi p ((Y0 : ℤ) * (2 * d * d') + c * d' + c' * d) (2 * d * d') a +
          phi p ((Y0 : ℤ) * (2 * d * d') + c * d' + c' * d) (2 * d * d') b : ℤ) : ℚ) /
            ((2 * (2 * d * d') : ℤ) : ℚ) -
          i * (((2 * ((Y0 : ℤ) * (2 * d * d') + c * d' + c' * d) : ℤ) : ℚ) /
            ((2 * (2 * d * d') : ℤ) : ℚ))⌋) ∧
      (∀ i < p, ∀ j < p, (Int.fract (X - i * Y) ≤ Int.fract (X - j * Y) ↔
        Int.fract ((((X0 : ℤ) * (2 * (2 * d * d')) +
          phi p ((Y0 : ℤ) * (2 * d * d') + c * d' + c' * d) (2 * d * d') a +
          phi p ((Y0 : ℤ) * (2 * d * d') + c * d' + c' * d) (2 * d * d') b : ℤ) : ℚ) /
            ((2 * (2 * d * d') : ℤ) : ℚ) -
          i * (((2 * ((Y0 : ℤ) * (2 * d * d') + c * d' + c' * d) : ℤ) : ℚ) /
            ((2 * (2 * d * d') : ℤ) : ℚ))) ≤
        Int.fract ((((X0 : ℤ) * (2 * (2 * d * d')) +
          phi p ((Y0 : ℤ) * (2 * d * d') + c * d' + c' * d) (2 * d * d') a +
          phi p ((Y0 : ℤ) * (2 * d * d') + c * d' + c' * d) (2 * d * d') b : ℤ) : ℚ) /
            ((2 * (2 * d * d') : ℤ) : ℚ) -
          j * (((2 * ((Y0 : ℤ) * (2 * d * d') + c * d' + c' * d) : ℤ) : ℚ) /
            ((2 * (2 * d * d') : ℤ) : ℚ))))) := by
  have hp0 : 0 < p := by omega
  -- y = {Y}
  set y := Int.fract Y with hy
  set Y0 := ⌊Y⌋.toNat with hY0d
  have hY0z : (Y0 : ℤ) = ⌊Y⌋ := Int.toNat_of_nonneg (Int.floor_nonneg.2 hY0)
  have hYdec : Y = (Y0 : ℚ) + y := by
    have e : ((Y0 : ℕ) : ℚ) = ((⌊Y⌋ : ℤ) : ℚ) := by rw [← hY0z]; push_cast; rfl
    rw [e, hy]; exact (Int.floor_add_fract Y).symm
  have hY0p : Y0 < p := by
    have : (⌊Y⌋ : ℚ) ≤ Y := Int.floor_le Y
    have : (Y0 : ℚ) < p := by rw [show (Y0 : ℚ) = ((Y0 : ℤ) : ℚ) by push_cast; rfl, hY0z]; linarith
    exact_mod_cast this
  have hy1 : y < 1 := Int.fract_lt_one Y
  have hav : Avoids p y := by
    intro n m hm hmp h
    apply hY (m * Y0 + n) m hm hmp
    rw [hYdec, h]; push_cast; field_simp
  have hy0 : 0 < y := by
    rcases (Int.fract_nonneg Y).lt_or_eq with h | h
    · exact h
    · exfalso; exact hav 0 1 (by omega) (by omega) (by rw [← hy] at h; simp [← h])
  -- the Farey gap and y'
  obtain ⟨c, d, c', d', hcd, hcd', hgap, hcell⟩ := exists_ygap p hp y hy0 hy1 hav
  set y' := ((c : ℚ) / d + (c' : ℚ) / d') / 2 with hy'
  have h01 := (mem_cand p 0 1).2 ⟨by omega, by omega, by omega, by simp⟩
  have h11 := (mem_cand p 1 1).2 ⟨by omega, by omega, by omega, by simp⟩
  have hy0' : 0 < y' := by
    have := (hcell (0, 1) h01).1.1 (by simp [cval, hy0]); simpa [cval] using this
  have hy1' : y' < 1 := by
    have h1 := hcell (1, 1) h11
    simp only [cval, Nat.cast_one, div_one] at h1
    rcases lt_or_gt_of_ne h1.2 with h | h
    · exact absurd (h1.1.2 h) (by linarith)
    · exact h
  have hd := ((mem_cand p c d).1 hcd).2.2.1
  have hd' := ((mem_cand p c' d').1 hcd').2.2.1
  -- x = {X}
  set x := Int.fract X with hx
  set X0 := ⌊X⌋.toNat with hX0d
  have hX0z : (X0 : ℤ) = ⌊X⌋ := Int.toNat_of_nonneg (Int.floor_nonneg.2 hX0)
  have hXdec : X = (X0 : ℚ) + x := by
    have e : ((X0 : ℕ) : ℚ) = ((⌊X⌋ : ℤ) : ℚ) := by rw [← hX0z]; push_cast; rfl
    rw [e, hx]; exact (Int.floor_add_fract X).symm
  have hX0p : X0 < p := by
    have : (⌊X⌋ : ℚ) ≤ X := Int.floor_le X
    have : (X0 : ℚ) < p := by rw [show (X0 : ℚ) = ((X0 : ℤ) : ℚ) by push_cast; rfl, hX0z]; linarith
    exact_mod_cast this
  obtain ⟨a, b, hap, hbp, hab, hnone, hbits⟩ :=
    exists_xgap p y y' hy0 hy1 hy0' hy1' hav hcell hp0 x (Int.fract_nonneg X) (Int.fract_lt_one X)
  -- the integers of the checker
  set W0n : ℕ := 2 * d * d' with hW0n
  have hW0pos : 0 < W0n := by positivity
  have hW0 : (2 * (d : ℤ) * d') = (W0n : ℤ) := by rw [hW0n]; push_cast; ring
  set YN : ℤ := (Y0 : ℤ) * (2 * d * d') + c * d' + c' * d with hYN
  have hW0q : (0 : ℚ) < W0n := by exact_mod_cast hW0pos
  have hYNq : (YN : ℚ) / W0n = Y0 + y' := by
    rw [hYN, hy', hW0n]; push_cast
    have : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
    have : (d' : ℚ) ≠ 0 := by exact_mod_cast hd'.ne'
    field_simp; ring
  have hphi : ∀ i ≤ p, ((phi p YN (2 * d * d') i : ℤ) : ℚ) / W0n = phiQ p y' i := by
    intro i hi
    unfold phi phiQ
    rw [hW0]
    by_cases hip : i < p
    · simp only [hip, if_true]
      rw [← Int.fract_div_intCast_eq_div_intCast_mod]
      push_cast
      rw [mul_div_assoc, hYNq, mul_add,
        show (i : ℚ) * (Y0 : ℚ) = ((i * Y0 : ℕ) : ℤ) by push_cast; ring, add_comm,
        Int.fract_add_intCast]
    · simp only [hip, if_false]
      push_cast; field_simp
  have hphi_lt : ∀ i ≤ p, ∀ j ≤ p, (phi p YN (2 * d * d') i < phi p YN (2 * d * d') j ↔
      phiQ p y' i < phiQ p y' j) := by
    intro i hi j hj
    rw [← hphi i hi, ← hphi j hj, div_lt_div_iff_of_pos_right hW0q]
    exact_mod_cast Iff.rfl
  refine ⟨c, d, c', d', Y0, a, b, X0, ⟨rfl, rfl⟩, hcd, hcd', hgap, hY0p, by omega, by omega, ?_, hX0p, ?_⟩
  · unfold xgap
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
    refine ⟨(hphi_lt a hap b hbp).2 hab, fun k hk => ?_⟩
    by_contra hcon
    push_neg at hcon
    exact hnone k (by omega) ⟨(hphi_lt a hap k (by omega)).1 (by simpa using hcon.1),
      (hphi_lt k (by omega) b hbp).1 (by simpa using hcon.2)⟩
  -- the sample point as X0 + x', Y0 + y'
  set x' := (phiQ p y' a + phiQ p y' b) / 2 with hx'
  have hXs : (((X0 : ℤ) * (2 * (2 * d * d')) + phi p YN (2 * d * d') a +
      phi p YN (2 * d * d') b : ℤ) : ℚ) / ((2 * (2 * d * d') : ℤ) : ℚ) = X0 + x' := by
    have e : ((2 * (2 * d * d') : ℤ) : ℚ) = 2 * (W0n : ℚ) := by rw [hW0n]; push_cast; ring
    rw [e, hx', ← hphi a hap, ← hphi b hbp]
    push_cast
    rw [hW0]; push_cast
    field_simp
    rw [hW0n]; push_cast; ring
  have hYs : ((2 * YN : ℤ) : ℚ) / ((2 * (2 * d * d') : ℤ) : ℚ) = Y0 + y' := by
    rw [← hYNq]; rw [hW0n]; push_cast; field_simp
  have hxa0 := phiQ_nonneg p y' a
  have hxb1 := phiQ_le_one p y' b
  have hx'0 : 0 ≤ x' := by rw [hx']; linarith
  have hx'1 : x' < 1 := by rw [hx']; linarith
  -- decompositions
  have decX : ∀ i < p, X - i * Y = ((X0 - i * Y0 - ⌊(i : ℚ) * y⌋ : ℤ) : ℚ) + (x - phiQ p y i) := by
    intro i hi
    simp only [phiQ, hi, if_true]
    rw [hXdec, hYdec]; unfold Int.fract; push_cast; ring
  have decX' : ∀ i < p, (X0 : ℚ) + x' - i * (Y0 + y') =
      ((X0 - i * Y0 - ⌊(i : ℚ) * y'⌋ : ℤ) : ℚ) + (x' - phiQ p y' i) := by
    intro i hi
    simp only [phiQ, hi, if_true]
    unfold Int.fract; push_cast; ring
  have hφ : ∀ i < p, 0 ≤ phiQ p y i ∧ phiQ p y i < 1 := fun i hi => by
    simp only [phiQ, hi, if_true]; exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hφ' : ∀ i < p, 0 ≤ phiQ p y' i ∧ phiQ p y' i < 1 := fun i hi => by
    simp only [phiQ, hi, if_true]; exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hfl := floor_mul_eq p y y' hy0 hy1 hy0' hy1' hav hcell
  refine ⟨fun i hi => ?_, fun i hi j hj => ?_⟩
  · rw [hXs, hYs, decX i hi, decX' i hi,
      (floor_fract_decomp _ x _ (Int.fract_nonneg X) (Int.fract_lt_one X) (hφ i hi).1 (hφ i hi).2).1,
      (floor_fract_decomp _ x' _ hx'0 hx'1 (hφ' i hi).1 (hφ' i hi).2).1, hfl i hi]
    have := hbits i hi
    by_cases h : x < phiQ p y i
    · rw [if_pos h, if_pos (this.1 h)]
    · rw [if_neg h, if_neg (mt this.2 h)]
  · rw [hXs, hYs, decX i hi, decX j hj, decX' i hi, decX' j hj,
      (floor_fract_decomp _ x _ (Int.fract_nonneg X) (Int.fract_lt_one X) (hφ i hi).1 (hφ i hi).2).2,
      (floor_fract_decomp _ x _ (Int.fract_nonneg X) (Int.fract_lt_one X) (hφ j hj).1 (hφ j hj).2).2,
      (floor_fract_decomp _ x' _ hx'0 hx'1 (hφ' i hi).1 (hφ' i hi).2).2,
      (floor_fract_decomp _ x' _ hx'0 hx'1 (hφ' j hj).1 (hφ' j hj).2).2,
      gfr_le_iff _ _ _ (hφ i hi).1 (hφ i hi).2 (hφ j hj).1 (hφ j hj).2,
      gfr_le_iff _ _ _ (hφ' i hi).1 (hφ' i hi).2 (hφ' j hj).1 (hφ' j hj).2,
      hbits i hi, hbits j hj]
    have hord : phiQ p y j ≤ phiQ p y i ↔ phiQ p y' j ≤ phiQ p y' i := by
      rw [← not_lt, ← not_lt, phiQ_lt_iff p y y' hy0 hy1 hy0' hy1' hav hcell i j (by omega) (by omega)]
    rw [hord]

end M17
