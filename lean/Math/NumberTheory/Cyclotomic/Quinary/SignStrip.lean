import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# A4. Two terms on an interval of inverse residues

Companion to notes/coordinated-proof/README.md §4.3.
Proof supplied by a model of OpenAI.

The theorem `rawSum` evaluates the sum from prime adjunction after the
Bézout change of indices. Its hypotheses specify the parameter ranges,
congruences and local coefficient data. The cyclotomic identities and
the passage from primes to these hypotheses remain paper arguments.

All arithmetic uses integers. In a triple (e,c,z), e and c index the
two numerator coefficients and z parametrizes the reciprocal indices.
-/
namespace Quinary.SignStrip

abbrev Ix := ℤ × ℤ × ℤ

def first (E k : ℤ) (a : Ix) := E - k + k*a.1 + a.2.2
def second (p k : ℤ) (a : Ix) := p + k - 1 - (k+1)*a.1 - a.2.1 - a.2.2

/-- Index bounds after solving for the two nonnegative reciprocal indices. -/
def InRange (p D K : ℤ) (a : Ix) : Prop :=
  0 ≤ a.1 ∧ a.1 ≤ D ∧ 0 ≤ a.2.1 ∧ a.2.1 ≤ K+1 ∧
  -1 ≤ a.2.2 ∧ (0 < a.1 → 0 ≤ a.2.2) ∧ a.2.2 ≤ K + a.1 - a.2.1 ∧
  (a.1 = 1 → a.2.2 = 0 → a.2.1 ≤ p-3)

/-- Zero gap, the two edges of H and the values at offsets 1 and p. -/
structure Edge (H : ℤ → ℤ) (p m E : ℤ) : Prop where
  gap : ∀ i, H i ≠ 0 → i % m ≤ E
  left : ∀ i, 2 ≤ i → i < p → H i = 0
  right : ∀ i, 2 ≤ i → i < p → H (E-i) = 0
  back : H (E-1) = 1
  endpt : H E = -1
  one : H 1 = -1
  atp : H p = 1

/-- When both residues are in [0,E], the raw sum cannot be below zero. -/
theorem noNegativeSum {u v m E : ℤ} (hm : 0 < m) (hu : u % m ≤ E)
    (hv : v % m ≤ E) (h : 2*E < u + v + m) : 0 ≤ u+v := by
  by_contra! hneg
  have hmod := Int.add_emod u v m
  have hsmall : u % m + v % m < m := by omega
  have hnonneg := add_nonneg (Int.emod_nonneg u hm.ne') (Int.emod_nonneg v hm.ne')
  rw [Int.emod_eq_of_lt hnonneg hsmall] at hmod
  have ht : (u+v) % m = u+v+m := by
    have eq := Int.add_emod (u+v) m m
    rw [Int.emod_self, add_zero, Int.emod_emod] at eq
    rw [← eq, Int.emod_eq_of_lt (by omega) (by omega)]
  omega

/-- Only two triples can have nonzero reciprocal weights. -/
theorem isolate {p m D E k K : ℤ} {H : ℤ → ℤ} (edge : Edge H p m E)
    (hk : 1 ≤ k) (hkp : k ≤ p-3) (hE : p ≤ E)
    (hm : m = D + E) (hm0 : 0 < m) (hK : K ≤ p-3)
    (bound : (k+2)*(E+p-2) < m)
    (a : Ix) (r : InRange p D K a)
    (hu : H (first E k a) ≠ 0) (hv : H (second p k a) ≠ 0) :
    a = (0,0,k-1) ∨ a = (1,p-3,0) := by
  obtain ⟨e,c,z⟩ := a
  simp only [InRange,first,second] at r hu hv
  rcases r with ⟨he,hed,hc,hck,hz,hez,hzc,hlast⟩
  have hu' := edge.gap _ hu
  have hv' := edge.gap _ hv
  have hsum : e+c ≤ E+p-1 := by
    have := noNegativeSum hm0 hu' hv' (by linarith)
    linarith
  have hke := mul_nonneg (show 0 ≤ k by omega) he
  have hu0 : 0 ≤ E-k+k*e+z := by omega
  have hum : E-k+k*e+z < m := by
    have := mul_le_mul_of_nonneg_left (show e ≤ E+p-1 by omega) (show 0 ≤ k by omega)
    linarith
  rw [Int.emod_eq_of_lt hu0 hum] at hu'
  by_cases h : e = 0
  · subst e
    simp only [mul_zero, add_zero] at hu hv hu'
    have hkz : k-z = 0 ∨ k-z = 1 := by
      by_contra! h'
      exact hu (by rw [show E-k+z=E-(k-z) by ring]; exact edge.right _ (by omega) (by omega))
    by_cases hz' : z = k-1 ∧ c = 0
    · left
      rw [hz'.1, hz'.2]
    · exact False.elim (hv (edge.left _ (by omega) (by omega)))
  · have hz0 := hez (by omega)
    have he1 : e = 1 := by
      have := mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) (show 0 ≤ e-1 by omega)
      have hone : 1 ≤ e := by omega
      linarith
    subst e
    simp only [mul_one] at hu' hv
    have hzero : z = 0 := by omega
    have hcp := hlast rfl hzero
    have hc' : c = p-3 := by
      by_contra h'
      exact hv (edge.left _ (by omega) (by omega))
    right
    rw [hc', hzero]

open Finset

/-- Sum all contributions, including the two boundary positions. -/
theorem coefficient {p m D E k K δ : ℤ} {H A : ℤ → ℤ} (edge : Edge H p m E)
    (hk : 1 ≤ k) (hkp : k ≤ p-3) (hE : p ≤ E)
    (hm : m = D + E) (hm0 : 0 < m) (hK : K ≤ p-3)
    (bound : (k+2)*(E+p-2) < m)
    (front : ∀ i, 0 ≤ i → i < p → A i = 1)
    (S : Finset Ix) (range_ok : ∀ a ∈ S, InRange p D K a)
    (hit₀ : (0,0,k-1) ∈ S) (hit₁ : (1,p-3,0) ∈ S) :
    (∑ a ∈ S, δ * A a.1 * A a.2.1 * H (first E k a) * H (second p k a)) = 2*δ := by
  let T : Finset Ix := {(0,0,k-1),(1,p-3,0)}
  have sub : T ⊆ S := by
    intro a ha
    simp only [T, mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl <;> assumption
  rw [← sum_subset sub]
  · have ha := front 0 (by omega) (by omega)
    have hb := front 1 (by omega) (by omega)
    have hc := front (p-3) (by omega) (by omega)
    have f0 : first E k (0,0,k-1) = E-1 := by unfold first; dsimp; ring
    have f1 : first E k (1,p-3,0) = E := by unfold first; dsimp; ring
    have s0 : second p k (0,0,k-1) = p := by unfold second; dsimp; ring
    have s1 : second p k (1,p-3,0) = 1 := by unfold second; dsimp; ring
    simp only [T, sum_insert (show (0,0,k-1) ∉ ({(1,p-3,0)} : Finset Ix) by simp),
      sum_singleton, f0, f1, s0, s1, edge.back, edge.endpt, edge.atp, edge.one, ha, hb, hc]
    ring
  · intro a ha hmiss
    by_cases h : H (first E k a) = 0
    · simp [h]
    by_cases h' : H (second p k a) = 0
    · simp [h']
    have both := isolate edge hk hkp hE hm hm0 hK bound a (range_ok a ha) h h'
    exact False.elim (hmiss (by simpa only [T, mem_insert, mem_singleton] using both))


/-- All possible terms from the two numerator degrees and the two
nonnegative reciprocal indices, in the parametrization of the note. -/
def Admissible (D K s t U V I J : ℤ) (a : Ix) : Prop :=
  0 ≤ a.1 ∧ a.1 ≤ D ∧ 0 ≤ a.2.1 ∧ a.2.1 ≤ D ∧
  0 ≤ I - a.1*U + a.2.2*s ∧
  0 ≤ J + a.1*V + (K-a.2.1-a.2.2)*t

structure Choices (p D E k K s t U V I J : ℤ) : Prop where
  hp : 5 ≤ p
  hk : 1 ≤ k
  hkp : k ≤ p-3
  hD : p ≤ D
  hE : p ≤ E
  hs : 2*(D+E)-1 ≤ s
  ht : 2*(D+E)-1 ≤ t
  hU : 1 ≤ U
  hus : U < s
  hV : 1 ≤ V
  hvt : V < t
  hbez : U*t - V*s = 1 ∨ U*t - V*s = -1
  hI : U ≤ I
  hiu : I ≤ U+E
  hJ : 0 ≤ J
  hje : J ≤ E
  cut : (K = p-3 ∧ J+V < t) ∨ (K = p-4 ∧ t ≤ J+V)

variable {p D E k K s t U V I J : ℤ}

/-- All admitted terms obey the index bounds used in the isolation proof. -/
theorem bounds (h : Choices p D E k K s t U V I J)
    (a : Ix) (ha : Admissible D K s t U V I J a) : InRange p D K a := by
  rcases h with ⟨hp,hk,hkp,hD,hE,hs,ht,hU,hus,hV,hvt,hbez,hI,hiu,hJ,hje,cut⟩
  obtain ⟨e,c,z⟩ := a
  simp only [Admissible,InRange] at *
  rcases ha with ⟨he,hed,hc,_,hi,hj⟩
  have hs0 : 0 < s := by omega
  have ht0 : 0 < t := by omega
  have hub : z ≤ K+e-c := by
    by_contra! hbad
    have heV := mul_le_mul_of_nonneg_left hvt.le he
    have := mul_le_mul_of_nonneg_right (show K-c-z ≤ -e-1 by omega) ht0.le
    linarith
  have hlb : -1 ≤ z := by
    by_contra! hbad
    have := mul_le_mul_of_nonneg_right (show z ≤ -2 by omega) hs0.le
    have hm0 := mul_nonneg he (show 0 ≤ U by omega)
    linarith
  have hpos : 0 < e → 0 ≤ z := by
    intro he0
    by_contra! hbad
    have heu := mul_le_mul_of_nonneg_right (show 1 ≤ e by omega) (show 0 ≤ U by omega)
    have hz := mul_le_mul_of_nonneg_right (show z ≤ -1 by omega) hs0.le
    linarith
  have hlast : e = 1 → z = 0 → c ≤ p-3 := by
    rintro rfl rfl
    by_contra! hbad
    rcases cut with ⟨rfl, hlt⟩ | ⟨rfl, hge⟩
    · have hl := mul_le_mul_of_nonneg_right (show p-3-c-0 ≤ -1 by omega) ht0.le
      linarith
    · have hl := mul_le_mul_of_nonneg_right (show p-4-c-0 ≤ -2 by omega) ht0.le
      linarith
  have hcost : c ≤ K+1 := by
    by_contra! hbad
    have hi' := mul_nonneg hi ht0.le
    have hj' := mul_nonneg hj hs0.le
    have hne := mul_le_mul_of_nonneg_left (show -1 ≤ U*t-V*s by omega) he
    have hc' := mul_le_mul_of_nonneg_right (show K-c ≤ -2 by omega) (mul_nonneg hs0.le ht0.le)
    have hit := mul_le_mul_of_nonneg_right (show 2*I ≤ 3*s-1 by omega) ht0.le
    have hjs := mul_le_mul_of_nonneg_right (show 2*J ≤ t-1 by omega) hs0.le
    linarith
  exact ⟨he,hed,hc,hcost,hlb,hpos,hub,hlast⟩

theorem hits (h : Choices p D E k K s t U V I J) :
    Admissible D K s t U V I J (0,0,k-1) ∧
    Admissible D K s t U V I J (1,p-3,0) := by
  rcases h with ⟨hp,hk,hkp,hD,hE,hs,ht,hU,hus,hV,hvt,hbez,hI,hiu,hJ,hje,cut⟩
  have h1 := mul_nonneg (show 0 ≤ k-1 by omega) (show 0 ≤ s by omega)
  have h2 := mul_nonneg (show 0 ≤ K-0-(k-1) by omega) (show 0 ≤ t by omega)
  simp only [Admissible, zero_mul, one_mul]
  rcases cut with ⟨rfl, hlt⟩ | ⟨rfl, hge⟩ <;> constructor <;> repeat' first | constructor | linarith

/-- The complete finite sum under the stated local hypotheses. -/
theorem signStrip {H A : ℤ → ℤ} {δ : ℤ}
    (h : Choices p D E k K s t U V I J)
    (edge : Edge H p (D+E) E)
    (bound : (k+2)*(E+p-2) < D+E)
    (front : ∀ i, 0 ≤ i → i < p → A i = 1)
    (S : Finset Ix) (hs : ∀ a, a ∈ S ↔ Admissible D K s t U V I J a) :
    (∑ a ∈ S, δ * A a.1 * A a.2.1 * H (first E k a) * H (second p k a)) = 2*δ := by
  have hp := h.hp
  have hD := h.hD
  have hE := h.hE
  have hK := h.cut
  exact coefficient edge h.hk h.hkp hE rfl (by omega) (by omega) bound front S
    (fun a ha => bounds h a ((hs a).mp ha)) ((hs _).mpr (hits h).1) ((hs _).mpr (hits h).2)

/-- Shifting the origin by E converts a reversed index into a sign. -/
def shift (E x : ℤ) : ℤ := if x = 1 then 0 else E

lemma oriented {H : ℤ → ℤ} {x : ℤ}
    (periodic : ∀ i l, H (i+(D+E)*l) = H i)
    (reverse : ∀ i, H (E-i) = -H i) (hx : x = 1 ∨ x = -1)
    (a l : ℤ) : H (shift E x + x*a + (D+E)*l) = x * H a := by
  rw [periodic]
  rcases hx with rfl | rfl
  · simp [shift]
  · simp [shift, ← sub_eq_add_neg, reverse]

/-- Evaluation at the original, unreflected reciprocal indices. The four
integer quotients in the hypotheses express congruences modulo D+E. -/
theorem rawSum {H A : ℤ → ℤ} {x y : ℤ}
    (h : Choices p D E k K s t U V I J)
    (edge : Edge H p (D+E) E)
    (bound : (k+2)*(E+p-2) < D+E)
    (front : ∀ i, 0 ≤ i → i < p → A i = 1)
    (periodic : ∀ i l, H (i+(D+E)*l) = H i)
    (reverse : ∀ i, H (E-i) = -H i)
    (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1)
    (sx ty ux vy : ℤ)
    (hs : s = x+(D+E)*sx) (ht : t = y+(D+E)*ty)
    (hu : U = -k*x+(D+E)*ux) (hv : V = -(k+1)*y+(D+E)*vy)
    (hi : I = U+E*x+shift E x) (hj : J = (p+k-1-K)*y+shift E y)
    (S : Finset Ix) (mem : ∀ a, a ∈ S ↔ Admissible D K s t U V I J a) :
    (∑ a ∈ S, A a.1 * A a.2.1 * H (I-a.1*U+a.2.2*s) *
      H (J+a.1*V+(K-a.2.1-a.2.2)*t)) = 2*(x*y) := by
  refine Eq.trans ?_ (signStrip (δ := x*y) h edge bound front S mem)
  apply Finset.sum_congr rfl
  intro a _
  have fi : I-a.1*U+a.2.2*s =
      shift E x + x*first E k a + (D+E)*((1-a.1)*ux+a.2.2*sx) := by
    rw [hi,hu,hs]
    unfold first
    ring
  have se : J+a.1*V+(K-a.2.1-a.2.2)*t =
      shift E y + y*second p k a + (D+E)*(a.1*vy+(K-a.2.1-a.2.2)*ty) := by
    rw [hj,hv,ht]
    unfold second
    ring
  rw [fi,se,oriented periodic reverse hx,oriented periodic reverse hy]
  ring

end Quinary.SignStrip
