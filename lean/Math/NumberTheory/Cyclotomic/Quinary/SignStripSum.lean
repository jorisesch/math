import Math.NumberTheory.Cyclotomic.Quinary.SignStripHalf
import Math.NumberTheory.Cyclotomic.Quinary.SignStrip
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.Ring.Abs

/-!
# A4. The finite sum after displacing the two blocks

Companion to §4.7 of notes/coordinated-proof/README.md.
Proof supplied by a model of OpenAI.

The coefficient functions are parameters. BinarySupport is the block
information used from (1-X^m)/Φ_m. The final theorem constructs and evaluates a finite
sum indexed by the admissible triples.
-/

namespace Quinary.SignStripBlocks

open Quinary.SignStrip Finset

variable {p q n g k r s t U V I J K a b x y : ℤ} {H A : ℤ → ℤ}

def signAt (p i : ℤ) : ℤ := if i < p then 1 else -1

/-- Nonzero support, two zero intervals, and the four edge values. -/
structure BinarySupport (H : ℤ → ℤ) (p q n g r : ℤ) : Prop where
  blocks : ∀ l, H l ≠ 0 → ∃ L i u : ℤ,
    l = L*((g+n)*r)+i*r+u ∧ (0 ≤ l → 0 ≤ L) ∧
    0 ≤ i ∧ i ≤ n ∧ (i ≤ p-1 ∨ q ≤ i) ∧ 0 ≤ u ∧ u ≤ g ∧
    ¬ (2 ≤ u ∧ u < p) ∧ ¬ (2 ≤ g-u ∧ g-u < p)
  values : ∀ i, 0 ≤ i → i ≤ n → (i ≤ p-1 ∨ q ≤ i) →
    H (i*r+(g-1)) = -signAt p i ∧ H (i*r+g) = signAt p i ∧
    H (i*r+p) = signAt p i ∧ H (i*r+1) = -signAt p i

def leftIx (n g k r a : ℤ) (v : Ix) := (n-a)*r+g-k+k*v.1+v.2.2
def rightIx (p k r b : ℤ) (v : Ix) := b*r+p+k-1-(k+1)*v.1-v.2.1-v.2.2

/-- The two surviving triples for any clear, allowed position. -/
theorem onlyEdges (P : Base p q n g k)
    (hr : 2*(k+2)*(g+p-1) < r) (hsup : BinarySupport H p q n g r)
    (h : Choices p (g*(r-1)) (n*r+g) k K s t U V I J)
    (pos : Allowed p q n k (r*s) ((k*s+U)*r) a b)
    (safe : Clear n g (r*s) ((k*s+U)*r) (s*(k+2)*(g+p-1)) a b)
    (v : Ix) (adm : Admissible (g*(r-1)) K s t U V I J v)
    (hp : H (leftIx n g k r a v) ≠ 0) (hq : H (rightIx p k r b v) ≠ 0) :
    v = (0,0,k-1) ∨ v = (1,p-3,0) := by
  obtain ⟨e,c,z⟩ := v
  have bds := bounds h _ adm
  simp only [leftIx,rightIx] at hp hq
  simp only [Admissible] at adm
  simp only [InRange] at bds
  obtain ⟨he,hed,hc,hck,hz,hez,hzc,hlast⟩ := bds
  obtain ⟨_,_,_,_,left,right⟩ := adm
  obtain ⟨L,i,u,eq₁,hL,hi,hin,ig,hu,hug,_,ru⟩ := hsup.blocks _ hp
  obtain ⟨M,j,w,eq₂,_,hj,hjn,_,hw,hwg,lw,_⟩ := hsup.blocks _ hq
  have hK : K ≤ p-3 := by have := h.cut; omega
  have hk := P.hk
  have hkg : k+1 ≤ g := by
    have := P.hkp
    have := P.hp
    have := P.gap
    rw [P.hg]
    linarith [mul_le_mul_of_nonneg_left (show 1 ≤ q-1 by omega) (show 0 ≤ p-1 by omega)]
  have rp : 0 < r := by
    have := P.hp
    linarith [mul_pos (show 0 < k+2 by omega) (show 0 < g+p-1 by omega)]
  have nonneg : 0 ≤ (n-a)*r+g-k+k*e+z := by
    have an := (allowedBounds P pos).2.2.1
    linarith [mul_nonneg (show 0 ≤ n-a by omega) rp.le,
      mul_nonneg (show 0 ≤ k by omega) he]
  obtain ⟨_,_,one,two⟩ := halfPair P hr
    (by linarith [h.hs] : 2*((g+n)*r)-1 ≤ s)
    (by linarith [h.ht] : 2*((g+n)*r)-1 ≤ t)
    h.hD h.hE h.hU h.hus h.hiu h.hje hK (by have := h.hbez; omega)
    pos ig he hed hc (by omega) left right hi hin hj hjn hu hug hw hwg
    (hL nonneg) eq₁ eq₂ safe
  have result := edges hk h.hkp he hc hz hez (by omega) hlast hug ru lw one two
  rcases result with ⟨e₀,c₀,z₀,_⟩ | ⟨e₁,c₁,z₁,_⟩
  · left
    rw [e₀,c₀,z₀]
  · right
    rw [e₁,c₁,z₁]

theorem blockSum (P : Base p q n g k)
    (hr : 2*(k+2)*(g+p-1) < r) (hsup : BinarySupport H p q n g r)
    (h : Choices p (g*(r-1)) (n*r+g) k K s t U V I J)
    (pos : Allowed p q n k (r*s) ((k*s+U)*r) a b)
    (safe : Clear n g (r*s) ((k*s+U)*r) (s*(k+2)*(g+p-1)) a b)
    (front : ∀ l, 0 ≤ l → l < p → A l = 1) (δ : ℤ)
    (S : Finset Ix) (mem : ∀ v, v ∈ S ↔ Admissible (g*(r-1)) K s t U V I J v) :
    (∑ v ∈ S, δ * A v.1 * A v.2.1 * H (leftIx n g k r a v) * H (rightIx p k r b v)) =
      -2*δ*signAt p (n-a)*signAt p b := by
  let T : Finset Ix := {(0,0,k-1),(1,p-3,0)}
  have sub : T ⊆ S := by
    intro v hv
    simp only [T, mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact (mem _).mpr (hits h).1
    · exact (mem _).mpr (hits h).2
  rw [← sum_subset sub]
  · obtain ⟨hb,ba,an,aa,bb⟩ := allowedBounds P pos
    have hp := P.hp
    have hn := P.hn
    have v₁ := hsup.values (n-a) (by omega) (by omega) (by omega)
    have v₂ := hsup.values b hb (by omega) bb
    have ha := front 0 (by omega) (by omega)
    have hd := front 1 (by omega) (by omega)
    have hc := front (p-3) (by omega) (by omega)
    have f₀ : leftIx n g k r a (0,0,k-1) = (n-a)*r+(g-1) := by unfold leftIx; dsimp; ring
    have f₁ : leftIx n g k r a (1,p-3,0) = (n-a)*r+g := by unfold leftIx; dsimp; ring
    have s₀ : rightIx p k r b (0,0,k-1) = b*r+p := by unfold rightIx; dsimp; ring
    have s₁ : rightIx p k r b (1,p-3,0) = b*r+1 := by unfold rightIx; dsimp; ring
    simp only [T, sum_insert (show (0,0,k-1) ∉ ({(1,p-3,0)} : Finset Ix) by simp),
      sum_singleton, f₀, f₁, s₀, s₁, ha, hd, hc, v₁.1, v₁.2.1, v₂.2.2.1, v₂.2.2.2]
    ring
  · intro v hv hmiss
    by_cases hx : H (leftIx n g k r a v) = 0
    · simp [hx]
    by_cases hy : H (rightIx p k r b v) = 0
    · simp [hy]
    have either := onlyEdges P hr hsup h pos safe v ((mem v).mp hv) hx hy
    exact False.elim (hmiss (by simpa only [T, mem_insert, mem_singleton] using either))

/-- Restore the unreversed reciprocal indices at the chosen position. -/
theorem rawBlockSum (P : Base p q n g k)
    (hr : 2*(k+2)*(g+p-1) < r) (hsup : BinarySupport H p q n g r)
    (h : Choices p (g*(r-1)) (n*r+g) k K s t U V I J)
    (pos : Allowed p q n k (r*s) ((k*s+U)*r) a b)
    (safe : Clear n g (r*s) ((k*s+U)*r) (s*(k+2)*(g+p-1)) a b)
    (front : ∀ l, 0 ≤ l → l < p → A l = 1)
    (periodic : ∀ i l, H (i+((g+n)*r)*l) = H i)
    (reverse : ∀ i, H ((n*r+g)-i) = -H i)
    (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1)
    (sx ty ux vy : ℤ)
    (hs : s = x+((g+n)*r)*sx) (ht : t = y+((g+n)*r)*ty)
    (hu : U = -k*x+((g+n)*r)*ux) (hv : V = -(k+1)*y+((g+n)*r)*vy)
    (hi : I = U+((n-a)*r+g)*x+shift (n*r+g) x)
    (hj : J = (b*r+p+k-1-K)*y+shift (n*r+g) y)
    (S : Finset Ix) (mem : ∀ v, v ∈ S ↔ Admissible (g*(r-1)) K s t U V I J v) :
    (∑ v ∈ S, A v.1 * A v.2.1 * H (I-v.1*U+v.2.2*s) *
      H (J+v.1*V+(K-v.2.1-v.2.2)*t)) = -2*(x*y)*signAt p (n-a)*signAt p b := by
  refine Eq.trans ?_ (blockSum P hr hsup h pos safe front (x*y) S mem)
  apply Finset.sum_congr rfl
  intro v _
  have per : ∀ i l, H (i+(g*(r-1)+(n*r+g))*l) = H i := by
    rw [show g*(r-1)+(n*r+g)=(g+n)*r by ring]
    exact periodic
  have fi : I-v.1*U+v.2.2*s =
      shift (n*r+g) x + x*leftIx n g k r a v +
      (g*(r-1)+(n*r+g))*((1-v.1)*ux+v.2.2*sx) := by
    rw [hi,hu,hs]
    unfold leftIx
    ring
  have se : J+v.1*V+(K-v.2.1-v.2.2)*t =
      shift (n*r+g) y + y*rightIx p k r b v +
      (g*(r-1)+(n*r+g))*(v.1*vy+(K-v.2.1-v.2.2)*ty) := by
    rw [hj,hv,ht]
    unfold rightIx
    ring
  rw [fi,se,oriented per reverse hx,oriented per reverse hy]
  ring

/-- An explicit finite box contains every admissible triple by the
index bounds. Filtering it recovers exactly the desired terms. -/
theorem finiteTerms {D E : ℤ} (h : Choices p D E k K s t U V I J) :
    ∃ S : Finset Ix, ∀ v, v ∈ S ↔ Admissible D K s t U V I J v := by
  classical
  let box : Finset Ix := Icc 0 D ×ˢ (Icc 0 D ×ˢ Icc (-1) (K+D))
  refine ⟨box.filter (Admissible D K s t U V I J),?_⟩
  intro v
  rw [mem_filter]
  refine ⟨And.right,fun hv => ⟨?_,hv⟩⟩
  have rge := bounds h v hv
  simp only [box,mem_product,mem_Icc]
  unfold InRange at rge
  unfold Admissible at hv
  omega

/-- Select I, J and the boundary correction K. For the negative sign of
y the congruence puts t-V beyond J. For the positive sign a correction
increases J by one, preserving the side of the boundary. -/
theorem parameters (P : Base p q n g k) (hr : 2*(k+2)*(g+p-1) < r)
    (hs : 2*((g+n)*r)-1 ≤ s) (ht : 2*((g+n)*r)-1 ≤ t)
    (hu : 1 ≤ U) (hus : U < s) (hv : 1 ≤ V) (hvt : V < t)
    (bez : U*t-V*s = 1 ∨ U*t-V*s = -1)
    (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1)
    (ty vy : ℤ) (et : t = y+((g+n)*r)*ty) (ev : V = -(k+1)*y+((g+n)*r)*vy)
    (pos : Allowed p q n k (r*s) ((k*s+U)*r) a b) :
    ∃ K I J, Choices p (g*(r-1)) (n*r+g) k K s t U V I J ∧
      I = U+((n-a)*r+g)*x+shift (n*r+g) x ∧
      J = (b*r+p+k-1-K)*y+shift (n*r+g) y := by
  obtain ⟨hb,ba,an,_⟩ := allowedBounds P pos
  have hp := P.hp
  have hk := P.hk
  have hkp := P.hkp
  have pg : p ≤ g := by
    have gap := P.gap
    rw [P.hg]
    linarith [mul_le_mul_of_nonneg_left (show 2 ≤ q-1 by omega) (show 0 ≤ p-1 by omega)]
  have rp : 2 ≤ r := by
    linarith [mul_le_mul_of_nonneg_right (show 1 ≤ 2*(k+2) by omega)
      (show 0 ≤ g+p-1 by omega)]
  have hD : p ≤ g*(r-1) := by
    linarith [mul_le_mul_of_nonneg_left (show 1 ≤ r-1 by omega) (show 0 ≤ g by omega)]
  have br := mul_nonneg hb (show 0 ≤ r by omega)
  have ar := mul_le_mul_of_nonneg_right ba (show 0 ≤ r by omega)
  have nr := mul_le_mul_of_nonneg_right an (show 0 ≤ r by omega)
  have hE : p ≤ n*r+g := by omega
  have sz : (g+n)*r = g*(r-1)+(n*r+g) := by ring
  rw [sz] at hs ht
  let I := U+((n-a)*r+g)*x+shift (n*r+g) x
  have ib : U ≤ I ∧ I ≤ U+(n*r+g) := by
    unfold I
    rcases hx with rfl | rfl <;> simp [shift] <;> constructor <;> linarith
  rcases hy with rfl | rfl
  · by_cases cut : b*r+k+2+V < t
    · refine ⟨p-3,I,b*r+k+2,?_,rfl,by simp [shift]; ring⟩
      exact ⟨hp,hk,hkp,hD,hE,hs,ht,hu,hus,hv,hvt,bez,ib.1,ib.2,
        by omega,by omega,Or.inl ⟨rfl,cut⟩⟩
    · refine ⟨p-4,I,b*r+k+3,?_,rfl,by simp [shift]; ring⟩
      exact ⟨hp,hk,hkp,hD,hE,hs,ht,hu,hus,hv,hvt,bez,ib.1,ib.2,
        by omega,by omega,Or.inr ⟨rfl,by omega⟩⟩
  · have big : 0 < (g+n)*r := by omega
    have diff : 1 ≤ ty-vy := by
      by_contra! bad
      have := mul_nonpos_of_nonneg_of_nonpos big.le (show ty-vy ≤ 0 by omega)
      linarith
    have sep : n*r+g-(b*r+k+2)+V < t := by
      linarith [mul_le_mul_of_nonneg_left diff big.le]
    refine ⟨p-3,I,n*r+g-(b*r+k+2),?_,rfl,by simp [shift]; ring⟩
    exact ⟨hp,hk,hkp,hD,hE,hs,ht,hu,hus,hv,hvt,bez,ib.1,ib.2,
      by omega,by omega,Or.inl ⟨rfl,sep⟩⟩

/-- A finite sum of value 2 or -2, from the base sizes, Bézout data,
congruences and coefficient properties only. The identification of this
sum with a coefficient of the cyclotomic polynomial is a paper step. -/
theorem sumWitness (P : Base p q n g k) (odd : q ≠ 2*k+2)
    (hr : 2*(k+2)*(g+p-1) < r)
    (hs : 2*((g+n)*r)-1 ≤ s) (ht : 2*((g+n)*r)-1 ≤ t)
    (hu : 1 ≤ U) (hus : U < s) (hv : 1 ≤ V) (hvt : V < t)
    (bez : U*t-V*s = x*y)
    (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1)
    (sx ty ux vy : ℤ)
    (es : s = x+((g+n)*r)*sx) (et : t = y+((g+n)*r)*ty)
    (eu : U = -k*x+((g+n)*r)*ux) (ev : V = -(k+1)*y+((g+n)*r)*vy)
    (hsup : BinarySupport H p q n g r)
    (front : ∀ l, 0 ≤ l → l < p → A l = 1)
    (periodic : ∀ i l, H (i+((g+n)*r)*l) = H i)
    (reverse : ∀ i, H ((n*r+g)-i) = -H i) :
    ∃ K I J : ℤ, ∃ S : Finset Ix,
      Choices p (g*(r-1)) (n*r+g) k K s t U V I J ∧
      (∀ v, v ∈ S ↔ Admissible (g*(r-1)) K s t U V I J v) ∧
      |∑ v ∈ S, A v.1 * A v.2.1 * H (I-v.1*U+v.2.2*s) *
        H (J+v.1*V+(K-v.2.1-v.2.2)*t)| = 2 := by
  have hk := P.hk
  have hp := P.hp
  have pg : p ≤ g := by
    have gap := P.gap
    rw [P.hg]
    linarith [mul_le_mul_of_nonneg_left (show 2 ≤ q-1 by omega) (show 0 ≤ p-1 by omega)]
  have rp : 0 < r := by
    linarith [mul_pos (show 0 < k+2 by omega) (show 0 < g+p-1 by omega)]
  have sp : 0 < s := by omega
  have scale : Scale (r*s) ((k*s+U)*r) (s*(k+2)*(g+p-1)) k := by
    refine ⟨mul_pos (mul_pos sp (by omega)) (by omega),?_,?_,?_,hk⟩
    · linarith [mul_lt_mul_of_pos_right hr sp]
    · linarith [mul_pos (show 0 < U by omega) rp]
    · linarith [mul_lt_mul_of_pos_right hus rp]
  obtain ⟨a,b,pos,safe⟩ := chooseHalf P scale odd
  have sign : U*t-V*s = 1 ∨ U*t-V*s = -1 := by
    rw [bez]
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp
  obtain ⟨K,I,J,h,hi,hj⟩ := parameters P hr hs ht hu hus hv hvt sign hx hy ty vy et ev pos
  obtain ⟨S,mem⟩ := finiteTerms h
  refine ⟨K,I,J,S,h,mem,?_⟩
  rw [rawBlockSum P hr hsup h pos safe front periodic reverse hx hy sx ty ux vy es et eu ev hi hj S mem]
  have hx' : |x| = 1 := by rcases hx with rfl | rfl <;> simp
  have hy' : |y| = 1 := by rcases hy with rfl | rfl <;> simp
  have sa : ∀ i, |signAt p i| = 1 := by
    intro i
    unfold signAt
    split <;> simp
  simp [abs_mul,hx',hy',sa]

end Quinary.SignStripBlocks
