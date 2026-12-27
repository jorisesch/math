import Std

/-!
Integer part of the zero-cube criterion. The coefficient expansion,
reciprocity, and the application of the sign conditions to primes are
written proofs. No Mathlib import or finite prime search is needed here.
-/
namespace ZeroCube

def z (a : Int) : Int := if a = 0 then 1 else 0
def light (a : Int) : Int := a + z a
def heavy (a : Int) : Int := 3*a + z a

/-- Values are ordered by distance from the distinguished corner. -/
def raw (a b c d e f g h : Int) : Int :=
  heavy a + light b + light c + light d + light (-e) + light (-f) +
    light (-g) + heavy (-h)

def small (x : Int) : Prop := -1 ≤ x ∧ x ≤ 1

theorem upper (a b c d e f g h : Int)
    (ha : small a) (hb : small b) (hc : small c) (hd : small d)
    (he : small e) (hf : small f) (hg : small g) (hh : small h) :
    raw a b c d e f g h ≤ 12 := by
  have l : ∀ x : Int, small x → light x ≤ 1 := by
    intro x hx
    unfold small at hx
    unfold light z
    split <;> omega
  have t : ∀ x : Int, small x → heavy x ≤ 3 := by
    intro x hx
    unfold small at hx
    unfold heavy z
    split <;> omega
  have neg : ∀ x : Int, small x → small (-x) := by
    unfold small
    intros
    omega
  have := t a ha
  have b1 := l b hb
  have c1 := l c hc
  have d1 := l d hd
  have e1 := l (-e) (neg e he)
  have f1 := l (-f) (neg f hf)
  have g1 := l (-g) (neg g hg)
  have h1 := t (-h) (neg h hh)
  unfold raw
  omega

theorem good (a : Int) (ha : 0 ≤ a) : 1 ≤ light a := by
  unfold light z
  split <;> omega

theorem weak (a : Int) (ha : -1 ≤ a) : -1 ≤ light a := by
  unfold light z
  split <;> omega

theorem top (a : Int) : 3*a ≤ heavy a := by
  unfold heavy z
  split <;> omega

/-- With at most one adverse light corner the signed score suffices.
The first two singletons and their opposite doubleton can include
the adverse one. The other three light entries have favorable signs. -/
theorem face (a b c d e f g : Int) (hb : -1 ≤ b) (hc : -1 ≤ c) (hd : -1 ≤ d)
    (he : e ≤ 1) (hf : f ≤ 0) (hg : g ≤ 0)
    (h : (0 ≤ b ∧ 0 ≤ c ∧ (0 ≤ d ∨ e ≤ 0)) ∨
         (0 ≤ d ∧ e ≤ 0 ∧ (0 ≤ b ∨ 0 ≤ c))) :
    3*a + 7 ≤ raw a b c d e f g (-1) := by
  have A := top a
  have B := weak b hb
  have C := weak c hc
  have D := weak d hd
  have E := weak (-e) (by omega)
  have F := good (-f) (by omega)
  have G := good (-g) (by omega)
  have H := top (-(-1))
  unfold raw
  rcases h with ⟨h1,h2,h3|h3⟩ | ⟨h1,h2,h3|h3⟩
  · have := good b h1
    have c1 := good c h2
    have d1 := good d h3
    omega
  · have := good b h1
    have c1 := good c h2
    have e1 := good (-e) (by omega)
    omega
  · have := good d h1
    have e1 := good (-e) (by omega)
    have b1 := good b h3
    omega
  · have := good d h1
    have e1 := good (-e) (by omega)
    have c1 := good c h3
    omega

/-- The repeated neighbor u occurs with weights 1 and -3. -/
theorem reflection (a u v x y : Int) (hu : -1 ≤ u ∧ u ≤ 0)
    (hv : v ≤ 0) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    3*a + 7 ≤ raw a x u y 0 v 0 u := by
  have A := top a
  have X := good x hx
  have Y := good y hy
  have V := good (-v) (by omega)
  have Z := good (-0) (by omega)
  have U : 2 ≤ light u + heavy (-u) := by
    unfold light heavy z
    split <;> split <;> omega
  unfold raw
  omega

/-- Two choices of local test, followed by a third only in the
exceptional second block. All signs have already been normalized. -/
theorem choose (a b c d e f g y : Int)
    (hb : 0 ≤ b) (hc : -1 ≤ c) (hd : small d) (he : small e)
    (hf : -1 ≤ f) (hg : g ≤ 1) (hy : -1 ≤ y)
    (exceptional : f < 0 → 0 ≤ y) :
    3*a+7 ≤ raw a b c 0 d 0 0 (-1) ∨
    3*a+7 ≤ raw a b d f e 0 0 (-1) ∨
    3*a+7 ≤ raw a b e y g 0 0 (-1) := by
  unfold small at hd he
  by_cases h : d ≤ 0
  · left
    apply face <;> omega
  right
  by_cases h' : 0 ≤ f ∨ e ≤ 0
  · left
    apply face <;> omega
  right
  have := exceptional (by omega)
  apply face <;> omega

def ordered (a b c d e f g h : Int) : Prop :=
  a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧ f < g ∧ g < h

theorem reflected_indices (D n x : Int) (lo : 2 ≤ x) (hi : x+1 < n)
    (half : 2*n ≤ D) :
    ordered (x-1) x (n-1) n (D+1-n) (D+2-n) (D+1-x) (D+2-x) ∧
    0 ≤ x-1 ∧ D+2-x ≤ D := by
  unfold ordered
  omega

theorem face_indices (b u v n : Int) (u0 : 0 < u) (uv : u < v)
    (hn : b+2*(u+v) < n) :
    ordered b (b+u) (b+v) (b+u+v) (n-u-v) (n-v) (n-u) n := by
  unfold ordered
  omega

/-- In the exceptional block the long step may lie between v and u+v. -/
theorem exceptional_steps (p q n h : Int)
    (_hp : 3 ≤ p) (hh : h = 1 ∨ h = 2)
    (lo : q+3*p+4 ≤ n) (hole : n ≠ q+3*p+5) :
    let L := n-(q+2*p+1)
    p+h < L ∧ L ≠ p+2*h := by
  dsimp
  omega

end ZeroCube
