import Std

/-!
The twelve-term list estimate from "Midpoint balance modulo eight",
pages 3–4. Standalone Lean 4, no Mathlib. The hypotheses are the
scaled length bounds of the paper, not a claim about prime orders in Lean.

For B > 0, grid B R b h counts the points b + j B, j an integer, in
[h, R-h]. Indeed the largest allowed j is floor((R-h-b)/B), and
the smallest is -floor((b-h)/B).
-/
namespace MidpointList

def grid (B R b h : Int) : Int :=
  max 0 (1 + (R-h-b)/B + (b-h)/B)

variable {B R b h k : Int}

theorem nonneg : 0 ≤ grid B R b h := by unfold grid; omega

theorem smaller (hB : 0 < B) (hh : h ≤ k) : grid B R b k ≤ grid B R b h := by
  have h₁ := Int.ediv_le_ediv hB (show R-k-b ≤ R-h-b by omega)
  have h₂ := Int.ediv_le_ediv hB (show b-k ≤ b-h by omega)
  unfold grid
  omega

private theorem opposite (hB : 0 < B) {m : Int} (hm : R-h-k < m*B) :
    (R-h-b)/B + (b-k)/B < m := by
  have h₁ := Int.ediv_mul_le (R-h-b) (by omega : B ≠ 0)
  have h₂ := Int.ediv_mul_le (b-k) (by omega : B ≠ 0)
  apply Int.lt_of_le_of_lt _ ((Int.ediv_lt_iff_lt_mul hB).mpr hm)
  apply (Int.le_ediv_iff_mul_le hB).mpr
  rw [Int.add_mul]
  omega

theorem pair (hB : 0 < B) (a : 0 < grid B R b h) (c : 0 < grid B R b k)
    {m : Int} (hm : R-h-k < m*B) : grid B R b h + grid B R b k ≤ 2*m := by
  have h₁ := opposite (b := b) hB hm
  have h₂ := opposite (R := R) (b := b) (h := k) (k := h) (m := m) hB (by omega)
  unfold grid at *
  omega

theorem length (hB : 0 < B) (a : 0 < grid B R b h) :
    grid B R b h * B ≤ B + R - 2*h := by
  have h₁ := Int.ediv_mul_le (R-h-b) (by omega : B ≠ 0)
  have h₂ := Int.ediv_mul_le (b-h) (by omega : B ≠ 0)
  have he : grid B R b h = 1 + (R-h-b)/B + (b-h)/B := by
    unfold grid at *
    omega
  rw [he, Int.add_mul, Int.add_mul, Int.one_mul]
  omega

theorem active (hB : 0 < B) (a : 0 < grid B R b h) : 2*h ≤ R := by
  have := length hB a
  have hh := Int.mul_le_mul_of_nonneg_right (show 1 ≤ grid B R b h by omega)
    (show 0 ≤ B by omega)
  rw [Int.one_mul] at hh
  omega

private theorem small {v : Int} (hB : 0 < B) (a : v*B < 13*B) : v ≤ 12 := by
  by_cases H : 13 ≤ v
  · have := Int.mul_le_mul_of_nonneg_right H (show 0 ≤ B by omega)
    omega
  omega

private theorem complementary (hB : 0 < B) (hr : 2*R < 5*B) (hl : R < B+h+k) (hh : 0 ≤ h) (hk : 0 ≤ k) :
    grid B R b h + grid B R b k ≤ 3 := by
  by_cases ch : 0 < grid B R b h
  · by_cases ck : 0 < grid B R b k
    · have := pair hB ch ck (m := 1) (by omega)
      omega
    have := pair hB ch ch (m := 3) (by omega)
    omega
  by_cases ck : 0 < grid B R b k
  · have := pair hB ck ck (m := 3) (by omega)
    omega
  omega

/-- Count all eight subsets of the three shifts with multiplicity. -/
theorem twelve (B R b x y z : Int) (hB : 0 < B) (hx : 0 < x)
    (hxy : x < y) (hyz : y < z)
    (h₀ : R < 10*B) (h₁ : 5*R < 30*B + 4*x)
    (h₂ : 10*R < 30*B + 7*(x+y)) (h₃ : 5*R < 5*B + 3*(x+y+z))
    (hw : 2*z ≤ R → x+y+z < 9*B) :
    grid B R b 0 + grid B R b x + grid B R b y + grid B R b z +
    grid B R b (x+y) + grid B R b (x+z) + grid B R b (y+z) +
    grid B R b (x+y+z) ≤ 12 := by
  have sub := fun {h k : Int} (hh : h ≤ k) => smaller (R := R) (b := b) hB hh
  have ox := sub (show 0 ≤ x by omega)
  have xy := sub (show x ≤ y by omega)
  have yz := sub (show y ≤ z by omega)
  have yp := sub (show y ≤ x+y by omega)
  have zx := sub (show z ≤ x+z by omega)
  have pp := sub (show x+y ≤ x+z by omega)
  have pq := sub (show x+z ≤ y+z by omega)
  have pt := sub (show y+z ≤ x+y+z by omega)
  by_cases ax : 0 < grid B R b x
  · have ao : 0 < grid B R b 0 := by omega
    by_cases ay : 0 < grid B R b y
    · by_cases az : 0 < grid B R b z
      · have hz := active hB az
        by_cases ap : 0 < grid B R b (x+y)
        · have hu := active hB ap
          have hr : 2*R < 5*B := by omega
          have c₁ := complementary (b := b) (h := 0) (k := x+y+z) hB hr (by omega) (by omega) (by omega)
          have c₂ := complementary (b := b) (h := x) (k := y+z) hB hr (by omega) (by omega) (by omega)
          have c₃ := complementary (b := b) (h := y) (k := x+z) hB hr (by omega) (by omega) (by omega)
          have c₄ := complementary (b := b) (h := z) (k := x+y) hB hr (by omega) (by omega) (by omega)
          omega
        have hw' := hw hz
        have l₀ := length hB ao
        have l₁ := length hB ax
        have l₂ := length hB ay
        have l₃ := length hB az
        have hs : grid B R b 0 + grid B R b x + grid B R b y + grid B R b z ≤ 12 := by
          apply small hB
          simp only [Int.add_mul]
          omega
        omega
      by_cases ap : 0 < grid B R b (x+y)
      · have c₁ := pair hB ao ap (m := 3) (by omega)
        have c₂ := pair hB ax ay (m := 3) (by omega)
        omega
      have hy := active hB ay
      have l₀ := length hB ao
      have l₁ := length hB ax
      have l₂ := length hB ay
      have hs : grid B R b 0 + grid B R b x + grid B R b y ≤ 12 := by
        apply small hB
        simp only [Int.add_mul]
        omega
      omega
    have := pair hB ao ax (m := 6) (by omega)
    omega
  by_cases ao : 0 < grid B R b 0
  · have := pair hB ao ao (m := 10) (by omega)
    omega
  omega

#print axioms twelve
end MidpointList
