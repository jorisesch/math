import Math.NumberTheory.Cyclotomic.Quinary.JumpClasses

/-!
# Grouping the signed contributions into consecutive pairs

The last sign of an odd length list is allowed to stand alone. This makes the
test valid even for truncated columns and avoids a divisibility hypothesis.
-/

open Polynomial Finset
namespace Quinary.Jump

/-- All partial sums, including the initial and final values, lie in [-1,1]. -/
def Safe (s : ℤ) : List ℤ → Prop
  | [] => |s| ≤ 1
  | b :: bs => |s| ≤ 1 ∧ Safe (s+b) bs

lemma Safe.start {s : ℤ} {l : List ℤ} (h : Safe s l) : |s| ≤ 1 := by
  cases l with
  | nil => exact h
  | cons b bs => exact h.1

/-- Each complete pair must cancel. -/
def Paired : List ℤ → Prop
  | [] => True
  | [_] => True
  | a :: b :: bs => a + b = 0 ∧ Paired bs

private theorem paired_iff (l : List ℤ) (hu : ∀ b ∈ l, b = 1 ∨ b = -1) :
    Paired l ↔ Safe 0 l := by
  match l with
  | [] => simp [Paired, Safe]
  | [b] =>
    rcases hu b (by simp) with rfl | rfl <;> simp [Paired, Safe]
  | a :: b :: bs =>
    have ih := paired_iff bs (fun c hc => hu c (by simp [hc]))
    rcases hu a (by simp) with rfl | rfl <;>
      rcases hu b (by simp) with rfl | rfl <;> norm_num [Paired, Safe, ih] <;> intro bad <;> have := bad.start <;> norm_num at this

private lemma repeat_step (b : ℤ) (n : ℕ) (s : ℤ) (l : List ℤ) :
    Safe s (List.replicate n b ++ l) ↔ |s| ≤ 1 ∧ Safe (s + n*b) l := by
  induction n generalizing s with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, Nat.cast_zero, zero_mul, add_zero]
    exact ⟨fun h => ⟨h.start, h⟩, And.right⟩
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, Safe, ih,
      show s + ((n+1 : ℕ) : ℤ)*b = s+b+n*b by push_cast; ring]
    refine ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, ?_, h.2⟩⟩
    have h0 := abs_le.mp h.1
    have h1 := abs_le.mp h.2.start
    apply abs_le.mpr
    rcases le_total 0 b with hb | hb
    · have := mul_nonneg (Int.natCast_nonneg n) hb
      omega
    · have := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg n) hb
      omega

def signs (b : ℤ) : List ℤ := List.replicate b.natAbs (if b < 0 then -1 else 1)

theorem pairs_iff_safe (l : List ℤ) : Paired (l.flatMap signs) ↔ Safe 0 l := by
  rw [paired_iff]
  · suffices ∀ s, Safe s (l.flatMap signs) ↔ Safe s l from this 0
    induction l with
    | nil => simp
    | cons a l ih =>
      intro s
      rw [List.flatMap_cons, signs, repeat_step, ih, Safe]
      have ha : (a.natAbs : ℤ) * (if a < 0 then -1 else 1) = a := by
        by_cases neg : a < 0
        · simp [neg, abs_of_neg neg]
        · simp [neg, abs_of_nonneg (le_of_not_gt neg)]
      rw [ha]
  · intro b hb
    obtain ⟨a, _, h⟩ := List.mem_flatMap.mp hb
    have he := (List.mem_replicate.mp h).2
    rw [he]
    split <;> simp

private lemma safe_snoc (l : List ℤ) (s b : ℤ) :
    Safe s (l ++ [b]) ↔ Safe s l ∧ |s + l.sum + b| ≤ 1 := by
  induction l generalizing s with
  | nil => simp [Safe]
  | cons a l ih =>
    rw [List.cons_append, Safe, Safe, ih, List.sum_cons, ← add_assoc, and_assoc]

private lemma list_sum (d : ℕ → ℤ) (n : ℕ) :
    ((List.range n).map d).sum = ∑ j ∈ range n, d j := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, sum_range_succ, ih]

private lemma safe_range (d : ℕ → ℤ) (n : ℕ) :
    Safe 0 ((List.range n).map d) ↔ ∀ k < n, |∑ j ∈ range (k+1), d j| ≤ 1 := by
  induction n with
  | zero => simp [Safe]
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, safe_snoc, ih,
      zero_add, list_sum d n, ← sum_range_succ, Nat.forall_lt_succ_right]

/-- The use of M-j avoids subtraction of residues in the natural numbers. -/
noncomputable def contribution (M v z j : ℕ) : ℤ :=
  -((cyclotomic M ℤ).coeff j * (psi M).coeff ((z + v*(M-j)) % M))

lemma column_sum {M k : ℕ} (hk : k < M) (v z : ℕ) :
    ∑ j ∈ range (k+1), contribution M v z j = row M v k (z+v*(M-k)) := by
  rw [row, ← sum_neg_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  unfold contribution
  rw [show M-j = k-j+(M-k) by omega, mul_add, add_left_comm z]

/-- Exact consecutive-pair criterion on the expanded columns. -/
theorem pairing {M t v : ℕ} (hM : 2 ≤ M) (ht : t.Prime) (hdiv : ¬ t ∣ M)
    (he : (psi M).natDegree < t) (hd : t ≡ v [MOD M] ∨ t + v ≡ 0 [MOD M]) :
    (∀ i, |(cyclotomic (M*t) ℤ).coeff i| ≤ 1) ↔
      ∀ z : ℕ, Paired (((List.range M).map (contribution M v z)).flatMap signs) := by
  rw [grouped hM ht hdiv he hd]
  simp only [pairs_iff_safe, safe_range]
  constructor
  · intro h z k hk
    rw [column_sum hk]
    exact all_offsets h hk _
  intro h k hk x _ _
  have hc := h (x+v*k) k hk
  rw [column_sum hk, add_assoc, ← mul_add, Nat.add_sub_of_le hk.le, ← row_mod,
    Nat.add_mul_mod_self_right, row_mod] at hc
  exact hc

end Quinary.Jump
