/-
Soundness of the finite check in `M17Checker`: if `checkPoint` accepts a sample point
(X, Y) = (XN/W, YN/W), then every gated sum `F` at that point is at most `B` in absolute value,
whatever the threshold G.
-/
import M17Checker
import Math.NumberTheory.Cyclotomic.M17.Formula

open Finset

namespace M17

open M17C

lemma list_sum_map_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

lemma jj_eq (p : ℕ) [NeZero p] (u v a i h : ℕ) :
    (jj p u v a i h : ℤ) = jjI p u v a i h := by
  have h0 : 0 ≤ ((u : ℤ) * ((a : ℤ) - i * v) - h * v) % (p : ℤ) :=
    Int.emod_nonneg _ (by exact_mod_cast NeZero.ne p)
  simp only [jj, jjI]
  rw [Int.toNat_of_nonneg h0]

lemma wt_eq (p : ℕ) [NeZero p] (u v a i h : ℕ) (fl : ℤ) :
    wt p u v a i h fl = wtI p u v a i h fl := by
  have h0 : 0 ≤ ((jj p u v a i h : ℤ) - u) % (p : ℤ) :=
    Int.emod_nonneg _ (by exact_mod_cast NeZero.ne p)
  have e1 : ((jp p u v a i h : ℕ) : ℤ) = (jjI p u v a i h - u) % p := by
    rw [jp, Int.toNat_of_nonneg h0, jj_eq]
  simp only [wt, wtI, e1, jj_eq]

lemma tv_eq (p W : ℕ) (hp : 0 < p) (hW : 0 < W) (XN YN : ℤ) (v i h : ℕ) :
    tv p ((XN : ℚ) / W) ((YN : ℚ) / W) v i h = ((tnum p XN YN W v i h : ℤ) : ℚ) / W := by
  unfold tv tnum
  have hW' : (W : ℚ) ≠ 0 := by exact_mod_cast hW.ne'
  have : (XN : ℚ) / W - i * ((YN : ℚ) / W) - h * v = (((XN - i * YN - h * v * W : ℤ)) : ℚ) / W := by
    push_cast; field_simp
  rw [this, qmod_intCast_div p W hp hW]
  push_cast; rfl

lemma sum_map_flatMap {α β M : Type*} [AddCommMonoid M] (L : List α) (f : α → List β) (g : β → M) :
    ((L.flatMap f).map g).sum = (L.map fun x => ((f x).map g).sum).sum := by
  induction L with
  | nil => simp
  | cons x L ih => simp [List.flatMap_cons, ih]

/-- the gated sum over a list. -/
def gsum (p W u v a : ℤ) (G : ℚ) (L : List (ℤ × ℕ × ℕ)) : ℤ :=
  (L.map fun e => if (e.1 : ℚ) / W ≤ G then term p W u v a e else 0).sum

lemma F_eq_gsum (p W : ℕ) [NeZero p] (hW : 0 < W) (XN YN : ℤ) (u v a : ℕ) (G : ℚ) :
    F p u v a ((XN : ℚ) / W) ((YN : ℚ) / W) G = gsum p W u v a G (entries p XN YN W v) := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  unfold F gsum entries
  rw [sum_map_flatMap, list_sum_map_range]
  apply sum_congr rfl
  intro h hh
  rw [List.map_map, list_sum_map_range]
  apply sum_congr rfl
  intro i _
  simp only [Function.comp, tv_eq p W hp hW XN YN v i h]
  have hfl : ⌊((tnum p XN YN W v i h : ℤ) : ℚ) / (W : ℚ)⌋ = tnum p XN YN W v i h / (W : ℤ) := by
    have := Rat.floor_intCast_div_natCast (tnum p XN YN W v i h) W
    simpa using this
  rw [hfl, wt_eq]
  have hh2 : h < 2 := mem_range.1 hh
  unfold term
  interval_cases h <;> simp

lemma gsum_perm (p W u v a : ℤ) (G : ℚ) {L L' : List (ℤ × ℕ × ℕ)} (h : L.Perm L') :
    gsum p W u v a G L = gsum p W u v a G L' := by
  unfold gsum; exact (h.map _).sum_eq

/-- on a list sorted by its first entries, the gated sum is a prefix sum. -/
lemma gsum_sorted (p W u v a : ℤ) (hW : 0 < W) (G : ℚ) :
    ∀ L : List (ℤ × ℕ × ℕ), L.Pairwise (fun x y => decide (x.1 ≤ y.1) = true) →
      ∃ n, gsum p W u v a G L = ((L.take n).map (term p W u v a)).sum
  | [], _ => ⟨0, by simp [gsum]⟩
  | e :: L, hs => by
    rw [List.pairwise_cons] at hs
    by_cases he : (e.1 : ℚ) / W ≤ G
    · obtain ⟨n, hn⟩ := gsum_sorted p W u v a hW G L hs.2
      refine ⟨n + 1, ?_⟩
      simp only [gsum, List.map_cons, List.sum_cons, if_pos he, List.take_succ_cons] at hn ⊢
      rw [← hn]
    · refine ⟨0, ?_⟩
      simp only [gsum, List.map_cons, List.sum_cons, if_neg he, List.take_zero, List.map_nil,
        List.sum_nil, zero_add]
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      have hle : e.1 ≤ y.1 := by simpa using hs.1 y hy
      have hW' : (0 : ℚ) < W := by exact_mod_cast hW
      have : ¬ ((y.1 : ℚ) / W ≤ G) := by
        intro h'
        apply he
        refine le_trans ?_ h'
        apply div_le_div_of_nonneg_right _ hW'.le
        exact_mod_cast hle
      simp [this]

lemma prefOK_spec (B p W u v a : ℤ) :
    ∀ (L : List (ℤ × ℕ × ℕ)) (s : ℤ), prefOK B p W u v a s L = true → -B ≤ s → s ≤ B →
      ∀ n, -B ≤ s + ((L.take n).map (term p W u v a)).sum ∧
        s + ((L.take n).map (term p W u v a)).sum ≤ B
  | [], s, _, h1, h2, n => by simp [h1, h2]
  | e :: L, s, hok, h1, h2, n => by
    simp only [prefOK, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨hl, hu⟩, hrest⟩ := hok
    cases n with
    | zero => simp [h1, h2]
    | succ n =>
      have := prefOK_spec B p W u v a L _ hrest hl hu n
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
      constructor <;> linarith [this.1, this.2]

/-- **Soundness of one sample point.** -/
theorem checkPoint_sound (p : ℕ) [NeZero p] (B : ℤ) (hB : 0 ≤ B) (hard : ℕ → ℕ → Bool)
    (XN YN : ℤ) (W : ℕ) (hW : 0 < W) (hc : checkPoint p B hard XN YN W = true)
    (u v a : ℕ) (hu : 0 < u) (hup : u < p) (hv : 0 < v) (hvp : v < p) (huv : hard u v = true)
    (ha : a < p) (G : ℚ) :
    |F p u v a ((XN : ℚ) / W) ((YN : ℚ) / W) G| ≤ B := by
  unfold checkPoint at hc
  rw [List.all_eq_true] at hc
  have hcv := hc v (List.mem_range.2 hvp)
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.not_eq_true'] at hcv
  rcases hcv with hv0 | hcv
  · omega
  have hcu := hcv u hup
  rcases hcu with (hu0 | hnh) | hcu
  · omega
  · rw [huv] at hnh; exact absurd hnh (by decide)
  have hca := hcu a ha
  rw [F_eq_gsum p W hW XN YN u v a G,
    gsum_perm _ _ _ _ _ G (List.mergeSort_perm (entries p XN YN W v) _).symm]
  have hWz : (0 : ℤ) < W := by exact_mod_cast hW
  have hsorted := List.pairwise_mergeSort (le := fun x y : ℤ × ℕ × ℕ => decide (x.1 ≤ y.1))
    (by intro x y z h1 h2; simp only [decide_eq_true_eq] at *; omega)
    (by intro x y; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
    (entries p XN YN W v)
  obtain ⟨n, hn⟩ := gsum_sorted p W u v a hWz G _ hsorted
  have hW' : ((W : ℕ) : ℤ) = (W : ℤ) := rfl
  rw [hn]
  have := prefOK_spec B p W u v a _ 0 hca (by linarith) hB n
  simp only [zero_add] at this
  rw [abs_le]
  exact this

end M17
