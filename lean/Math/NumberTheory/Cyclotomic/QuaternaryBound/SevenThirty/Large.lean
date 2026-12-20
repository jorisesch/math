import Math.NumberTheory.Cyclotomic.QuaternaryBound.SevenThirty.Finite

/-!
# The finite inequality for primes p ≥ 101

For p ≥ 101 the column bound J(b, W) is compared with the normalized bound `STC.jup` of a box
containing (b/p, B/p, d/p), for any width bound w ≥ W/q (`Jcol_le_jup`). The selection is two
runs of positions: x positions after the end of the shorter arc and the first y positions,
with x/p and y/p the lengths chosen by `STC.jup`. The arc counts satisfy
A_t ≤ q·(1/2 − t/p)₊ because q > p, and the sums over the runs are bounded by the integrals of
these linear functions plus an error of one position, which `STC.eps` = 1/101 ≥ 1/p covers.

`bestSel` picks an admissible selection with the largest deficit sum, so its column bound is
at most that of any admissible selection. `large_good` derives the finite inequality (1) of the
draft for every p ≥ 101 from the box certificate `STC.boxes`.
-/

open Finset

namespace QuaternaryBound

/-! ## The best selection -/

/-- The admissible selections. -/
def admSel (p B d b : ℕ) : Finset (Finset ℕ) :=
  (range (max b B)).powerset.filter fun S => S.card + C0g p d b B (p - b) B ≤ max b B + McG p B b B

lemma mem_admSel {p B d b : ℕ} {S : Finset ℕ} : S ∈ admSel p B d b ↔ SelOK p B d b S := by
  unfold admSel SelOK
  rw [Finset.mem_filter, Finset.mem_powerset]

lemma admSel_nonempty {p B d b : ℕ} (hdB : d ≤ B) (hB : 2 * B ≤ p) :
    (admSel p B d b).Nonempty :=
  ⟨∅, mem_admSel.2 ⟨Finset.empty_subset _, by simpa using C0_le (b := b) hdB hB⟩⟩

/-- An admissible selection with the largest deficit sum (the empty one if none exists). -/
noncomputable def bestSel (p q B d b W : ℕ) : Finset ℕ := by
  classical
  exact if h : (admSel p B d b).Nonempty then
    Classical.choose ((admSel p B d b).exists_max_image
      (fun S => ∑ w ∈ S, (W - posCnt p q b B w)) h)
  else ∅

lemma bestSel_spec {p q B d b W : ℕ} (hdB : d ≤ B) (hB : 2 * B ≤ p) :
    SelOK p B d b (bestSel p q B d b W) ∧ ∀ S, SelOK p B d b S →
      ∑ w ∈ S, (W - posCnt p q b B w) ≤ ∑ w ∈ bestSel p q B d b W, (W - posCnt p q b B w) := by
  classical
  have hne := admSel_nonempty (b := b) hdB hB
  unfold bestSel
  rw [dif_pos hne]
  obtain ⟨h1, h2⟩ := Classical.choose_spec ((admSel p B d b).exists_max_image
    (fun S => ∑ w ∈ S, (W - posCnt p q b B w)) hne)
  exact ⟨mem_admSel.1 h1, fun S hS => h2 S (mem_admSel.2 hS)⟩

/-- The best selection gives the smallest column bound. -/
lemma Jcol_bestSel {p q B d b W : ℕ} (hdB : d ≤ B) (hB : 2 * B ≤ p) {S : Finset ℕ}
    (hS : SelOK p B d b S) : Jcol p q B d b W (bestSel p q B d b W) ≤ Jcol p q B d b W S := by
  have h := (bestSel_spec (q := q) (W := W) hdB hB).2 S hS
  unfold Jcol Jgen
  exact min_le_min le_rfl (Nat.sub_le_sub_left h _)

lemma bestSel_ok {p q B d : ℕ} (hdB : d ≤ B) (hB : 2 * B ≤ p) (b W : ℕ) :
    SelOK p B d b (bestSel p q B d b W) := (bestSel_spec hdB hB).1

/-! ## Arc counts -/

lemma Acnt_le_q {p q : ℕ} (hp : p % 2 = 1) (hp3 : 3 ≤ p) (hq : p < q) (t : ℕ) :
    (Acnt p q t : ℚ) ≤ (q : ℚ) * max 0 (1 / 2 - (t : ℚ) / p) := by
  obtain ⟨P, rfl⟩ : ∃ P, p = 2 * P + 1 := ⟨p / 2, by omega⟩
  have hP1 : (2 * P + 1 - 1) / 2 = P := by omega
  have hP2 : (2 * P + 1 + 1) / 2 = P + 1 := by omega
  unfold Acnt
  rw [hP1, hP2]
  have hp0 : (0 : ℚ) < 2 * P + 1 := by positivity
  by_cases ht : t ≤ P
  · have h1 : ((q * (P - t) + (P + 1)) / (2 * P + 1) : ℕ) ≤
        ((q * (P - t) + (P + 1) : ℕ) : ℚ) / (2 * P + 1 : ℕ) := Nat.cast_div_le
    refine le_trans h1 (le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)))
    push_cast [Nat.cast_sub ht]
    rw [div_le_iff₀ hp0]
    have hq' : (2 * P + 1 : ℚ) + 1 ≤ q := by exact_mod_cast hq
    have : (q : ℚ) * (1 / 2 - t / (2 * P + 1)) * (2 * P + 1) = q * ((2 * P + 1) / 2 - t) := by
      field_simp
    rw [this]
    nlinarith
  · have : P - t = 0 := by omega
    rw [this, mul_zero, zero_add, Nat.div_eq_of_lt (by omega)]
    push_cast
    exact mul_nonneg (by positivity) (le_max_left _ _)

lemma pos_shift {p : ℚ} (hp : 0 < p) {t T : ℕ} (h : t ≤ T) :
    max 0 (1 / 2 - (t : ℚ) / p) ≤ max 0 (1 / 2 - (T : ℚ) / p) + ((T : ℚ) - t) / p := by
  have hT : (t : ℚ) ≤ T := by exact_mod_cast h
  have e : (1 / 2 - (t : ℚ) / p) = (1 / 2 - (T : ℚ) / p) + ((T : ℚ) - t) / p := by ring
  have h0 : 0 ≤ ((T : ℚ) - t) / p := div_nonneg (by linarith) hp.le
  rw [e]
  apply max_le
  · exact add_nonneg (le_max_left _ _) h0
  · have := le_max_right (0 : ℚ) (1 / 2 - (T : ℚ) / p); linarith

lemma sum_succ_id (n : ℕ) : ∑ j ∈ range n, ((j : ℚ) + 1) = n * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-! ## The two runs of positions -/

lemma posCnt_run1 (p q b B j : ℕ) (hj : j < hgt b B) :
    posCnt p q b B (min b B + j) = Acnt p q (hgt b B - 1 - j) := by
  unfold posCnt hgt at *
  rcases le_total b B with h | h
  · rw [min_eq_left h, max_eq_right h] at *
    rw [if_neg (by omega), if_pos (by omega), zero_add]
    congr 1; omega
  · rw [min_eq_right h, max_eq_left h] at *
    rw [if_pos (by omega), if_neg (by omega), add_zero]
    congr 1; omega

lemma posCnt_run2 (p q b B j : ℕ) (hj : j < min b B) :
    posCnt p q b B j = Acnt p q (max b B - 1 - j) + Acnt p q (min b B - 1 - j) := by
  unfold posCnt
  rcases le_total b B with h | h
  · rw [min_eq_left h, max_eq_right h] at *
    rw [if_pos (by omega), if_pos (by omega), add_comm]
  · rw [min_eq_right h, max_eq_left h] at *
    rw [if_pos (by omega), if_pos (by omega)]

/-- The selection of two runs. -/
def runSel (b B x y : ℕ) : Finset ℕ := Ico (min b B) (min b B + x) ∪ range y

lemma runSel_ok {p B d b x y : ℕ} (hx : x ≤ hgt b B) (hy : y ≤ min b B)
    (hxy : x + y + C0g p d b B (p - b) B ≤ max b B + McG p B b B) :
    SelOK p B d b (runSel b B x y) := by
  have hdis : Disjoint (Ico (min b B) (min b B + x)) (range y) := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    rw [Finset.mem_Ico] at h1; rw [Finset.mem_range] at h2; omega
  have hh : hgt b B + min b B = max b B := by
    unfold hgt; have := min_le_max (a := b) (b := B); omega
  refine ⟨fun w hw => ?_, ?_⟩
  · rw [Finset.mem_range]
    unfold runSel at hw
    rw [Finset.mem_union, Finset.mem_Ico, Finset.mem_range] at hw
    omega
  · unfold runSel
    rw [Finset.card_union_of_disjoint hdis, Nat.card_Ico, Finset.card_range]
    omega

lemma runSel_sum (p q b B x y W : ℕ) (hx : x ≤ hgt b B) (hy : y ≤ min b B) :
    ∑ w ∈ runSel b B x y, ((W : ℚ) - posCnt p q b B w)
      = (x + y) * W - (∑ j ∈ range x, (Acnt p q (hgt b B - 1 - j) : ℚ)
        + ∑ j ∈ range y, ((Acnt p q (max b B - 1 - j) : ℚ) + Acnt p q (min b B - 1 - j))) := by
  have hdis : Disjoint (Ico (min b B) (min b B + x)) (range y) := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    rw [Finset.mem_Ico] at h1; rw [Finset.mem_range] at h2; omega
  unfold runSel
  rw [Finset.sum_union hdis, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  have e1 : ∀ j ∈ range x, ((W : ℚ) - posCnt p q b B (min b B + j))
      = W - Acnt p q (hgt b B - 1 - j) := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [posCnt_run1 p q b B j (by omega)]
  have e2 : ∀ j ∈ range y, ((W : ℚ) - posCnt p q b B j)
      = W - (Acnt p q (max b B - 1 - j) + Acnt p q (min b B - 1 - j)) := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [posCnt_run2 p q b B j (by omega)]; push_cast; ring
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

lemma run1_le {p q b B x : ℕ} (hp : p % 2 = 1) (hp3 : 3 ≤ p) (hq : p < q) (hx : x ≤ hgt b B) :
    ∑ j ∈ range x, (Acnt p q (hgt b B - 1 - j) : ℚ)
      ≤ q * (x * max 0 (1 / 2 - (hgt b B : ℚ) / p) + x * (x + 1) / (2 * p)) := by
  have hp0 : (0 : ℚ) < p := by exact_mod_cast (show 0 < p by omega)
  have key : ∀ j ∈ range x, (Acnt p q (hgt b B - 1 - j) : ℚ)
      ≤ q * (max 0 (1 / 2 - (hgt b B : ℚ) / p) + ((j : ℚ) + 1) / p) := by
    intro j hj
    rw [Finset.mem_range] at hj
    refine le_trans (Acnt_le_q hp hp3 hq _) (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have := pos_shift hp0 (t := hgt b B - 1 - j) (T := hgt b B) (by omega)
    have e : ((hgt b B : ℕ) : ℚ) - ((hgt b B - 1 - j : ℕ) : ℚ) = j + 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    rw [e] at this
    exact this
  refine le_trans (Finset.sum_le_sum key) (le_of_eq ?_)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, ← Finset.sum_div, sum_succ_id]
  ring

lemma run2_le {p q b B y : ℕ} (hp : p % 2 = 1) (hp3 : 3 ≤ p) (hq : p < q) (hy : y ≤ min b B) :
    ∑ j ∈ range y, ((Acnt p q (max b B - 1 - j) : ℚ) + Acnt p q (min b B - 1 - j))
      ≤ q * (y * (max 0 (1 / 2 - (max b B : ℕ) / (p : ℚ)) + max 0 (1 / 2 - (min b B : ℕ) / (p : ℚ)))
        + y * (y + 1) / p) := by
  have hp0 : (0 : ℚ) < p := by exact_mod_cast (show 0 < p by omega)
  have hmm := min_le_max (a := b) (b := B)
  have key : ∀ j ∈ range y, ((Acnt p q (max b B - 1 - j) : ℚ) + Acnt p q (min b B - 1 - j))
      ≤ q * ((max 0 (1 / 2 - (max b B : ℕ) / (p : ℚ)) + max 0 (1 / 2 - (min b B : ℕ) / (p : ℚ)))
        + 2 * (((j : ℚ) + 1) / p)) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have a1 := le_trans (Acnt_le_q hp hp3 hq (max b B - 1 - j))
      (mul_le_mul_of_nonneg_left (pos_shift hp0 (t := max b B - 1 - j) (T := max b B)
        (by omega)) (by positivity : (0 : ℚ) ≤ q))
    have a2 := le_trans (Acnt_le_q hp hp3 hq (min b B - 1 - j))
      (mul_le_mul_of_nonneg_left (pos_shift hp0 (t := min b B - 1 - j) (T := min b B)
        (by omega)) (by positivity : (0 : ℚ) ≤ q))
    have e1 : ((max b B : ℕ) : ℚ) - ((max b B - 1 - j : ℕ) : ℚ) = j + 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    have e2 : ((min b B : ℕ) : ℚ) - ((min b B - 1 - j : ℕ) : ℚ) = j + 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    rw [e1] at a1
    rw [e2] at a2
    linarith
  refine le_trans (Finset.sum_le_sum key) (le_of_eq ?_)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_div, sum_succ_id]
  ring

/-! ## The column bound in rationals -/

lemma Jcol_le_rat {p q B d b W : ℕ} {S : Finset ℕ} (hS : SelOK p B d b S) :
    (Jcol p q B d b W S : ℚ) ≤ W * max (C0g p d b B (p - b) B) (C1g p B d b B) ∧
      (Jcol p q B d b W S : ℚ)
        ≤ W * (max b B + McG p B b B) - ∑ w ∈ S, ((W : ℚ) - posCnt p q b B w) := by
  unfold Jcol Jgen
  constructor
  · have := min_le_left (W * max (C0g p d b B (p - b) B) (C1g p B d b B))
      (W * (max b B + McG p B b B) - ∑ w ∈ S, (W - posCnt p q b B w))
    exact_mod_cast this
  · have hmin := min_le_right (W * max (C0g p d b B (p - b) B) (C1g p B d b B))
      (W * (max b B + McG p B b B) - ∑ w ∈ S, (W - posCnt p q b B w))
    have hsumle : ∑ w ∈ S, (W - posCnt p q b B w) ≤ W * (max b B + McG p B b B) := by
      have h1 : ∑ w ∈ S, (W - posCnt p q b B w) ≤ ∑ _w ∈ S, W :=
        Finset.sum_le_sum (fun w _ => Nat.sub_le _ _)
      rw [Finset.sum_const, smul_eq_mul] at h1
      have h2 : S.card ≤ max b B + McG p B b B := by have := hS.2; omega
      calc _ ≤ S.card * W := h1
        _ ≤ (max b B + McG p B b B) * W := Nat.mul_le_mul_right _ h2
        _ = _ := by ring
    have h1 := (Nat.cast_le (α := ℚ)).2 hmin
    rw [Nat.cast_sub hsumle] at h1
    have h2 : ∑ w ∈ S, ((W : ℚ) - posCnt p q b B w) ≤ ∑ w ∈ S, ((W - posCnt p q b B w : ℕ) : ℚ) := by
      apply Finset.sum_le_sum
      intro w _
      rcases le_total (posCnt p q b B w) W with h | h
      · rw [Nat.cast_sub h]
      · rw [Nat.sub_eq_zero_of_le h]
        have : (W : ℚ) ≤ posCnt p q b B w := by exact_mod_cast h
        push_cast; linarith
    push_cast at h1 ⊢
    linarith

lemma cast_hgt (x y : ℕ) : ((hgt x y : ℕ) : ℚ) = |(x : ℚ) - y| := by
  unfold hgt
  rcases le_total x y with h | h
  · rw [max_eq_right h, min_eq_left h, Nat.cast_sub h, abs_of_nonpos (by
      have : (x : ℚ) ≤ y := by exact_mod_cast h
      linarith)]
    ring
  · rw [max_eq_left h, min_eq_right h, Nat.cast_sub h, abs_of_nonneg (by
      have : (y : ℚ) ≤ x := by exact_mod_cast h
      linarith)]

lemma abs_bounds {z lo hi : ℚ} (h1 : lo ≤ z) (h2 : z ≤ hi) :
    STC.absLo lo hi ≤ |z| ∧ |z| ≤ STC.absHi lo hi := by
  show max 0 (max lo (-hi)) ≤ |z| ∧ |z| ≤ max hi (-lo)
  constructor
  · apply max_le (abs_nonneg _)
    apply max_le
    · exact le_trans h1 (le_abs_self z)
    · have := neg_abs_le z; linarith
  · rcases abs_cases z with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
    · exact le_trans h2 (le_max_left _ _)
    · exact le_trans (by linarith) (le_max_right _ _)

/-- Facts on the fitted lengths. -/
lemma fitXY_spec (x0 y0 kap : ℚ) (hx : 0 ≤ x0) (hy : 0 ≤ y0) :
    0 ≤ (STC.fitXY x0 y0 kap).1 ∧ (STC.fitXY x0 y0 kap).1 ≤ x0 ∧
      0 ≤ (STC.fitXY x0 y0 kap).2 ∧ (STC.fitXY x0 y0 kap).2 ≤ y0 ∧
      (STC.fitXY x0 y0 kap).1 + (STC.fitXY x0 y0 kap).2 ≤ max kap 0 := by
  unfold STC.fitXY
  split_ifs with h1 h2
  · exact ⟨hx, le_rfl, hy, le_rfl, le_trans h1 (le_max_left _ _)⟩
  · have hs : 0 < x0 + y0 := by linarith
    have hr : kap / (x0 + y0) ≤ 1 := by rw [div_le_one hs]; linarith
    have hr0 : 0 ≤ kap / (x0 + y0) := div_nonneg h2.le hs.le
    have e1 : x0 * kap / (x0 + y0) = x0 * (kap / (x0 + y0)) := by ring
    have e2 : y0 * kap / (x0 + y0) = y0 * (kap / (x0 + y0)) := by ring
    have e3 : x0 * kap / (x0 + y0) + y0 * kap / (x0 + y0) = kap := by field_simp
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [e1]; positivity
    · rw [e1]; nlinarith
    · rw [e2]; positivity
    · rw [e2]; nlinarith
    · show x0 * kap / (x0 + y0) + y0 * kap / (x0 + y0) ≤ max kap 0
      rw [e3]; exact le_max_left _ _
  · exact ⟨le_rfl, hx, le_rfl, hy, by simp⟩

/-- The final algebra of the run bound. -/
lemma loss_alg {w X Y Lr Mr φh φL φl Lh Mh hl Ll ll e xg yg pinv A Bp : ℚ}
    (hw : 0 ≤ w) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hL : Lr ≤ Lh) (hM : Mr ≤ Mh)
    (hφh : φh ≤ max 0 (1 / 2 - hl)) (hφL : φL ≤ max 0 (1 / 2 - Ll)) (hφl : φl ≤ max 0 (1 / 2 - ll))
    (hpinv : pinv ≤ e) (hpinv0 : 0 ≤ pinv) (hXg : X ≤ xg) (hYg : Y ≤ yg) (hXl : xg - pinv ≤ X)
    (hYl : yg - pinv ≤ Y)
    (hA : A = w - max 0 (1 / 2 - hl) - e / 2) (hB : Bp = w - max 0 (1 / 2 - Ll) - max 0 (1 / 2 - ll) - e)
    (hxa : xg = 0 ∨ 0 ≤ A - xg / 2) (hyb : yg = 0 ∨ 0 ≤ Bp - yg) :
    w * (Lr + Mr - X - Y) + X * φh + X * (X + pinv) / 2 + Y * (φL + φl) + Y * (Y + pinv)
      ≤ w * (Lh + Mh) - max 0 (xg - e) * (A - xg / 2) - max 0 (yg - e) * (Bp - yg) := by
  have f1 : w * (Lr + Mr) ≤ w * (Lh + Mh) := mul_le_mul_of_nonneg_left (by linarith) hw
  have gx : A - xg / 2 ≤ w - φh - X / 2 - pinv / 2 := by rw [hA]; linarith
  have gy : Bp - yg ≤ w - φL - φl - Y - pinv := by rw [hB]; linarith
  have tx : max 0 (xg - e) * (A - xg / 2) ≤ X * (w - φh - X / 2 - pinv / 2) := by
    rcases hxa with h | h
    · have : X = 0 := by linarith
      subst this
      rw [h, show max (0 : ℚ) (0 - e) = 0 from max_eq_left (by linarith [hpinv0, hpinv])]
      simp
    · have m1 : max 0 (xg - e) ≤ X := max_le hX (by linarith)
      calc max 0 (xg - e) * (A - xg / 2) ≤ X * (A - xg / 2) :=
            mul_le_mul_of_nonneg_right m1 h
        _ ≤ X * (w - φh - X / 2 - pinv / 2) := mul_le_mul_of_nonneg_left gx hX
  have ty : max 0 (yg - e) * (Bp - yg) ≤ Y * (w - φL - φl - Y - pinv) := by
    rcases hyb with h | h
    · have : Y = 0 := by linarith
      subst this
      rw [h, show max (0 : ℚ) (0 - e) = 0 from max_eq_left (by linarith [hpinv0, hpinv])]
      simp
    · have m1 : max 0 (yg - e) ≤ Y := max_le hY (by linarith)
      calc max 0 (yg - e) * (Bp - yg) ≤ Y * (Bp - yg) := mul_le_mul_of_nonneg_right m1 h
        _ ≤ Y * (w - φL - φl - Y - pinv) := mul_le_mul_of_nonneg_left gy hY
  nlinarith

/-- **The column bound against a box.** If b/p, B/p, d/p lie in the box and W ≤ q·w, some
admissible selection gives J ≤ p·q·`STC.jup` of the box. -/
theorem Jcol_le_jup {p q B d b W : ℕ} (hp : p % 2 = 1) (hp101 : 101 ≤ p) (hq : p < q)
    (hdB : d ≤ B) (hB : 2 * B ≤ p) (hbp : b ≤ p)
    {b1 b2 g1 g2 d1 d2 w : ℚ} (hb1 : b1 ≤ b / p) (hb2 : (b : ℚ) / p ≤ b2) (hg1 : g1 ≤ B / p)
    (hg2 : (B : ℚ) / p ≤ g2) (hd1 : d1 ≤ d / p) (hd2 : (d : ℚ) / p ≤ d2) (hw0 : 0 ≤ w)
    (hw : (W : ℚ) ≤ q * w) :
    ∃ S, SelOK p B d b S ∧ (Jcol p q B d b W S : ℚ) ≤ p * q * STC.jup b1 b2 g1 g2 d1 d2 w := by
  have hp0 : (0 : ℚ) < p := by exact_mod_cast (show 0 < p by omega)
  have hq0 : (0 : ℚ) < q := by exact_mod_cast (show 0 < q by omega)
  have hpinv : 1 / (p : ℚ) ≤ STC.eps := by
    show 1 / (p : ℚ) ≤ 1 / 101
    apply one_div_le_one_div_of_le (by norm_num)
    exact_mod_cast hp101
  have hpinv0 : 0 ≤ 1 / (p : ℚ) := by positivity
  -- normalized lengths
  set βr : ℚ := b / p
  set γr : ℚ := B / p
  set δr : ℚ := d / p
  have hdBr : δr ≤ γr := div_le_div_of_nonneg_right (by exact_mod_cast hdB) hp0.le
  have hBr : 2 * γr ≤ 1 := by
    rw [show 2 * γr = (2 * B : ℕ) / (p : ℚ) by push_cast; ring, div_le_one hp0]
    exact_mod_cast hB
  have hβ1 : βr ≤ 1 := by rw [div_le_one hp0]; exact_mod_cast hbp
  have hβ0 : 0 ≤ βr := by positivity
  have hδ0 : 0 ≤ δr := by positivity
  -- the constants of J, normalized
  have eL : ((max b B : ℕ) : ℚ) / p = max βr γr := by
    rw [Nat.cast_max, max_div_div_right hp0.le]
  have el : ((min b B : ℕ) : ℚ) / p = min βr γr := by
    rw [Nat.cast_min, min_div_div_right hp0.le]
  have eh : ((hgt b B : ℕ) : ℚ) / p = |βr - γr| := by
    rw [cast_hgt, div_eq_mul_inv, ← abs_of_pos (inv_pos.2 hp0), ← abs_mul]
    congr 1
    simp only [βr, γr]
    ring
  have eh2 : ((hgt (p - b) B : ℕ) : ℚ) / p = |1 - βr - γr| := by
    rw [cast_hgt, Nat.cast_sub hbp, div_eq_mul_inv, ← abs_of_pos (inv_pos.2 hp0), ← abs_mul]
    congr 1
    simp only [βr, γr]
    field_simp
  have eM : ((McG p B b B : ℕ) : ℚ) / p = min (max βr γr) (1 - γr) := by
    unfold McG
    rw [Nat.cast_min, ← min_div_div_right hp0.le, Nat.cast_sub (by omega), sub_div, div_self hp0.ne',
      eL]
  have eC0 : ((C0g p d b B (p - b) B : ℕ) : ℚ) / p
      = min (2 * δr) (1 - δr + 2 * max |βr - γr| |1 - βr - γr|) := by
    unfold C0g
    rw [Nat.cast_min, ← min_div_div_right hp0.le]
    congr 1
    · push_cast; simp only [δr]; ring
    · rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_max, add_div, sub_div,
        div_self hp0.ne', mul_div_assoc, ← max_div_div_right hp0.le, eh, eh2]
      push_cast
      simp only [δr]
  have eC1 : ((C1g p B d b B : ℕ) : ℚ) / p
      = min (2 * min (max βr γr) (1 - γr)) (1 - δr + 2 * |βr - γr|) := by
    unfold C1g
    rw [Nat.cast_min, ← min_div_div_right hp0.le]
    congr 1
    · rw [Nat.cast_mul, mul_div_assoc, eM]; push_cast; ring
    · rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_mul, add_div, sub_div,
        div_self hp0.ne', mul_div_assoc, eh]
      push_cast
      simp only [δr]
  -- the box bounds
  set Lh := max b2 g2 with hLh
  set Ll := max b1 g1 with hLl
  set ll := min b1 g1 with hll
  set hl := STC.absLo (b1 - g2) (b2 - g1) with hhl
  set hh := STC.absHi (b1 - g2) (b2 - g1) with hhh
  set Mh := min Lh (1 - g1) with hMh
  set Ml := min Ll (1 - g2) with hMl
  set Hh := max hh (STC.absHi (1 - b2 - g2) (1 - b1 - g1)) with hHh
  set C0h := min (2 * d2) (1 - d1 + 2 * Hh) with hC0h
  set C1h := min (2 * Mh) (1 - d1 + 2 * hh) with hC1h
  set kap := Ll + Ml - C0h with hkap
  set A := w - max 0 (1 / 2 - hl) - STC.eps / 2 with hA
  set Bp := w - max 0 (1 / 2 - Ll) - max 0 (1 / 2 - ll) - STC.eps with hBp
  set x0 := max 0 (min hl A) with hx0
  set y0 := max 0 (min ll (Bp / 2)) with hy0
  set xy := STC.fitXY x0 y0 kap with hxy
  have hj : STC.jup b1 b2 g1 g2 d1 d2 w = min (w * max C0h C1h)
      (w * (Lh + Mh) - max 0 (xy.1 - STC.eps) * (A - xy.1 / 2)
        - max 0 (xy.2 - STC.eps) * (Bp - xy.2)) := rfl
  have bLh : max βr γr ≤ Lh := max_le_max hb2 hg2
  have bLl : Ll ≤ max βr γr := max_le_max hb1 hg1
  have bll : ll ≤ min βr γr := min_le_min hb1 hg1
  have bh := abs_bounds (z := βr - γr) (lo := b1 - g2) (hi := b2 - g1) (by linarith) (by linarith)
  have bh2 := abs_bounds (z := 1 - βr - γr) (lo := 1 - b2 - g2) (hi := 1 - b1 - g1) (by linarith)
    (by linarith)
  have bMh : min (max βr γr) (1 - γr) ≤ Mh := min_le_min bLh (by linarith)
  have bMl : Ml ≤ min (max βr γr) (1 - γr) := min_le_min bLl (by linarith)
  have bHh : max |βr - γr| |1 - βr - γr| ≤ Hh := max_le_max bh.2 bh2.2
  have bC0 : min (2 * δr) (1 - δr + 2 * max |βr - γr| |1 - βr - γr|) ≤ C0h :=
    min_le_min (by linarith) (by linarith)
  have bC1 : min (2 * min (max βr γr) (1 - γr)) (1 - δr + 2 * |βr - γr|) ≤ C1h :=
    min_le_min (by linarith) (by linarith [bh.2])
  have hl0 : 0 ≤ hl := le_max_left _ _
  -- the lengths
  have hx00 : 0 ≤ x0 := le_max_left _ _
  have hy00 : 0 ≤ y0 := le_max_left _ _
  obtain ⟨fx0, fx1, fy0, fy1, fxy⟩ := fitXY_spec x0 y0 kap hx00 hy00
  rw [← hxy] at fx0 fx1 fy0 fy1 fxy
  have hx0hl : x0 ≤ hl := max_le hl0 (min_le_left _ _)
  have hll0 : 0 ≤ ll ∨ y0 = 0 := by
    rcases le_total 0 (min ll (Bp / 2)) with h | h
    · left; exact le_trans h (min_le_left _ _)
    · right; exact max_eq_left h
  have hy0ll : y0 ≤ max ll 0 := by
    apply max_le (le_max_right _ _)
    exact le_trans (min_le_left _ _) (le_max_left _ _)
  have hxa : xy.1 = 0 ∨ 0 ≤ A - xy.1 / 2 := by
    rcases le_total (min hl A) 0 with h | h
    · left; have : x0 = 0 := max_eq_left h
      linarith
    · right
      have : x0 = min hl A := max_eq_right h
      have : x0 ≤ A := by rw [this]; exact min_le_right _ _
      linarith
  have hyb : xy.2 = 0 ∨ 0 ≤ Bp - xy.2 := by
    rcases le_total (min ll (Bp / 2)) 0 with h | h
    · left; have : y0 = 0 := max_eq_left h
      linarith
    · right
      have e : y0 = min ll (Bp / 2) := max_eq_right h
      have : y0 ≤ Bp / 2 := by rw [e]; exact min_le_right _ _
      have : 0 ≤ Bp / 2 := le_trans h (min_le_right _ _)
      linarith
  set x := ⌊xy.1 * p⌋₊ with hxdef
  set y := ⌊xy.2 * p⌋₊ with hydef
  have hxp : (x : ℚ) ≤ xy.1 * p := Nat.floor_le (by positivity)
  have hyp : (y : ℚ) ≤ xy.2 * p := Nat.floor_le (by positivity)
  have hxp' : xy.1 * p < x + 1 := Nat.lt_floor_add_one _
  have hyp' : xy.2 * p < y + 1 := Nat.lt_floor_add_one _
  have hxh : x ≤ hgt b B := by
    have : (x : ℚ) ≤ hgt b B := by
      have h1 : xy.1 * p ≤ ((hgt b B : ℕ) : ℚ) / p * p :=
        mul_le_mul_of_nonneg_right (by rw [eh]; linarith [bh.1]) hp0.le
      rw [div_mul_cancel₀ _ hp0.ne'] at h1
      linarith
    exact_mod_cast this
  have hyl : y ≤ min b B := by
    have : (y : ℚ) ≤ min b B := by
      have h1 : xy.2 * p ≤ ((min b B : ℕ) : ℚ) / p * p := by
        apply mul_le_mul_of_nonneg_right _ hp0.le
        rw [el]
        rcases hll0 with h | h
        · have := le_trans fy1 (le_trans hy0ll (le_of_eq (max_eq_left h))); linarith
        · have : xy.2 = 0 := by linarith
          rw [this]; positivity
      rw [div_mul_cancel₀ _ hp0.ne'] at h1
      push_cast at h1 ⊢
      linarith
    exact_mod_cast this
  have hC0le := C0_le (b := b) hdB hB
  have hmx : ((max b B : ℕ) : ℚ) = max (b : ℚ) B := Nat.cast_max b B
  have hbud : x + y + C0g p d b B (p - b) B ≤ max b B + McG p B b B := by
    have hLMC : (0 : ℚ) ≤ ((max b B : ℕ) : ℚ) + (McG p B b B : ℕ) - (C0g p d b B (p - b) B : ℕ) := by
      have : ((C0g p d b B (p - b) B : ℕ) : ℚ) ≤ ((max b B + McG p B b B : ℕ) : ℚ) := by
        exact_mod_cast hC0le
      push_cast at this; linarith [hmx]
    have hk : kap * p ≤ ((max b B : ℕ) : ℚ) + (McG p B b B : ℕ) - (C0g p d b B (p - b) B : ℕ) := by
      have e : ((max b B : ℕ) : ℚ) + (McG p B b B : ℕ) - (C0g p d b B (p - b) B : ℕ)
          = (((max b B : ℕ) : ℚ) / p + (McG p B b B : ℕ) / p - (C0g p d b B (p - b) B : ℕ) / p) * p := by
        field_simp
      rw [e, eL, eM, eC0]
      exact mul_le_mul_of_nonneg_right (by linarith) hp0.le
    have hxy' : (x : ℚ) + y ≤ ((max b B : ℕ) : ℚ) + (McG p B b B : ℕ) - (C0g p d b B (p - b) B : ℕ) := by
      have h1 : (xy.1 + xy.2) * p ≤ max kap 0 * p := mul_le_mul_of_nonneg_right fxy hp0.le
      have h2 : max kap 0 * p ≤ ((max b B : ℕ) : ℚ) + (McG p B b B : ℕ) - (C0g p d b B (p - b) B : ℕ) := by
        rcases le_total kap 0 with h | h
        · rw [max_eq_right h, zero_mul]; exact hLMC
        · rw [max_eq_left h]; exact hk
      linarith
    have : ((x + y + C0g p d b B (p - b) B : ℕ) : ℚ) ≤ ((max b B + McG p B b B : ℕ) : ℚ) := by
      push_cast; linarith [hmx]
    exact_mod_cast this
  have hok := runSel_ok hxh hyl hbud
  refine ⟨runSel b B x y, hok, ?_⟩
  obtain ⟨J1, J2⟩ := Jcol_le_rat (q := q) (W := W) hok
  rw [hj, mul_min_of_nonneg _ _ (by positivity)]
  apply le_min
  · -- the first bound
    refine le_trans J1 ?_
    have hm : max ((C0g p d b B (p - b) B : ℕ) : ℚ) (C1g p B d b B : ℕ) ≤ p * max C0h C1h := by
      have e1 : ((C0g p d b B (p - b) B : ℕ) : ℚ) = p * (((C0g p d b B (p - b) B : ℕ) : ℚ) / p) := by
        field_simp
      have e2 : ((C1g p B d b B : ℕ) : ℚ) = p * (((C1g p B d b B : ℕ) : ℚ) / p) := by field_simp
      rw [e1, e2, eC0, eC1, ← mul_max_of_nonneg _ _ hp0.le]
      exact mul_le_mul_of_nonneg_left (max_le_max bC0 bC1) hp0.le
    push_cast
    calc (W : ℚ) * max ((C0g p d b B (p - b) B : ℕ) : ℚ) (C1g p B d b B : ℕ)
        ≤ (q * w) * (p * max C0h C1h) :=
          mul_le_mul hw hm (by positivity) (by positivity)
      _ = p * q * (w * max C0h C1h) := by ring
  · -- the second bound
    refine le_trans J2 ?_
    rw [runSel_sum p q b B x y W hxh hyl]
    have R1 := run1_le hp (by omega) hq hxh (q := q)
    have R2 := run2_le hp (by omega) hq hyl (q := q)
    have hLMxy : (0 : ℚ) ≤ ((max b B : ℕ) : ℚ) + (McG p B b B : ℕ) - x - y := by
      have : ((x + y + C0g p d b B (p - b) B : ℕ) : ℚ) ≤ ((max b B + McG p B b B : ℕ) : ℚ) := by
        exact_mod_cast hbud
      push_cast at this
      have : (0 : ℚ) ≤ (C0g p d b B (p - b) B : ℕ) := by positivity
      linarith [hmx]
    have hW2 : (W : ℚ) * (((max b B : ℕ) : ℚ) + (McG p B b B : ℕ) - x - y)
        ≤ q * w * (((max b B : ℕ) : ℚ) + (McG p B b B : ℕ) - x - y) :=
      mul_le_mul_of_nonneg_right hw hLMxy
    -- normalized quantities
    set X : ℚ := x / p
    set Y : ℚ := y / p
    set pinv : ℚ := 1 / p
    have hX0 : 0 ≤ X := by positivity
    have hY0 : 0 ≤ Y := by positivity
    have hXg : X ≤ xy.1 := by rw [div_le_iff₀ hp0]; exact hxp
    have hYg : Y ≤ xy.2 := by rw [div_le_iff₀ hp0]; exact hyp
    have hXl : xy.1 - pinv ≤ X := by
      simp only [X, pinv]; rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hp0]; linarith
    have hYl : xy.2 - pinv ≤ Y := by
      simp only [Y, pinv]; rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hp0]; linarith
    have φh : max 0 (1 / 2 - ((hgt b B : ℕ) : ℚ) / p) ≤ max 0 (1 / 2 - hl) :=
      max_le_max le_rfl (by rw [eh]; linarith [bh.1])
    have φL : max 0 (1 / 2 - ((max b B : ℕ) : ℚ) / p) ≤ max 0 (1 / 2 - Ll) :=
      max_le_max le_rfl (by rw [eL]; linarith)
    have φl : max 0 (1 / 2 - ((min b B : ℕ) : ℚ) / p) ≤ max 0 (1 / 2 - ll) :=
      max_le_max le_rfl (by rw [el]; linarith)
    have key := loss_alg (w := w) (X := X) (Y := Y) (Lr := ((max b B : ℕ) : ℚ) / p)
      (Mr := ((McG p B b B : ℕ) : ℚ) / p) (Lh := Lh) (Mh := Mh) (e := STC.eps) (pinv := pinv)
      hw0 hX0 hY0 (by rw [eL]; exact bLh) (by rw [eM]; exact bMh) φh φL φl hpinv hpinv0 hXg hYg
      hXl hYl hA hBp hxa hyb
    have e : (W : ℚ) * (((max b B : ℕ) : ℚ) + (McG p B b B : ℕ))
        - ((x + y) * W - (∑ j ∈ range x, (Acnt p q (hgt b B - 1 - j) : ℚ)
          + ∑ j ∈ range y, ((Acnt p q (max b B - 1 - j) : ℚ) + Acnt p q (min b B - 1 - j))))
        = W * (((max b B : ℕ) : ℚ) + (McG p B b B : ℕ) - x - y)
          + (∑ j ∈ range x, (Acnt p q (hgt b B - 1 - j) : ℚ)
          + ∑ j ∈ range y, ((Acnt p q (max b B - 1 - j) : ℚ) + Acnt p q (min b B - 1 - j))) := by
      ring
    rw [e]
    have e2 : q * w * (((max b B : ℕ) : ℚ) + (McG p B b B : ℕ) - x - y)
        + q * (x * max 0 (1 / 2 - ((hgt b B : ℕ) : ℚ) / p) + x * (x + 1) / (2 * p))
        + q * (y * (max 0 (1 / 2 - ((max b B : ℕ) : ℚ) / p) + max 0 (1 / 2 - ((min b B : ℕ) : ℚ) / p))
          + y * (y + 1) / p)
        = p * q * (w * (((max b B : ℕ) : ℚ) / p + ((McG p B b B : ℕ) : ℚ) / p - X - Y)
          + X * max 0 (1 / 2 - ((hgt b B : ℕ) : ℚ) / p) + X * (X + pinv) / 2
          + Y * (max 0 (1 / 2 - ((max b B : ℕ) : ℚ) / p) + max 0 (1 / 2 - ((min b B : ℕ) : ℚ) / p))
          + Y * (Y + pinv)) := by
      simp only [X, Y, pinv]
      field_simp
      ring
    have hpq : (0 : ℚ) ≤ p * q := by positivity
    calc _ ≤ q * w * (((max b B : ℕ) : ℚ) + (McG p B b B : ℕ) - x - y)
          + q * (x * max 0 (1 / 2 - ((hgt b B : ℕ) : ℚ) / p) + x * (x + 1) / (2 * p))
          + q * (y * (max 0 (1 / 2 - ((max b B : ℕ) : ℚ) / p)
            + max 0 (1 / 2 - ((min b B : ℕ) : ℚ) / p)) + y * (y + 1) / p) := by
          linarith
      _ = _ := e2
      _ ≤ _ := mul_le_mul_of_nonneg_left key hpq

/-! ## Boxes -/

/-- The bound for one column with the best selection. -/
lemma term_bound {p q B d c W : ℕ} (hp : p % 2 = 1) (hp101 : 101 ≤ p) (hq : p < q)
    (hdB : d ≤ B) (hB : 2 * B ≤ p) (hcp : c ≤ p)
    {c1 c2 g1 g2 d1 d2 w : ℚ} (hc1 : c1 ≤ c / p) (hc2 : (c : ℚ) / p ≤ c2) (hg1 : g1 ≤ B / p)
    (hg2 : (B : ℚ) / p ≤ g2) (hd1 : d1 ≤ d / p) (hd2 : (d : ℚ) / p ≤ d2) (hw0 : 0 ≤ w)
    (hw : (W : ℚ) ≤ q * w) :
    (Jcol p q B d c W (bestSel p q B d c W) : ℚ) ≤ p * q * STC.jup c1 c2 g1 g2 d1 d2 w := by
  obtain ⟨S, hS, hJ⟩ := Jcol_le_jup hp hp101 hq hdB hB hcp hc1 hc2 hg1 hg2 hd1 hd2 hw0 hw
  exact le_trans (by exact_mod_cast Jcol_bestSel (q := q) (W := W) hdB hB hS) hJ

/-- Combining the two columns with their weights u/p and (p − u)/p. -/
lemma weights_comb {p q u J1 J2 : ℕ} (hp : 0 < p) (hq : 0 < q) (hu : u ≤ p)
    {t1 t2 k1 k2 : ℚ} (h1 : (J1 : ℚ) ≤ p * q * t1) (h2 : (J2 : ℚ) ≤ p * q * t2)
    (hk1 : (u : ℚ) / p ≤ k1) (hk2 : ((p - u : ℕ) : ℚ) / p ≤ k2) (hsum : k1 * t1 + k2 * t2 ≤ 7 / 15) :
    15 * (u * J1 + (p - u) * J2) ≤ 7 * p ^ 2 * q := by
  have hp0 : (0 : ℚ) < p := by exact_mod_cast hp
  have hq0 : (0 : ℚ) < q := by exact_mod_cast hq
  have hpq : (0 : ℚ) < p * q := by positivity
  set j1 : ℚ := J1 / (p * q)
  set j2 : ℚ := J2 / (p * q)
  have hj1 : j1 ≤ t1 := by rw [div_le_iff₀ hpq]; linarith
  have hj2 : j2 ≤ t2 := by rw [div_le_iff₀ hpq]; linarith
  have hj10 : 0 ≤ j1 := by positivity
  have hj20 : 0 ≤ j2 := by positivity
  set c1 : ℚ := u / p
  set c2 : ℚ := ((p - u : ℕ) : ℚ) / p
  have hc1 : 0 ≤ c1 := by positivity
  have hc2 : 0 ≤ c2 := by positivity
  have a1 : c1 * j1 ≤ k1 * t1 := by
    calc c1 * j1 ≤ c1 * t1 := mul_le_mul_of_nonneg_left hj1 hc1
      _ ≤ k1 * t1 := mul_le_mul_of_nonneg_right hk1 (le_trans hj10 hj1)
  have a2 : c2 * j2 ≤ k2 * t2 := by
    calc c2 * j2 ≤ c2 * t2 := mul_le_mul_of_nonneg_left hj2 hc2
      _ ≤ k2 * t2 := mul_le_mul_of_nonneg_right hk2 (le_trans hj20 hj2)
  have e : ((15 * (u * J1 + (p - u) * J2) : ℕ) : ℚ) = 15 * (p ^ 2 * q) * (c1 * j1 + c2 * j2) := by
    simp only [c1, c2, j1, j2]
    push_cast [Nat.cast_sub hu]
    field_simp
  have : ((15 * (u * J1 + (p - u) * J2) : ℕ) : ℚ) ≤ ((7 * p ^ 2 * q : ℕ) : ℚ) := by
    rw [e]
    push_cast
    have : 0 ≤ (p : ℚ) ^ 2 * q := by positivity
    nlinarith
  exact_mod_cast this

/-- **One box.** If a box passes `STC.boxOK` and contains (min(u, p − u)/p, B/p, d/p), the finite
inequality holds for p ≥ 101 and both orientations b. -/
theorem box_sound {p q u B d : ℕ} (hp : p % 2 = 1) (hp101 : 101 ≤ p) (hq : p < q) (hu : u ≤ p)
    (hB : 2 * B ≤ p) (hdB : d ≤ B) {a a' b : ℕ} (haa : a + a' = q)
    (hab : a * p + u * q = p * q + 1) (hb : b = u ∨ b = p - u)
    {n1 n2 g1 g2 d1 d2 : ℚ} (hbox : STC.boxOK n1 n2 g1 g2 d1 d2 = true)
    (hn1 : n1 ≤ (min u (p - u) : ℕ) / p) (hn2 : ((min u (p - u) : ℕ) : ℚ) / p ≤ n2)
    (hg1 : g1 ≤ B / p) (hg2 : (B : ℚ) / p ≤ g2) (hd1 : d1 ≤ d / p) (hd2 : (d : ℚ) / p ≤ d2) :
    15 * (u * Jcol p q B d b a (bestSel p q B d b a)
      + (p - u) * Jcol p q B d (p - b) a' (bestSel p q B d (p - b) a')) ≤ 7 * p ^ 2 * q := by
  have hp0 : (0 : ℚ) < p := by exact_mod_cast (show 0 < p by omega)
  have hq0 : (0 : ℚ) < q := by exact_mod_cast (show 0 < q by omega)
  have hdBq : (d : ℚ) / p ≤ B / p := div_le_div_of_nonneg_right (by exact_mod_cast hdB) hp0.le
  unfold STC.boxOK at hbox
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hbox
  rcases hbox with hbox | ⟨e0, e1⟩
  · linarith
  -- the widths
  have hpad : 1 / (p : ℚ) ≤ q * STC.pad := by
    show 1 / (p : ℚ) ≤ q * (1 / 10201)
    rw [div_le_iff₀ hp0]
    have h1 : (101 : ℚ) ≤ p := by exact_mod_cast hp101
    have h2 : (102 : ℚ) ≤ q := by exact_mod_cast (show 102 ≤ q by omega)
    nlinarith
  have hpu : ((p - u : ℕ) : ℚ) = p - u := Nat.cast_sub hu
  have haq : (a : ℚ) = q * (((p - u : ℕ) : ℚ) / p) + 1 / p := by
    have : (a : ℚ) * p + u * q = p * q + 1 := by exact_mod_cast hab
    rw [hpu]; field_simp; linarith
  have ha'q : (a' : ℚ) = q * ((u : ℚ) / p) - 1 / p := by
    have : (a : ℚ) + a' = q := by exact_mod_cast haa
    have e : (q : ℚ) * (((p - u : ℕ) : ℚ) / p) + q * ((u : ℚ) / p) = q := by
      rw [hpu]; field_simp; ring
    linarith
  have hpinv0 : 0 ≤ 1 / (p : ℚ) := by positivity
  have hwa : ∀ w : ℚ, ((p - u : ℕ) : ℚ) / p ≤ w → (a : ℚ) ≤ q * (w + STC.pad) := by
    intro w hw; rw [haq]; nlinarith
  have hwa' : ∀ w : ℚ, (u : ℚ) / p ≤ w → (a' : ℚ) ≤ q * w := by
    intro w hw; rw [ha'q]; nlinarith
  have hwa'' : ∀ w : ℚ, (u : ℚ) / p ≤ w → (a' : ℚ) ≤ q * (w + STC.pad) := by
    intro w hw
    have : (0 : ℚ) ≤ q * STC.pad := by unfold STC.pad; positivity
    have := hwa' w hw; nlinarith
  have hsplit : ((u : ℚ) / p) + ((p - u : ℕ) : ℚ) / p = 1 := by rw [hpu]; field_simp; ring
  have hpad0 : (0 : ℚ) ≤ STC.pad := by unfold STC.pad; norm_num
  have hum : ((min u (p - u) : ℕ) : ℚ) / p ≤ 1 / 2 := by
    rw [div_le_iff₀ hp0]
    have : 2 * min u (p - u) ≤ p := by omega
    have : (2 : ℚ) * ((min u (p - u) : ℕ) : ℚ) ≤ p := by exact_mod_cast this
    linarith
  have hm0 : (0 : ℚ) ≤ ((min u (p - u) : ℕ) : ℚ) / p := by positivity
  have hup : u ≤ p := hu
  have hpup : p - u ≤ p := Nat.sub_le _ _
  have T := fun {c W : ℕ} (hcp : c ≤ p) {c1 c2 w : ℚ} (hc1 : c1 ≤ c / p) (hc2 : (c : ℚ) / p ≤ c2)
      (hw0 : 0 ≤ w) (hw : (W : ℚ) ≤ q * w) =>
    term_bound (W := W) hp hp101 hq hdB hB hcp hc1 hc2 hg1 hg2 hd1 hd2 hw0 hw
  rcases le_total u (p - u) with hm | hm
  · -- m = u
    have em : ((min u (p - u) : ℕ) : ℚ) = u := by rw [min_eq_left hm]
    rw [em] at hn1 hn2 hum hm0
    have ho1 : 1 - n2 ≤ ((p - u : ℕ) : ℚ) / p := by linarith
    have ho2 : ((p - u : ℕ) : ℚ) / p ≤ 1 - n1 := by linarith
    have w1 : 0 ≤ 1 - n1 + STC.pad := by linarith
    have w2 : 0 ≤ n2 + STC.pad := by linarith
    rcases hb with hb | hb <;> rw [hb]
    · have J1 := T hu hn1 hn2 w1 (hwa (1 - n1) ho2)
      have J2 := T hpup ho1 ho2 w2 (hwa'' n2 hn2)
      exact weights_comb (by omega) (by omega) hu J1 J2 hn2 ho2 e0
    · rw [show p - (p - u) = u by omega]
      have J1 := T hpup ho1 ho2 w1 (hwa (1 - n1) ho2)
      have J2 := T hu hn1 hn2 w2 (hwa'' n2 hn2)
      exact weights_comb (by omega) (by omega) hu J1 J2 hn2 ho2 e1
  · -- m = p − u
    have em : ((min u (p - u) : ℕ) : ℚ) = ((p - u : ℕ) : ℚ) := by rw [min_eq_right hm]
    rw [em] at hn1 hn2 hum hm0
    have ho1 : 1 - n2 ≤ (u : ℚ) / p := by linarith
    have ho2 : (u : ℚ) / p ≤ 1 - n1 := by linarith
    have w1 : 0 ≤ 1 - n1 + STC.pad := by linarith
    have w2 : 0 ≤ n2 + STC.pad := by linarith
    rcases hb with hb | hb <;> rw [hb]
    · have J1 := T hu ho1 ho2 w2 (hwa n2 hn2)
      have J2 := T hpup hn1 hn2 w1 (hwa'' (1 - n1) ho2)
      exact weights_comb (by omega) (by omega) hu J1 J2 ho2 hn2 (by linarith)
    · rw [show p - (p - u) = u by omega]
      have J1 := T hpup hn1 hn2 w2 (hwa n2 hn2)
      have J2 := T hu ho1 ho2 w1 (hwa'' (1 - n1) ho2)
      exact weights_comb (by omega) (by omega) hu J1 J2 ho2 hn2 (by linarith)

/-- Soundness of the bisection. -/
theorem tree_sound {ν γ δ : ℚ} {F : Prop}
    (H : ∀ n1 n2 g1 g2 d1 d2, STC.boxOK n1 n2 g1 g2 d1 d2 = true → n1 ≤ ν → ν ≤ n2 →
      g1 ≤ γ → γ ≤ g2 → d1 ≤ δ → δ ≤ d2 → F) :
    ∀ fuel n1 n2 g1 g2 d1 d2, STC.tree fuel n1 n2 g1 g2 d1 d2 = true → n1 ≤ ν → ν ≤ n2 →
      g1 ≤ γ → γ ≤ g2 → d1 ≤ δ → δ ≤ d2 → F := by
  intro fuel
  induction fuel with
  | zero => intro n1 n2 g1 g2 d1 d2 h; exact H _ _ _ _ _ _ h
  | succ k ih =>
    intro n1 n2 g1 g2 d1 d2 h h1 h2 h3 h4 h5 h6
    unfold STC.tree at h
    rw [Bool.or_eq_true] at h
    rcases h with h | h
    · exact H _ _ _ _ _ _ h h1 h2 h3 h4 h5 h6
    · split_ifs at h <;> rw [Bool.and_eq_true] at h
      · rcases le_total ν ((n1 + n2) / 2) with m | m
        · exact ih _ _ _ _ _ _ h.1 h1 m h3 h4 h5 h6
        · exact ih _ _ _ _ _ _ h.2 m h2 h3 h4 h5 h6
      · rcases le_total γ ((g1 + g2) / 2) with m | m
        · exact ih _ _ _ _ _ _ h.1 h1 h2 h3 m h5 h6
        · exact ih _ _ _ _ _ _ h.2 h1 h2 m h4 h5 h6
      · rcases le_total δ ((d1 + d2) / 2) with m | m
        · exact ih _ _ _ _ _ _ h.1 h1 h2 h3 h4 h5 m
        · exact ih _ _ _ _ _ _ h.2 h1 h2 h3 h4 m h6

/-- **The finite inequality for p ≥ 101**, from the box certificate. -/
theorem large_good (hboxes : STC.boxes = true) {p q u B d : ℕ} (hp : p % 2 = 1)
    (hp101 : 101 ≤ p) (hq : p < q) (hu : u ≤ p) (hB : 2 * B ≤ p) (hdB : d ≤ B) (a a' b : ℕ)
    (haa : a + a' = q) (hab : a * p + u * q = p * q + 1) (hb : b = u ∨ b = p - u) :
    15 * (u * Jcol p q B d b a (bestSel p q B d b a)
      + (p - u) * Jcol p q B d (p - b) a' (bestSel p q B d (p - b) a')) ≤ 7 * p ^ 2 * q := by
  have hp0 : (0 : ℚ) < p := by exact_mod_cast (show 0 < p by omega)
  have half : ∀ n : ℕ, 2 * n ≤ p → (n : ℚ) / p ≤ 1 / 2 := by
    intro n hn
    rw [div_le_iff₀ hp0]
    have : ((2 * n : ℕ) : ℚ) ≤ p := by exact_mod_cast hn
    push_cast at this; linarith
  exact tree_sound (ν := ((min u (p - u) : ℕ) : ℚ) / p) (γ := (B : ℚ) / p) (δ := (d : ℚ) / p)
    (fun n1 n2 g1 g2 d1 d2 hbox h1 h2 h3 h4 h5 h6 =>
      box_sound hp hp101 hq hu hB hdB haa hab hb hbox h1 h2 h3 h4 h5 h6)
    40 0 (1 / 2) 0 (1 / 2) 0 (1 / 2) hboxes (by positivity) (half _ (by omega)) (by positivity)
    (half _ hB) (by positivity) (half _ (by omega))

end QuaternaryBound
