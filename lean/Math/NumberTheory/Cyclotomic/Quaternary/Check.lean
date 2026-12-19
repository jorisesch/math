/-
Soundness of the finite check in `QuatChecker`: what `zOK`, `pointOK` and `checkR` accepting
means for the gated sums of the coefficient formula.
-/
import QuatChecker
import Math.NumberTheory.Cyclotomic.Quaternary.Term

open Finset

namespace Quaternary

open QuatC

lemma allB_iff (n : ℕ) (f : ℕ → Bool) : allB n f = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [allB]
  | succ n ih =>
    simp only [allB, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
      · exact h1 i h
      · exact h ▸ h2
    · intro h; exact ⟨fun i hi => h i (by omega), h n (by omega)⟩

lemma sumB_eq (n : ℕ) (f : ℕ → ℤ) : sumB n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [sumB]
  | succ n ih => rw [sumB, ih, sum_range_succ]

lemma mkArr_getD (n : ℕ) (f : ℕ → ℤ) (i : ℕ) (hi : i < n) : (mkArr n f).getD i 0 = f i := by
  unfold mkArr
  simp [Array.getD, hi]

lemma tv_eq_Tv (p q : ℕ) (fl : Array ℤ) (rr ss am bm : ℤ) (Y : ℕ) :
    tv p q fl rr ss am bm Y = Tv p q (fun t => fl.getD t 0) rr ss am bm Y := by
  unfold tv Tv
  rw [sumB_eq]
  apply sum_congr rfl; intro j _
  rw [sumB_eq]
  rfl

lemma table_getD (p q D : ℕ) (hP : 0 < p * q) (fl : Array ℤ) (rr ss : ℤ) (A B Y : ℕ)
    (hA : A < p * q) (hB : B < p * q) (hY : Y < D + 1) :
    (table p q D fl rr ss).getD ((A * (p * q) + B) * (D + 1) + Y) 0 =
      Tv p q (fun t => fl.getD t 0) rr ss A B Y := by
  unfold table
  have hidx : (A * (p * q) + B) * (D + 1) + Y < p * q * (p * q) * (D + 1) := by
    have h1 : A * (p * q) + B < p * q * (p * q) := by nlinarith
    nlinarith
  rw [mkArr_getD _ _ _ hidx, tv_eq_Tv]
  have e1 : ((A * (p * q) + B) * (D + 1) + Y) / (D + 1) = A * (p * q) + B := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hY, zero_add]
  have e2 : ((A * (p * q) + B) * (D + 1) + Y) % (D + 1) = Y := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hY]
  have e3 : (A * (p * q) + B) / (p * q) = A := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt hB, zero_add]
  have e4 : (A * (p * q) + B) % (p * q) = B := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hB]
  rw [e1, e2, e3, e4]

/-- running sums: if `runOK` accepts and the start is in range, every prefix sum is. -/
lemma runOK_prefix (B : ℤ) (dl : ℕ → ℤ) :
    ∀ (L : List (ℤ × ℕ)) (s : ℤ), runOK B dl s L = true → -B ≤ s → s ≤ B →
      ∀ n, -B ≤ s + ((L.take n).map fun x => dl x.2).sum ∧
        s + ((L.take n).map fun x => dl x.2).sum ≤ B
  | [], s, _, h1, h2, n => by simp [h1, h2]
  | e :: L, s, hok, h1, h2, n => by
    simp only [runOK, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨hl, hu⟩, hrest⟩ := hok
    cases n with
    | zero => simp [h1, h2]
    | succ n =>
      have := runOK_prefix B dl L _ hrest hl hu n
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
      constructor <;> linarith [this.1, this.2]

/-- the gated sum over a list. -/
def gs (dl : ℕ → ℤ) (G : ℤ) (L : List (ℤ × ℕ)) : ℤ :=
  (L.map fun x => if x.1 ≤ G then dl x.2 else 0).sum

lemma gs_sorted (dl : ℕ → ℤ) (G : ℤ) :
    ∀ L : List (ℤ × ℕ), L.Pairwise (fun x y => decide (x.1 ≤ y.1) = true) →
      ∃ n, gs dl G L = ((L.take n).map fun x => dl x.2).sum
  | [], _ => ⟨0, by simp [gs]⟩
  | e :: L, hs => by
    rw [List.pairwise_cons] at hs
    by_cases he : e.1 ≤ G
    · obtain ⟨n, hn⟩ := gs_sorted dl G L hs.2
      refine ⟨n + 1, ?_⟩
      simp only [gs, List.map_cons, List.sum_cons, if_pos he, List.take_succ_cons] at hn ⊢
      rw [← hn]
    · refine ⟨0, ?_⟩
      simp only [gs, List.map_cons, List.sum_cons, if_neg he, List.take_zero, List.map_nil,
        List.sum_nil, zero_add]
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      have hle : e.1 ≤ y.1 := by simpa using hs.1 y hy
      rw [if_neg (by omega)]

lemma list_sum_map_range' {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

/-- **One Z-step of the check.** If `zOK` accepts with the sorted key list of `k`, then every
gated sum Σ_e (if k e ≤ G then t1 else t0) is in [-B, B]. -/
theorem zOK_sound (D : ℕ) (B : ℤ) (fl tab : Array ℤ) (I : Array ℕ) (Z : ℕ) (k : ℕ → ℤ)
    (hz : zOK D B fl tab (sortK (keysF D k)) I Z = true) (G : ℤ) :
    |∑ e ∈ range (D + 1), (if k e ≤ G then t1 fl tab I Z e else t0 fl tab I Z e)| ≤ B := by
  unfold zOK at hz
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hz
  obtain ⟨⟨hb1, hb2⟩, hrun⟩ := hz
  set dl := fun e => t1 fl tab I Z e - t0 fl tab I Z e with hdl
  have hsplit : ∑ e ∈ range (D + 1), (if k e ≤ G then t1 fl tab I Z e else t0 fl tab I Z e) =
      sumB (D + 1) (fun e => t0 fl tab I Z e) + gs dl G (keysF D k) := by
    rw [sumB_eq, gs, keysF, List.map_map, list_sum_map_range', ← sum_add_distrib]
    apply sum_congr rfl; intro e _
    simp only [Function.comp, hdl]
    split_ifs <;> ring
  have hperm := List.mergeSort_perm (keysF D k) (fun x y : ℤ × ℕ => decide (x.1 ≤ y.1))
  have hgs : gs dl G (keysF D k) = gs dl G (sortK (keysF D k)) := by
    unfold gs sortK; exact (hperm.map _).sum_eq.symm
  have hsorted := List.pairwise_mergeSort (le := fun x y : ℤ × ℕ => decide (x.1 ≤ y.1))
    (by intro x y z h1 h2; simp only [decide_eq_true_eq] at *; omega)
    (by intro x y; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
    (keysF D k)
  obtain ⟨n, hn⟩ := gs_sorted dl G _ hsorted
  rw [hsplit, hgs]
  unfold sortK at hrun
  rw [show gs dl G (sortK (keysF D k)) = gs dl G ((keysF D k).mergeSort
    (fun x y : ℤ × ℕ => decide (x.1 ≤ y.1))) from rfl, hn]
  have := runOK_prefix B dl _ _ hrun hb1 hb2 n
  rw [abs_le]
  exact this

lemma ivec_getD (p q D : ℕ) (Be : Array ℤ) (ri ss : ℤ) (c e : ℕ) (he : e < D + 1) :
    (ivec p q D Be ri ss c).getD e 0 =
      ((((c : ℤ) - ri * ((e : ℕ) + ss * Be.getD e 0)) % ((p * q : ℕ) : ℤ)).toNat * (p * q) +
        (Be.getD e 0).toNat) * (D + 1) := by
  unfold ivec
  simp [Array.getD, he]

lemma bvec_getD (p q D : ℕ) (XN YN W rr : ℤ) (sb b0 e : ℕ) (he : e < D + 1) :
    (bvec p q D XN YN W rr sb b0).getD e 0 =
      ((b0 : ℤ) - e * sb + rr * wv XN YN W e) % ((p * q : ℕ) : ℤ) := by
  unfold bvec; rw [mkArr_getD _ _ _ he]

/-- **Soundness of one sample point.** -/
theorem pointOK_sound (p q D : ℕ) (B : ℤ) (fl tab : Array ℤ) (rr ri ss XN YN W : ℤ)
    (h : pointOK p q D B fl tab rr ri ss XN YN W = true) (sb b0 c Z : ℕ)
    (hsb : sb < p * q) (hb0 : b0 < p * q) (hc : c < p * q) (hZ : Z < D) (G : ℤ) :
    |∑ e ∈ range (D + 1),
      (if -((XN - (e : ℤ) * YN) % W) ≤ G then
        t1 fl tab (ivec p q D (bvec p q D XN YN W rr sb b0) ri ss c) Z e
      else t0 fl tab (ivec p q D (bvec p q D XN YN W rr sb b0) ri ss c) Z e)| ≤ B := by
  unfold pointOK at h
  simp only [allB_iff] at h
  exact zOK_sound D B fl tab _ Z (fun e => -((XN - (e : ℤ) * YN) % W))
    (h sb hsb b0 hb0 c hc Z hZ) G

/-- **Soundness of the check for one class of r.** -/
theorem checkR_sound (p q : ℕ) (B : ℤ) (fl : Array ℤ) (rr : ℕ)
    (h : checkR p q B fl rr = true) (ss : ℕ) (hss : ss ∈ units (p * q))
    (S : ℤ × ℤ × ℤ) (hS : S ∈ samples ((p - 1) * (q - 1) + 1)) :
    pointOK p q ((p - 1) * (q - 1)) B fl (table p q ((p - 1) * (q - 1)) fl rr ss) rr
      (rinv (p * q) rr) ss S.1 S.2.1 S.2.2 = true := by
  unfold checkR at h
  simp only [List.all_eq_true] at h
  exact h ss hss S hS

/-- **Soundness of the small-r check.** -/
theorem checkSmall_sound (p q : ℕ) (B : ℤ) (fl : Array ℤ) (r : ℕ)
    (h : checkSmall p q B fl r = true) (ss : ℕ) (hss : ss ∈ units (p * q))
    (B0 sb c Z : ℕ) (hB0 : B0 < r) (hsb0 : 0 < sb) (hsb : sb < r) (hc : c < p * q)
    (hZ : Z < (p - 1) * (q - 1)) (G : ℤ) :
    |∑ e ∈ range ((p - 1) * (q - 1) + 1),
      (if -(bt r B0 sb e * ((((p - 1) * (q - 1) : ℕ) : ℤ) + 1) + e) ≤ G then
        t1 fl (table p q ((p - 1) * (q - 1)) fl ((r % (p * q) : ℕ) : ℤ) ss)
          (ivec p q ((p - 1) * (q - 1)) (bsmall p q ((p - 1) * (q - 1)) r B0 sb)
            (rinv (p * q) (r % (p * q))) ss c) Z e
      else t0 fl (table p q ((p - 1) * (q - 1)) fl ((r % (p * q) : ℕ) : ℤ) ss)
          (ivec p q ((p - 1) * (q - 1)) (bsmall p q ((p - 1) * (q - 1)) r B0 sb)
            (rinv (p * q) (r % (p * q))) ss c) Z e)| ≤ B := by
  unfold checkSmall at h
  simp only [List.all_eq_true, allB_iff] at h
  have h1 := h ss hss B0 hB0 sb hsb
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
  rcases h1 with h1 | h1
  · omega
  · simp only [allB_iff] at h1
    exact zOK_sound _ B fl _ _ Z _ (h1 c hc Z hZ) G

lemma rinv_spec (P u : ℕ) (hP : 1 < P) (hu : Nat.gcd u P = 1) :
    0 ≤ rinv P u ∧ (u * (rinv P u).toNat) % P = 1 := by
  have hex : ∃ x ∈ List.range P, (u * x) % P = 1 := by
    haveI : Fact (1 < P) := ⟨hP⟩
    refine ⟨((u : ZMod P)⁻¹).val, List.mem_range.2 (ZMod.val_lt _), ?_⟩
    have h1 := ZMod.coe_mul_inv_eq_one u hu
    have : ((u * ((u : ZMod P)⁻¹).val : ℕ) : ZMod P) = 1 := by
      push_cast; rw [ZMod.natCast_val, ZMod.cast_id]; exact h1
    rw [← ZMod.val_natCast, this, ZMod.val_one]
  unfold rinv
  cases hf : List.find? (fun x => (u * x) % P = 1) (List.range P) with
  | none =>
    exfalso
    rw [List.find?_eq_none] at hf
    obtain ⟨x, hx, hx1⟩ := hex
    exact hf x hx (by simpa using hx1)
  | some y =>
    have := List.find?_some hf
    simp only [Option.getD_some, Int.toNat_natCast]
    exact ⟨by positivity, by simpa using this⟩

lemma mem_units (P u : ℕ) (hu : u < P) (hg : Nat.gcd u P = 1) : u ∈ units P := by
  unfold units; simp [List.mem_filter, hu, hg]

end Quaternary
