import Walk
/-!
# Splitting the walk at a depth: stored states and tasks
-/
open Finset MolRed MolCert MolDfs

namespace MolProof

/-- the task below a path -/
def taskOf (c : Ctx) (z : Bool) (lvs : List Level) (s : St) (path : List Bool) : Res :=
  match descend c z path lvs s with
  | some (rest, s') => visit c z rest s'
  | none => ⟨0, 0, true⟩

/-- the first `d` levels branch -/
def AllBranch : ℕ → List Level → Prop
  | 0, _ => True
  | _ + 1, [] => False
  | d + 1, lv :: rest => lv.branch ≠ none ∧ AllBranch d rest

theorem bitsOf_succ (d i : ℕ) : bitsOf (d + 1) i = Nat.beq (i % 2) 1 :: bitsOf d (i / 2) := by
  unfold bitsOf
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  refine congrArg₂ List.cons ?_ (List.map_congr_left fun j _ => ?_)
  · simp; rfl
  · show Nat.beq ((i >>> (j + 1)) % 2) 1 = Nat.beq (((i / 2) >>> j) % 2) 1
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, pow_succ, mul_comm]

theorem sum_range_two_mul {M : Type*} [AddCommMonoid M] (n : ℕ) (g : ℕ → M) :
    ∑ i ∈ range (2 * n), g i = ∑ j ∈ range n, (g (2 * j) + g (2 * j + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih, sum_range_succ,
      add_assoc]

theorem sum_bits {M : Type*} [AddCommMonoid M] (d : ℕ) (f : List Bool → M) :
    ∑ i ∈ range (2 ^ (d + 1)), f (bitsOf (d + 1) i) =
      ∑ j ∈ range (2 ^ d), (f (false :: bitsOf d j) + f (true :: bitsOf d j)) := by
  rw [pow_succ, mul_comm, sum_range_two_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [bitsOf_succ, bitsOf_succ]
  have e1 : (2 * j) % 2 = 0 := by omega
  have e2 : (2 * j + 1) % 2 = 1 := by omega
  have e3 : (2 * j) / 2 = j := by omega
  have e4 : (2 * j + 1) / 2 = j := by omega
  rw [e1, e2, e3, e4]; rfl

theorem all_bits (d : ℕ) (f : List Bool → Prop) :
    (∀ i < 2 ^ (d + 1), f (bitsOf (d + 1) i)) ↔
      ∀ j < 2 ^ d, f (false :: bitsOf d j) ∧ f (true :: bitsOf d j) := by
  constructor
  · intro h j hj
    have h1 := h (2 * j) (by rw [pow_succ]; omega)
    have h2 := h (2 * j + 1) (by rw [pow_succ]; omega)
    rw [bitsOf_succ] at h1 h2
    have e1 : (2 * j) % 2 = 0 := by omega
    have e2 : (2 * j + 1) % 2 = 1 := by omega
    have e3 : (2 * j) / 2 = j := by omega
    have e4 : (2 * j + 1) / 2 = j := by omega
    rw [e1, e3] at h1; rw [e2, e4] at h2
    exact ⟨h1, h2⟩
  · intro h i hi
    rw [bitsOf_succ]
    have hj : i / 2 < 2 ^ d := by rw [pow_succ] at hi; omega
    rcases Nat.mod_two_eq_zero_or_one i with h0 | h0
    · rw [h0]; exact (h _ hj).1
    · rw [h0]; exact (h _ hj).2

/-- the walk is the sum of its tasks at depth `d` -/
theorem visit_split (c : Ctx) (z : Bool) : ∀ (d : ℕ) (lvs : List Level) (s : St), AllBranch d lvs →
    (visit c z lvs s).S = ∑ i ∈ range (2 ^ d), (taskOf c z lvs s (bitsOf d i)).S ∧
    (visit c z lvs s).E = ∑ i ∈ range (2 ^ d), (taskOf c z lvs s (bitsOf d i)).E ∧
    ((∀ i < 2 ^ d, (taskOf c z lvs s (bitsOf d i)).ok = true) → (visit c z lvs s).ok = true) := by
  intro d
  induction d with
  | zero =>
    intro lvs s _
    simp [taskOf, bitsOf, descend]
  | succ d ih =>
    intro lvs s hb
    match lvs, hb with
    | lv :: rest, ⟨hbr, hrest⟩ =>
    obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 hbr
    set s1 := large c s.G lv.batch s.a s.A s.E s.ok s with hs1
    have hv : visit c z (lv :: rest) s = Res.add (bif Nat.beq (c.cost p) 0 then ⟨0, 0, true⟩
        else visit c z rest (child c z p (needOf rest) s1 false))
        (visit c z rest (child c z p (needOf rest) s1 true)) := by
      simp only [visit, hp]; rfl
    have ht : ∀ (b : Bool) (bs : List Bool), taskOf c z (lv :: rest) s (b :: bs) =
        bif and (!b) (Nat.beq (c.cost p) 0) then ⟨0, 0, true⟩
        else taskOf c z rest (child c z p (needOf rest) s1 b) bs := by
      intro b bs
      unfold taskOf
      simp only [descend, hp]
      cases b <;> cases Nat.beq (c.cost p) 0 <;> rfl
    obtain ⟨hS2, hE2, hok2⟩ := ih rest (child c z p (needOf rest) s1 true) hrest
    obtain ⟨hS1, hE1, hok1⟩ := ih rest (child c z p (needOf rest) s1 false) hrest
    rw [hv, Res.add_S, Res.add_E, Res.add_ok]
    rw [sum_bits d (fun l => (taskOf c z (lv :: rest) s l).S),
      sum_bits d (fun l => (taskOf c z (lv :: rest) s l).E),
      all_bits d (fun l => (taskOf c z (lv :: rest) s l).ok = true)]
    simp only [ht]
    cases hc : Nat.beq (c.cost p) 0
    · simp only [Bool.not_false, Bool.and_false, Bool.not_true, Bool.false_and, cond_false]
      rw [sum_add_distrib, sum_add_distrib, ← hS1, ← hS2, ← hE1, ← hE2]
      refine ⟨rfl, rfl, fun h => ?_⟩
      rw [hok1 fun j hj => (h j hj).1, hok2 fun j hj => (h j hj).2]; rfl
    · simp only [Bool.not_false, Bool.and_true, Bool.not_true, Bool.false_and, cond_true, cond_false]
      rw [sum_add_distrib, sum_add_distrib, ← hS2, ← hE2]
      refine ⟨by simp, by simp, fun h => ?_⟩
      rw [hok2 fun j hj => (h j hj).2]; rfl

theorem descend_append (c : Ctx) (z : Bool) : ∀ (p1 p2 : List Bool) (lvs : List Level) (s : St),
    descend c z (p1 ++ p2) lvs s =
      match descend c z p1 lvs s with
      | some (rest, s') => descend c z p2 rest s'
      | none => none
  | [], p2, lvs, s => by simp [descend]
  | b :: bs, p2, [], s => by simp [descend]
  | b :: bs, p2, lv :: rest, s => by
    simp only [List.cons_append, descend]
    cases lv.branch with
    | none => rfl
    | some p =>
      simp only
      cases (and (!b) (Nat.beq ((c.cost p)) 0))
      · simp only [cond_false]; exact descend_append c z bs p2 rest _
      · rfl

theorem bitsOf_add (k d i : ℕ) : bitsOf (k + d) i = bitsOf k (i % 2 ^ k) ++ bitsOf d (i / 2 ^ k) := by
  unfold bitsOf
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  · refine List.map_congr_left fun j hj => ?_
    have hj := List.mem_range.1 hj
    show Nat.beq ((i >>> j) % 2) 1 = Nat.beq (((i % 2 ^ k) >>> j) % 2) 1
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    have e : 2 ^ k = 2 ^ j * 2 ^ (k - j) := by rw [← pow_add]; congr 1; omega
    rw [e, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd]
    exact dvd_pow_self 2 (by omega)
  · refine List.map_congr_left fun j _ => ?_
    show Nat.beq ((i >>> (k + j)) % 2) 1 = Nat.beq (((i / 2 ^ k) >>> j) % 2) 1
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, pow_add]

theorem task_from_state (c : Ctx) (z : Bool) (lvs lvk : List Level) (s0 : St) (k d : ℕ) (st : ℕ → St)
    (h1 : ∀ j < 2 ^ k, descend c z (bitsOf k j) lvs s0 = some (lvk, st j)) (i : ℕ) :
    taskOf c z lvs s0 (bitsOf (k + d) i) = taskOf c z lvk (st (i % 2 ^ k)) (bitsOf d (i / 2 ^ k)) := by
  unfold taskOf
  rw [bitsOf_add, descend_append, h1 _ (Nat.mod_lt _ (by positivity))]

/-- **The kernel's stored states and tasks add up to the whole walk.** -/
theorem runAll_split (n t W F : ℕ) (z : Bool) (k d : ℕ) (st : ℕ → St) (vals : ℕ → Res)
    (hAB : AllBranch (k + d) (setup n t W F z).2.1)
    (h1 : ∀ j < 2 ^ k, stateAt n t W F z (bitsOf k j) = some (levelsFrom n t W F z k, st j))
    (h2 : ∀ i < 2 ^ (k + d), taskFrom n t W F z k (st (i % 2 ^ k)) (bitsOf d (i / 2 ^ k)) = vals i) :
    (runAll n t W F z).S = ∑ i ∈ range (2 ^ (k + d)), (vals i).S ∧
    (runAll n t W F z).E = ∑ i ∈ range (2 ^ (k + d)), (vals i).E ∧
    ((∀ i < 2 ^ (k + d), (vals i).ok = true) → (runAll n t W F z).ok = true) := by
  obtain ⟨hS, hE, hok⟩ := visit_split (setup n t W F z).1 z (k + d) (setup n t W F z).2.1
    (setup n t W F z).2.2 hAB
  have ht : ∀ i < 2 ^ (k + d), taskOf (setup n t W F z).1 z (setup n t W F z).2.1 (setup n t W F z).2.2
      (bitsOf (k + d) i) = vals i := by
    intro i hi
    have := task_from_state (setup n t W F z).1 z (setup n t W F z).2.1 ((setup n t W F z).2.1.drop k)
      (setup n t W F z).2.2 k d st (fun j hj => h1 j hj) i
    rw [this]; exact h2 i hi
  have hrun : runAll n t W F z = visit (setup n t W F z).1 z (setup n t W F z).2.1 (setup n t W F z).2.2 := rfl
  rw [hrun]
  refine ⟨hS.trans (sum_congr rfl fun i hi => by rw [ht i (mem_range.1 hi)]),
    hE.trans (sum_congr rfl fun i hi => by rw [ht i (mem_range.1 hi)]), fun h => hok fun i hi => ?_⟩
  rw [ht i hi]; exact h i hi

end MolProof
