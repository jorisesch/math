import Algo
import Reduction
/-!
# The depth-first evaluation computes the subset sum (exact algebra)

`exVisit` mirrors the kernel's `visit` on exact power series. With the levels well formed it equals
`wt · 2^{-Σ sh} · Σ_{U ⊆ R} ∏_{p ∈ R \ U} cost p · [y^L] (Λ · T_{S ∪ U}^z)`.
-/
open Polynomial Finset MolRed MolCert

namespace MolDfs

/-- `f(y^q)` (identity for `q = 0`, never used) -/
noncomputable def ex (q : ℕ) (f : PowerSeries ℚ) : PowerSeries ℚ :=
  if h : q = 0 then f else PowerSeries.expand q h f

theorem ex_eq {q : ℕ} (hq : q ≠ 0) (f : PowerSeries ℚ) : ex q f = PowerSeries.expand q hq f := by
  simp [ex, hq]

/-- the factor of one large prime: `(cost q + T_S^{-z}(y^q)) / 2^{sh}` -/
noncomputable def bigFac (t : ℕ) (z : Bool) (S : Finset ℕ) (q sh : ℕ) : PowerSeries ℚ :=
  PowerSeries.C (1 / 2 ^ sh : ℚ) * (PowerSeries.C (cost t q : ℚ) + ex q (Tz S (!z)))

noncomputable def exLarge (t : ℕ) (z : Bool) (S : Finset ℕ) :
    List (ℕ × ℕ) → PowerSeries ℚ → PowerSeries ℚ
  | [], Λ => Λ
  | (q, sh) :: rest, Λ => exLarge t z S rest (Λ * bigFac t z S q sh)

/-- `visit` on exact series: `Λ` holds the large factors, the state series is `Λ · T_S^z` -/
noncomputable def exVisit (L t : ℕ) (z : Bool) : List Level → Finset ℕ → PowerSeries ℚ → ℚ → ℚ
  | [], _, _, _ => 0
  | lv :: rest, S, Λ, wt =>
    match lv.branch with
    | none => wt * PowerSeries.coeff L (exLarge t z S lv.batch Λ * Tz S z)
    | some p =>
      (if cost t p = 0 then 0 else exVisit L t z rest S (exLarge t z S lv.batch Λ) (wt * cost t p)) +
        exVisit L t z rest (insert p S) (exLarge t z S lv.batch Λ) wt

/-! ## Primes of the levels -/

def batchPrimes (b : List (ℕ × ℕ)) : List ℕ := b.map Prod.fst

def lvPrimes (lv : Level) : List ℕ := batchPrimes lv.batch ++ lv.branch.toList

def allPrimes : List Level → List ℕ
  | [] => []
  | lv :: rest => lvPrimes lv ++ allPrimes rest

def shSum (b : List (ℕ × ℕ)) : ℕ := (b.map Prod.snd).sum

def allSh : List Level → ℕ
  | [] => 0
  | lv :: rest => shSum lv.batch + allSh rest

/-! ## Adding primes `≥ m` keeps `T_S` modulo `X^m` -/

theorem Tz_union_cong {S : Finset ℕ} (hS : ∀ r ∈ S, r.Prime) (z : Bool) {m : ℕ} :
    ∀ U : Finset ℕ, (∀ r ∈ U, r.Prime ∧ m ≤ r) → Disjoint S U → Cong m (Tz (S ∪ U) z) (Tz S z) := by
  intro U
  induction U using Finset.induction_on with
  | empty => intros; simpa using Cong.refl m (Tz S z)
  | insert r U hr ih =>
    intro hU hSU
    have hU' : ∀ x ∈ U, x.Prime ∧ m ≤ x := fun x hx => hU x (mem_insert_of_mem hx)
    have hSU' : Disjoint S U := disjoint_of_subset_right (subset_insert r U) hSU
    have hrS : r ∉ S := fun h => disjoint_left.1 hSU h (mem_insert_self r U)
    have hSUp : ∀ x ∈ S ∪ U, x.Prime := by
      intro x hx; rcases mem_union.1 hx with h | h
      · exact hS x h
      · exact (hU' x h).1
    have hrSU : r ∉ S ∪ U := by simp [hrS, hr]
    rw [union_insert]
    exact (Tz_insert_cong hSUp (hU r (mem_insert_self r U)).1 hrSU z (hU r (mem_insert_self r U)).2).trans
      (ih hU' hSU')

/-- including a large prime `q` after primes `> L / q`: the factor is `T_S^{-z}(y^q)` mod `y^{L+1}` -/
theorem Tz_insert_big_cong {S U : Finset ℕ} (hS : ∀ r ∈ S, r.Prime) (z : Bool) {L q : ℕ}
    (hq : q.Prime) (hqSU : q ∉ S ∪ U) (hU : ∀ r ∈ U, r.Prime ∧ L < r * q) (hSU : Disjoint S U) :
    Cong (L + 1) (Tz (insert q (S ∪ U)) z) (Tz (S ∪ U) z * ex q (Tz S (!z))) := by
  have hSUp : ∀ x ∈ S ∪ U, x.Prime := by
    intro x hx; rcases mem_union.1 hx with h | h
    · exact hS x h
    · exact (hU x h).1
  rw [Tz_insert hSUp hq hqSU, ex_eq hq.ne_zero]
  refine (Cong.refl _ _).mul ?_
  have hc : Cong (L / q + 1) (Tz (S ∪ U) (!z)) (Tz S (!z)) :=
    Tz_union_cong hS (!z) U (fun r hr => ⟨(hU r hr).1, by
      have := (hU r hr).2
      by_contra h
      push_neg at h
      have : r * q ≤ L / q * q := Nat.mul_le_mul_right q (by omega)
      have := Nat.div_mul_le_self L q
      omega⟩) hSU
  have := hc.expand q hq.ne_zero
  refine this.mono ?_
  have := Nat.lt_div_mul_add (a := L) hq.pos
  nlinarith [Nat.div_add_mod L q, Nat.mod_lt L hq.pos]

/-! ## Subset sums -/

/-- the target `Σ_{U ⊆ R} ∏_{p ∈ R \ U} cost p · [y^L] (Λ · T_{S ∪ U}^z)` -/
noncomputable def Tgt (L t : ℕ) (z : Bool) (R S : Finset ℕ) (Λ : PowerSeries ℚ) : ℚ :=
  ∑ U ∈ R.powerset, (∏ p ∈ R \ U, (cost t p : ℚ)) * PowerSeries.coeff L (Λ * Tz (S ∪ U) z)

theorem sum_insert_weight {R : Finset ℕ} {q : ℕ} (hq : q ∉ R) (w : ℕ → ℚ) (f : Finset ℕ → ℚ) :
    ∑ U ∈ (insert q R).powerset, (∏ p ∈ insert q R \ U, w p) * f U
      = ∑ U ∈ R.powerset, (∏ p ∈ R \ U, w p) * (w q * f U + f (insert q U)) := by
  rw [sum_powerset_insert hq, ← sum_add_distrib]
  refine sum_congr rfl fun U hU => ?_
  have hUR := mem_powerset.1 hU
  have hqU : q ∉ U := fun h => hq (hUR h)
  have e1 : insert q R \ U = insert q (R \ U) := by
    ext x; simp only [mem_sdiff, mem_insert]; constructor
    · rintro ⟨h1 | h1, h2⟩
      · left; exact h1
      · right; exact ⟨h1, h2⟩
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨Or.inl rfl, hqU⟩
      · exact ⟨Or.inr h1, h2⟩
  have e2 : insert q R \ insert q U = R \ U := by
    ext x; simp only [mem_sdiff, mem_insert]; constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact absurd (Or.inl h1) h2
      · exact ⟨h1, fun h => h2 (Or.inr h)⟩
    · rintro ⟨h1, h2⟩
      refine ⟨Or.inr h1, ?_⟩
      rintro (rfl | h)
      · exact hq h1
      · exact h2 h
  rw [e1, e2, prod_insert (fun h => hq (mem_sdiff.1 h).1)]
  ring

/-- the batch condition: every prime popped has `r q > L` for each prime `r` still undecided after it -/
def BatchOK (L : ℕ) : List (ℕ × ℕ) → List ℕ → Prop
  | [], _ => True
  | (q, _) :: bt, R => (∀ r ∈ batchPrimes bt ++ R, L < r * q) ∧ BatchOK L bt R

theorem coeff_congr_mul {L : ℕ} {Λ A B : PowerSeries ℚ} (h : Cong (L + 1) A B) :
    PowerSeries.coeff L (Λ * A) = PowerSeries.coeff L (Λ * B) :=
  ((Cong.refl _ Λ).mul h).coeff (Nat.lt_succ_self L)

/-- popping a batch of large primes -/
theorem Tgt_large (L t : ℕ) (z : Bool) {S : Finset ℕ} (hS : ∀ r ∈ S, r.Prime) :
    ∀ (bt : List (ℕ × ℕ)) (R2 : Finset ℕ) (Λ : PowerSeries ℚ),
    (∀ q ∈ batchPrimes bt, q.Prime) → (∀ r ∈ R2, r.Prime) →
    (batchPrimes bt).Nodup → (∀ q ∈ batchPrimes bt, q ∉ R2 ∧ q ∉ S) → Disjoint S R2 →
    BatchOK L bt R2.toList →
    Tgt L t z R2 S (exLarge t z S bt Λ)
      = 1 / 2 ^ shSum bt * Tgt L t z ((batchPrimes bt).toFinset ∪ R2) S Λ := by
  intro bt
  induction bt with
  | nil => intros; simp [exLarge, shSum, batchPrimes]
  | cons e bt ih =>
    obtain ⟨q, sh⟩ := e
    intro R2 Λ hP hR2 hnd hdisj hSR hok
    simp only [batchPrimes, List.map_cons, List.mem_cons, forall_eq_or_imp, List.nodup_cons] at hP hnd hdisj
    obtain ⟨hok1, hok2⟩ := hok
    rw [exLarge, ih R2 _ hP.2 hR2 hnd.2 hdisj.2 hSR hok2]
    set R' := (batchPrimes bt).toFinset ∪ R2 with hR'
    have hqR' : q ∉ R' := by
      simp only [hR', mem_union, List.mem_toFinset, not_or]; exact ⟨hnd.1, hdisj.1.1⟩
    have hR'p : ∀ r ∈ R', r.Prime ∧ L < r * q := by
      intro r hr
      rcases mem_union.1 hr with h | h
      · exact ⟨hP.2 r (List.mem_toFinset.1 h), hok1 r (List.mem_append_left _ (List.mem_toFinset.1 h))⟩
      · exact ⟨hR2 r h, hok1 r (List.mem_append_right _ (Finset.mem_toList.2 h))⟩
    have hSR' : Disjoint S R' := by
      rw [disjoint_left]; intro r hrS hrR'
      rcases mem_union.1 hrR' with h | h
      · exact (hdisj.2 r (List.mem_toFinset.1 h)).2 hrS
      · exact disjoint_left.1 hSR hrS h
    have hset : (batchPrimes ((q, sh) :: bt)).toFinset ∪ R2 = insert q R' := by
      simp [batchPrimes, hR', insert_union]
    rw [hset]
    unfold Tgt
    rw [sum_insert_weight hqR']
    simp only [mul_sum]
    refine sum_congr rfl fun U hU => ?_
    have hUR' := mem_powerset.1 hU
    have hqSU : q ∉ S ∪ U := by
      simp only [mem_union, not_or]; exact ⟨hdisj.1.2, fun h => hqR' (hUR' h)⟩
    have hcong := Tz_insert_big_cong hS z hP.1 hqSU (fun r hr => hR'p r (hUR' hr))
      (disjoint_of_subset_right hUR' hSR')
    rw [show S ∪ insert q U = insert q (S ∪ U) by rw [union_insert], coeff_congr_mul hcong]
    unfold bigFac
    rw [show Λ * (PowerSeries.C (1 / 2 ^ sh : ℚ) * (PowerSeries.C (cost t q : ℚ) + ex q (Tz S (!z))))
        * Tz (S ∪ U) z = PowerSeries.C (1 / 2 ^ sh : ℚ) * (PowerSeries.C (cost t q : ℚ) *
          (Λ * Tz (S ∪ U) z) + Λ * (Tz (S ∪ U) z * ex q (Tz S (!z)))) by ring]
    rw [PowerSeries.coeff_C_mul, map_add, PowerSeries.coeff_C_mul]
    simp only [shSum, List.map_cons, List.sum_cons, pow_add]
    field_simp

/-- well-formed levels: the batch condition at every level, branching levels until a last leaf level -/
def WFl (L : ℕ) : List Level → Prop
  | [] => False
  | lv :: rest => BatchOK L lv.batch (lv.branch.toList ++ allPrimes rest) ∧
      match lv.branch with
      | none => rest = []
      | some _ => WFl L rest

theorem BatchOK_congr {L : ℕ} : ∀ (bt : List (ℕ × ℕ)) {R R' : List ℕ}, (∀ x, x ∈ R ↔ x ∈ R') →
    BatchOK L bt R → BatchOK L bt R'
  | [], _, _, _, _ => trivial
  | (q, sh) :: bt, R, R', h, ⟨h1, h2⟩ => by
    refine ⟨fun r hr => h1 r ?_, BatchOK_congr bt h h2⟩
    rcases List.mem_append.1 hr with h3 | h3
    · exact List.mem_append_left _ h3
    · exact List.mem_append_right _ ((h r).2 h3)

/-- **The depth-first evaluation computes the subset sum.** -/
theorem exVisit_eq (L t : ℕ) (z : Bool) : ∀ (lvs : List Level) (S : Finset ℕ) (Λ : PowerSeries ℚ) (wt : ℚ),
    (∀ r ∈ S, r.Prime) → (∀ r ∈ allPrimes lvs, r.Prime) → (allPrimes lvs).Nodup →
    (∀ r ∈ allPrimes lvs, r ∉ S) → WFl L lvs →
    exVisit L t z lvs S Λ wt = wt / 2 ^ allSh lvs * Tgt L t z (allPrimes lvs).toFinset S Λ := by
  intro lvs
  induction lvs with
  | nil => intro _ _ _ _ _ _ _ h; exact h.elim
  | cons lv rest ih =>
    intro S Λ wt hS hP hnd hdisj hwf
    obtain ⟨hok, hrest⟩ := hwf
    have e : allPrimes (lv :: rest) = batchPrimes lv.batch ++ (lv.branch.toList ++ allPrimes rest) := by
      simp [allPrimes, lvPrimes]
    rw [e] at hP hnd hdisj ⊢
    rw [List.nodup_append] at hnd
    obtain ⟨hnd1, hnd2, hnd3⟩ := hnd
    have hPb : ∀ q ∈ batchPrimes lv.batch, q.Prime := fun q hq => hP q (List.mem_append_left _ hq)
    have hPr : ∀ r ∈ lv.branch.toList ++ allPrimes rest, r.Prime :=
      fun r hr => hP r (List.mem_append_right _ hr)
    have hdb : ∀ q ∈ batchPrimes lv.batch, q ∉ S := fun q hq => hdisj q (List.mem_append_left _ hq)
    have hdr : ∀ r ∈ lv.branch.toList ++ allPrimes rest, r ∉ S :=
      fun r hr => hdisj r (List.mem_append_right _ hr)
    set R2 := (lv.branch.toList ++ allPrimes rest).toFinset with hR2
    have hTl := Tgt_large L t z hS lv.batch R2 Λ hPb (fun r hr => hPr r (List.mem_toFinset.1 hr)) hnd1
      (fun q hq => ⟨fun h => hnd3 q hq q (List.mem_toFinset.1 h) rfl, hdb q hq⟩)
      (by rw [disjoint_left]; intro r hrS hrR; exact hdr r (List.mem_toFinset.1 hrR) hrS)
      (BatchOK_congr _ (fun x => by simp [hR2]) hok)
    have hset : (batchPrimes lv.batch ++ (lv.branch.toList ++ allPrimes rest)).toFinset
        = (batchPrimes lv.batch).toFinset ∪ R2 := by
      rw [hR2, List.toFinset_append]
    rw [hset]
    cases hb : lv.branch with
    | none =>
      rw [hb] at hrest
      simp only at hrest
      subst hrest
      have hR2e : R2 = ∅ := by simp [hR2, hb, allPrimes]
      rw [hR2e] at hTl
      rw [hR2e, exVisit, hb]
      simp only [allSh, add_zero]
      rw [show wt / 2 ^ shSum lv.batch * Tgt L t z ((batchPrimes lv.batch).toFinset ∪ ∅) S Λ
        = wt * (1 / 2 ^ shSum lv.batch * Tgt L t z ((batchPrimes lv.batch).toFinset ∪ ∅) S Λ) by ring,
        ← hTl]
      simp [Tgt]
    | some p =>
      rw [hb] at hrest
      simp only at hrest
      rw [hb] at hPr hdr hnd2
      simp only [Option.toList_some, List.singleton_append, List.mem_cons, forall_eq_or_imp,
        List.nodup_cons] at hPr hdr hnd2
      have hR2e : R2 = insert p (allPrimes rest).toFinset := by
        rw [hR2, hb]; simp
      rw [hR2e] at hTl
      rw [hR2e]
      set Λ' := exLarge t z S lv.batch Λ
      have hS' : ∀ r ∈ insert p S, r.Prime := by
        intro r hr; rcases mem_insert.1 hr with h | h
        · exact h ▸ hPr.1
        · exact hS r h
      have hdr' : ∀ r ∈ allPrimes rest, r ∉ insert p S := by
        intro r hr hrS
        rcases mem_insert.1 hrS with h | h
        · exact hnd2.1 (h ▸ hr)
        · exact hdr.2 r hr h
      have IH1 := ih S Λ' (wt * cost t p) hS hPr.2 hnd2.2 hdr.2 hrest
      have IH2 := ih (insert p S) Λ' wt hS' hPr.2 hnd2.2 hdr' hrest
      have hpR : p ∉ (allPrimes rest).toFinset := fun h => hnd2.1 (List.mem_toFinset.1 h)
      have hcomb : Tgt L t z (insert p (allPrimes rest).toFinset) S Λ'
          = (cost t p : ℚ) * Tgt L t z (allPrimes rest).toFinset S Λ'
            + Tgt L t z (allPrimes rest).toFinset (insert p S) Λ' := by
        unfold Tgt
        rw [sum_insert_weight hpR, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun U _ => ?_
        rw [show insert p S ∪ U = S ∪ insert p U by rw [insert_union, union_insert]]
        ring
      have hval : exVisit L t z (lv :: rest) S Λ wt
          = wt / 2 ^ allSh rest * Tgt L t z (insert p (allPrimes rest).toFinset) S Λ' := by
        rw [exVisit, hb]
        simp only
        rw [hcomb, IH2]
        split_ifs with hc
        · rw [hc]; simp
        · rw [IH1]; ring
      rw [hval, hTl, allSh]
      rw [pow_add]
      field_simp

end MolDfs
