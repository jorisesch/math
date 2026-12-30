import Terms
/-!
# The walk computes the subset sum up to its error bound
-/
open Finset MolRed MolCert MolDfs

namespace MolProof

open PowerSeries

theorem coeff_ARep {L t W N : ℕ} {α : ℕ → ℤ} (hW : 0 < W) (h : ARep L W N α) {i : ℕ} (hi : i < L + 1) :
    (mkCtx L t W).coeff N i = α i := by
  unfold Ctx.coeff
  simp only [mkCtx_W, mkCtx_h]
  have hd := fun j hj => bdig_lt_W hW (h.2 j hj)
  have e1 : Nat.land (Nat.shiftRight N (Nat.mul W i)) (Nat.sub (Nat.shiftLeft 1 W) 1) = bdig (2 ^ (W - 1)) α i := by
    show (N >>> (W * i)) &&& (1 <<< W - 1) = _
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod, pow_mul, h.1]
    exact ofDig_digit hd hi
  rw [e1, Int.subNatNat_eq_coe]
  obtain ⟨h1, _⟩ := h.2 i hi
  unfold bdig
  rw [Int.toNat_of_nonneg (by push_cast; linarith)]
  push_cast; ring

theorem large_pass (c : Ctx) (G : PG) : ∀ (bt : List (ℕ × ℕ)) (a A E : ℕ) (ok : Bool) (s : St),
    (large c G bt a A E ok s).terms = s.terms ∧ (large c G bt a A E ok s).G = s.G ∧
      (large c G bt a A E ok s).wt = s.wt
  | [], _, _, _, _, _ => ⟨rfl, rfl, rfl⟩
  | (q, sh) :: rest, a, A, E, ok, s => by rw [large_cons]; exact large_pass c G rest _ _ _ _ s

theorem large_ok (c : Ctx) (G : PG) : ∀ (bt : List (ℕ × ℕ)) (a A E : ℕ) (ok : Bool) (s : St),
    (large c G bt a A E ok s).ok = true → ok = true
  | [], _, _, _, _, _, h => h
  | (q, sh) :: rest, a, A, E, ok, s, h => by
    rw [large_cons] at h
    have := large_ok c G rest _ _ _ _ s h
    simp only [Bool.and_eq_true] at this
    exact this.1.1

theorem large_inv {L t W : ℕ} (hW : 16 ≤ W) (hL : L < 4096) (z : Bool) {S : Finset ℕ}
    (hS : ∀ r ∈ S, r.Prime) {G : PG} (hG : Good G (Tz S (!z))) :
    ∀ (bt : List (ℕ × ℕ)) (a A E : ℕ) (ok : Bool) (s : St) (Λ : PowerSeries ℚ) (α : ℕ → ℤ),
    (∀ e ∈ bt, 0 < e.1 ∧ e.1 ≤ L ∧ e.2 < W ∧ 16 * (L / e.1 + 1 + 2) ≤ W * e.1) →
    ARep L W a α → (∀ i < L + 1, |(α i : ℚ) - coeff i (Λ * Tz S z)| ≤ E) →
    (large (mkCtx L t W) G bt a A E ok s).ok = true →
    ∃ α', ARep L W (large (mkCtx L t W) G bt a A E ok s).a α' ∧
      ∀ i < L + 1, |(α' i : ℚ) - coeff i (exLarge t z S bt Λ * Tz S z)|
        ≤ (large (mkCtx L t W) G bt a A E ok s).E := by
  intro bt
  induction bt with
  | nil => intro a A E ok s Λ α _ hA hE _; exact ⟨α, hA, hE⟩
  | cons e rest ih =>
    intro a A E ok s Λ α hbt hA hE hok
    obtain ⟨q, sh⟩ := e
    obtain ⟨hq, hqL, hsh, hsq⟩ := hbt (q, sh) List.mem_cons_self
    rw [large_cons] at hok ⊢
    generalize hc0 : mkCtx L t W = c at hok ⊢
    have hok' := large_ok c G rest _ _ _ _ s hok
    subst hc0
    simp only [Bool.and_eq_true] at hok'
    obtain ⟨⟨_, hlen⟩, hfit⟩ := hok'
    have hlen' : (G.take (L / q + 1)).len = L / q + 1 := Nat.eq_of_beq_eq_true hlen
    have hc : (mkCtx L t W).cost q = cost t q := cost_eq t q
    simp only [hc] at hfit hok ⊢
    obtain ⟨α', hA', hE'⟩ := large_one (t := t) (Y := Λ * Tz S z) (F := Tz S (!z)) hW hq hqL hsh hsq hL hA hE hG
      (by rw [coeff_zero_eq_constantCoeff_apply, Tz_cc hS]) hlen' hfit
    refine ih _ _ _ _ s (Λ * bigFac t z S q sh) α' (fun e he => hbt e (List.mem_cons_of_mem _ he))
      hA' (fun i hi => ?_) hok
    have := hE' i hi
    rw [show Λ * Tz S z * (PowerSeries.C (1 / 2 ^ sh : ℚ) * (PowerSeries.C (cost t q : ℚ) + ex q (Tz S (!z))))
      = Λ * bigFac t z S q sh * Tz S z by unfold bigFac; ring] at this
    exact this

theorem child_false (c : Ctx) (z : Bool) (p nd : ℕ) (s : St) :
    child c z p nd s false = ⟨s.a, s.A, s.E, keep c.L p s.terms, s.G.take nd, Nat.mul s.wt p, s.ok⟩ := rfl

theorem child_true (c : Ctx) (z : Bool) (p nd : ℕ) (s : St) :
    child c z p nd s true =
      ⟨steps c z (mkNew c.L p s.terms) s.a, Nat.mul s.A (s.G.take (Nat.add (Nat.div c.L p) 1)).l1,
        Nat.mul s.E (s.G.take (Nat.add (Nat.div c.L p) 1)).l1,
        keep c.L p (s.terms ++ mkNew c.L p s.terms),
        (gsteps z (mkNew c.L p s.terms) (s.G.take nd) true).1, s.wt,
        and (and s.ok (gsteps z (mkNew c.L p s.terms) (s.G.take nd) true).2)
          (c.fits s.a (s.G.take (Nat.add (Nat.div c.L p) 1)).l1)⟩ := rfl

theorem Res.add_S (r1 r2 : Res) : (Res.add r1 r2).S = r1.S + r2.S := by cases r1; cases r2; rfl
theorem Res.add_E (r1 r2 : Res) : (Res.add r1 r2).E = r1.E + r2.E := by cases r1; cases r2; rfl
theorem Res.add_ok (r1 r2 : Res) : (Res.add r1 r2).ok = (r1.ok && r2.ok) := by cases r1; cases r2; rfl

theorem visit_ok (c : Ctx) (z : Bool) : ∀ (lvs : List Level) (s : St),
    (visit c z lvs s).ok = true → s.ok = true
  | [], _, h => by simp [visit] at h
  | lv :: rest, s, h => by
    simp only [visit] at h
    apply large_ok c s.G lv.batch s.a s.A s.E s.ok s
    cases hb : lv.branch with
    | none => rw [hb] at h; exact h
    | some p =>
      rw [hb] at h
      simp only [Res.add_ok, Bool.and_eq_true] at h
      have := visit_ok c z rest _ h.2
      rw [child_true] at this
      simp only [Bool.and_eq_true] at this
      exact this.1.1

/-! ## The approximation theorem -/

def LvOK (L W : ℕ) : ℕ → List Level → Prop
  | _, [] => True
  | m, lv :: rest => (∀ e ∈ lv.batch, 0 < e.1 ∧ e.1 ≤ L ∧ e.2 < W ∧ 16 * (L / e.1 + 1 + 2) ≤ W * e.1) ∧
      match lv.branch with
      | none => True
      | some p => m ≤ p ∧ L / p + 1 ≤ lv.need ∧ needOf rest ≤ lv.need ∧ needOf rest ≤ L + 1 ∧
          LvOK L W p rest

def SInv (L W : ℕ) (z : Bool) (m nd : ℕ) (S : Finset ℕ) (Λ : PowerSeries ℚ) (s : St) : Prop :=
  (∃ α, ARep L W s.a α ∧ ∀ i < L + 1, |(α i : ℚ) - coeff i (Λ * Tz S z)| ≤ s.E) ∧
    Good s.G (Tz S (!z)) ∧ nd ≤ s.G.len ∧ TermsOK L S m s.terms

theorem visit_approx {L t W : ℕ} (hW : 16 ≤ W) (hL : L < 4096) (z : Bool) :
    ∀ (lvs : List Level) (m : ℕ) (S : Finset ℕ) (Λ : PowerSeries ℚ) (s : St),
    LvOK L W m lvs → (∀ r ∈ S, r.Prime) → (∀ r ∈ allPrimes lvs, r.Prime) → (allPrimes lvs).Nodup →
    (∀ r ∈ allPrimes lvs, r ∉ S) → SInv L W z m (needOf lvs) S Λ s →
    (visit (mkCtx L t W) z lvs s).ok = true →
    |((visit (mkCtx L t W) z lvs s).S : ℚ) - exVisit L t z lvs S Λ s.wt| ≤ (visit (mkCtx L t W) z lvs s).E := by
  have hW0 : 0 < W := by omega
  intro lvs
  induction lvs with
  | nil => intro _ _ _ _ _ _ _ _ _ _ h; simp [visit] at h
  | cons lv rest ih =>
    intro m S Λ s hlv hS hP hnd hdisj hinv hok
    obtain ⟨⟨α, hA, hE⟩, hG, hGl, hT⟩ := hinv
    obtain ⟨hbt, hbr⟩ := hlv
    set c := mkCtx L t W with hc
    set s1 := large c s.G lv.batch s.a s.A s.E s.ok s with hs1
    obtain ⟨hs1t, hs1G, hs1w⟩ := large_pass c s.G lv.batch s.a s.A s.E s.ok s
    rw [← hs1] at hs1t hs1G hs1w
    have e : allPrimes (lv :: rest) = batchPrimes lv.batch ++ (lv.branch.toList ++ allPrimes rest) := by
      simp [allPrimes, lvPrimes]
    rw [e] at hP hnd hdisj
    rw [List.nodup_append] at hnd
    obtain ⟨_, hnd2, _⟩ := hnd
    have hPr : ∀ r ∈ lv.branch.toList ++ allPrimes rest, r.Prime :=
      fun r hr => hP r (List.mem_append_right _ hr)
    have hdr : ∀ r ∈ lv.branch.toList ++ allPrimes rest, r ∉ S :=
      fun r hr => hdisj r (List.mem_append_right _ hr)
    -- the large primes
    have hlarge : s1.ok = true → ∃ α1, ARep L W s1.a α1 ∧
        ∀ i < L + 1, |(α1 i : ℚ) - coeff i (exLarge t z S lv.batch Λ * Tz S z)| ≤ s1.E :=
      fun h1 => large_inv hW hL z hS hG lv.batch s.a s.A s.E s.ok s Λ α hbt hA hE h1
    set Λ1 := exLarge t z S lv.batch Λ with hΛ1
    cases hb : lv.branch with
    | none =>
      have hv : visit c z (lv :: rest) s = ⟨Int.mul (Int.ofNat s1.wt) (c.coeff s1.a c.L),
          Nat.mul s1.wt s1.E, s1.ok⟩ := by
        simp only [visit, hb]; rfl
      rw [hv] at hok ⊢
      obtain ⟨α1, hA1, hE1⟩ := hlarge hok
      simp only [exVisit, hb]
      rw [show c.L = L from rfl, coeff_ARep hW0 hA1 (Nat.lt_succ_self L), hs1w]
      have := hE1 L (Nat.lt_succ_self L)
      show |((s.wt * α1 L : ℤ) : ℚ) - s.wt * coeff L (Λ1 * Tz S z)| ≤ ((s.wt * s1.E : ℕ) : ℚ)
      push_cast
      rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℚ) ≤ s.wt)]
      exact mul_le_mul_of_nonneg_left this (by positivity)
    | some p =>
      rw [hb] at hbr hPr hdr hnd2
      simp only at hbr
      obtain ⟨hmp, hpneed, hrneed, hrL, hlvr⟩ := hbr
      simp only [Option.toList_some, List.singleton_append, List.mem_cons, forall_eq_or_imp,
        List.nodup_cons] at hPr hdr hnd2
      have hp := hPr.1
      have hS' : ∀ r ∈ insert p S, r.Prime := by
        intro r hr; rcases mem_insert.1 hr with h | h
        · exact h ▸ hp
        · exact hS r h
      have hdr' : ∀ r ∈ allPrimes rest, r ∉ insert p S := by
        intro r hr hrS
        rcases mem_insert.1 hrS with h | h
        · exact hnd2.1 (h ▸ hr)
        · exact hdr.2 r hr h
      set nd := needOf rest with hnd
      set r1 : Res := bif Nat.beq (c.cost p) 0 then ⟨0, 0, true⟩
        else visit c z rest (child c z p nd s1 false) with hr1
      set r2 := visit c z rest (child c z p nd s1 true) with hr2
      have hv : visit c z (lv :: rest) s = Res.add r1 r2 := by simp only [visit, hb]; rfl
      rw [hv] at hok ⊢
      rw [Res.add_ok, Bool.and_eq_true] at hok
      have hok2 := visit_ok c z rest _ hok.2
      rw [child_true] at hok2
      simp only [Bool.and_eq_true] at hok2
      obtain ⟨⟨hok1, hokG⟩, hfit⟩ := hok2
      obtain ⟨α1, hA1, hE1⟩ := hlarge hok1
      rw [hs1G] at hokG hfit
      have hneedc : needOf (lv :: rest) = lv.need := rfl
      have hGlen : L / p + 1 ≤ s.G.len := le_trans hpneed hGl
      have htk : (s.G.take (L / p + 1)).len = L / p + 1 := by
        rw [(Good_take hG _).2]; omega
      rw [hs1t] at hokG
      obtain ⟨Us, hUs, hUnd, hUsub, hUall⟩ := hT
      have hTm : TermsOK L S m s.terms := ⟨Us, hUs, hUnd, hUsub, hUall⟩
      have hpS : p ∉ S := hdr.1
      -- include
      have IH2 : |(r2.S : ℚ) - exVisit L t z rest (insert p S) Λ1 s.wt| ≤ r2.E := by
        obtain ⟨α2, hA2, hE2⟩ := include_a (t := t) (E := s1.E) (Y := Λ1 * Tz S z) hW hL hS hp z hUnd hUsub
          (fun U hU hle => hUall U hU (le_trans (Nat.mul_le_mul_left _ hmp) hle)) hA1 hE1 hG htk hfit
        have hGinc := include_G (nd := nd) z hS hp hpS hTm hmp hrL hG hokG
        set ch := child c z p nd s1 true with hch
        have ha : ch.a = steps (mkCtx L t W) z (mkNew L p (Us.map tau)) s1.a := by
          simp only [hch, child_true, hs1t, hUs, mkCtx_L, hc]
        have hE : ch.E = s1.E * (s.G.take (L / p + 1)).l1 := by
          simp only [hch, child_true, hs1G, mkCtx_L, hc]; rfl
        have hGc : ch.G = (gsteps z (mkNew L p s.terms) (s.G.take nd) true).1 := by
          simp only [hch, child_true, hs1t, hs1G, mkCtx_L, hc]
        have htc : ch.terms = keep L p (s.terms ++ mkNew L p s.terms) := by
          simp only [hch, child_true, hs1t, mkCtx_L, hc]
        have hwc : ch.wt = s.wt := by simp only [hch, child_true, hs1w]
        have := ih p (insert p S) Λ1 ch hlvr hS' hPr.2 hnd2.2 hdr' ?_ hok.2
        · rw [hwc] at this; exact this
        refine ⟨⟨α2, ?_, fun i hi => ?_⟩, ?_, ?_, ?_⟩
        · rw [ha]; exact hA2
        · rw [hE, Tz_insert hS hp hpS z, ← ex_eq hp.ne_zero, ← mul_assoc]; exact hE2 i hi
        · rw [hGc]; exact hGinc.1
        · rw [hGc, hGinc.2]; omega
        · rw [htc]; exact hTm.incl hmp hpS
      -- exclude
      have IH1 : |(r1.S : ℚ) - (if cost t p = 0 then 0 else exVisit L t z rest S Λ1 (s.wt * cost t p))|
          ≤ r1.E := by
        by_cases hc0 : cost t p = 0
        · have h0 : Nat.beq (c.cost p) 0 = true := by
            rw [hc, cost_eq, hc0]; rfl
          rw [if_pos hc0, hr1, h0]; simp
        · have h0 : Nat.beq (c.cost p) 0 = false := by
            rw [hc, cost_eq]; exact Bool.eq_false_iff.2 (fun h => hc0 (Nat.eq_of_beq_eq_true h))
          have hcp : cost t p = p := by unfold cost at hc0 ⊢; split_ifs at hc0 ⊢ <;> simp_all
          rw [if_neg hc0, hcp]
          have hr1' : r1 = visit c z rest (child c z p nd s1 false) := by rw [hr1, h0]; rfl
          rw [hr1'] at hok ⊢
          set ch := child c z p nd s1 false with hch
          have ha : ch.a = s1.a := by simp only [hch, child_false]
          have hE : ch.E = s1.E := by simp only [hch, child_false]
          have hGc : ch.G = s.G.take nd := by simp only [hch, child_false, hs1G]
          have htc : ch.terms = keep L p s.terms := by simp only [hch, child_false, hs1t, mkCtx_L, hc]
          have hwc : ch.wt = s.wt * p := by simp only [hch, child_false, hs1w]; rfl
          have := ih p S Λ1 ch hlvr hS hPr.2 hnd2.2 hdr.2 ?_ hok.1
          · rw [hwc] at this; push_cast at this; exact this
          refine ⟨⟨α1, ?_, fun i hi => ?_⟩, ?_, ?_, ?_⟩
          · rw [ha]; exact hA1
          · rw [hE]; exact hE1 i hi
          · rw [hGc]; exact (Good_take hG nd).1
          · rw [hGc, (Good_take hG nd).2]; omega
          · rw [htc]; exact hTm.excl hmp
      have hval : exVisit L t z (lv :: rest) S Λ s.wt =
          (if cost t p = 0 then 0 else exVisit L t z rest S Λ1 (s.wt * cost t p)) +
            exVisit L t z rest (insert p S) Λ1 s.wt := by
        simp only [exVisit, hb]; rfl
      rw [hval, Res.add_S, Res.add_E]
      push_cast
      calc |(r1.S : ℚ) + r2.S - ((if cost t p = 0 then 0 else exVisit L t z rest S Λ1 (s.wt * cost t p)) +
            exVisit L t z rest (insert p S) Λ1 s.wt)|
          = |((r1.S : ℚ) - (if cost t p = 0 then 0 else exVisit L t z rest S Λ1 (s.wt * cost t p))) +
            ((r2.S : ℚ) - exVisit L t z rest (insert p S) Λ1 s.wt)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
        _ ≤ _ := add_le_add IH1 IH2

end MolProof
