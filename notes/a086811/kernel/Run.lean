import Start
/-!
# A whole run: the computed sum approximates `2^F / 2^{Σ sh} · V_z`
-/
open Finset MolRed MolCert MolDfs

namespace MolProof

open PowerSeries

def M0of (L : ℕ) : ℕ := match filterLe L oddPrimes3076 with
  | [] => 0
  | p :: _ => Nat.div L p

theorem setup_s0 (n t W F : ℕ) (z : Bool) :
    (setup n t W F z).2.2 = ⟨(mkCtx (n / t) t W).binom (Nat.add (mkCtx (n / t) t W).BIAS (Nat.shiftLeft 1 F)) 1 z,
      Nat.shiftLeft 2 F, 0, [(1, true)],
      (PG.binom ⟨Nat.add (Nat.mul 32768 (onesG (Nat.add (M0of (n / t)) 1))) 1, Nat.add (M0of (n / t)) 1⟩ 1 (!z) true).1,
      1, (PG.binom ⟨Nat.add (Nat.mul 32768 (onesG (Nat.add (M0of (n / t)) 1))) 1,
        Nat.add (M0of (n / t)) 1⟩ 1 (!z) true).2⟩ := rfl

theorem setup_c (n t W F : ℕ) (z : Bool) : (setup n t W F z).1 = mkCtx (n / t) t W := rfl

theorem run_approx (n t W F : ℕ) (z : Bool) (hW : 16 ≤ W) (hF : F + 1 < W) (hL : n / t < 4096)
    (hlv : LvOK (n / t) W 0 (setup n t W F z).2.1)
    (hP : ∀ r ∈ allPrimes (setup n t W F z).2.1, r.Prime) (hnd : (allPrimes (setup n t W F z).2.1).Nodup)
    (hneed : needOf (setup n t W F z).2.1 ≤ M0of (n / t) + 1)
    (hok : (runAll n t W F z).ok = true) :
    |((runAll n t W F z).S : ℚ) - exVisit (n / t) t z (setup n t W F z).2.1 ∅ (C (2 ^ F : ℚ)) 1|
      ≤ (runAll n t W F z).E := by
  have hrun : runAll n t W F z = visit (mkCtx (n / t) t W) z (setup n t W F z).2.1 (setup n t W F z).2.2 := rfl
  rw [hrun] at hok ⊢
  have hok0 := visit_ok _ z _ _ hok
  rw [setup_s0] at hok0
  obtain ⟨_, hG, hGl⟩ := Good_binom _ 1 (!z) true 1 (fun _ => g_start_good _ (Nat.succ_pos _)) hok0
  rw [one_mul, ← Tz_empty] at hG
  have := visit_approx (t := t) hW hL z (setup n t W F z).2.1 0 ∅ (C (2 ^ F : ℚ)) (setup n t W F z).2.2 hlv
    (by simp) hP hnd (by simp) ?_ hok
  · rw [setup_s0] at this ⊢; simpa using this
  rw [setup_s0]
  obtain ⟨α, hA, hE⟩ := init_a (t := t) hW hF hL z
  refine ⟨⟨α, hA, hE⟩, hG, ?_, terms_start _ _⟩
  rw [hGl]; exact hneed

/-- the run in terms of `V_z` -/
theorem exVisit_Vz (n t : ℕ) (z : Bool) (F : ℕ) (lvs : List Level)
    (hP : ∀ r ∈ allPrimes lvs, r.Prime) (hnd : (allPrimes lvs).Nodup) (hwf : WFl (n / t) lvs)
    (hA : (allPrimes lvs).toFinset = Aset n (n / t)) :
    exVisit (n / t) t z lvs ∅ (C (2 ^ F : ℚ)) 1 = 2 ^ F / 2 ^ allSh lvs * Vz n t (n / t) z := by
  rw [exVisit_eq _ t z lvs ∅ _ 1 (by simp) hP hnd (by simp) hwf, hA]
  unfold Tgt Vz
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun U _ => ?_
  rw [empty_union, coeff_C_mul]
  ring

end MolProof
