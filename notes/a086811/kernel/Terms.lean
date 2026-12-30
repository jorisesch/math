import Step
/-!
# The term list and the include step

The kernel keeps the list of pairs `(∏ U, |U| even)` over subsets `U` of the included primes.
Including a branch prime `p` multiplies by `T_S^{∓}(y^p)`, a product of binomials over this list.
-/
open Finset MolRed MolCert MolDfs

namespace MolProof

open PowerSeries

theorem prod_inv_ps {ι : Type*} (s : Finset ι) (f : ι → PowerSeries ℚ) :
    (∏ i ∈ s, f i)⁻¹ = ∏ i ∈ s, (f i)⁻¹ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [prod_insert ha, prod_insert ha, PowerSeries.mul_inv_rev, ih, mul_comm]

theorem coe_bin (d : ℕ) : ((bin ℚ d : Polynomial ℚ) : PowerSeries ℚ) = 1 - X ^ d := by
  simp [bin]

theorem Tz_prod (S : Finset ℕ) (w : Bool) :
    Tz S w = ∏ U ∈ S.powerset, bp (pr U) (Bool.xor w (!decide (Even U.card))) := by
  rw [← prod_filter_mul_prod_filter_not S.powerset (fun U => Even U.card)]
  have hP : ((Pos ℚ S : Polynomial ℚ) : PowerSeries ℚ) =
      ∏ U ∈ S.powerset.filter (fun U => Even U.card), (1 - X ^ pr U) := by
    rw [Pos, ← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]; simp [coe_bin]
  have hN : ((MolRed.Neg ℚ S : Polynomial ℚ) : PowerSeries ℚ) =
      ∏ U ∈ S.powerset.filter (fun U => ¬ Even U.card), (1 - X ^ pr U) := by
    rw [MolRed.Neg, ← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]; simp [coe_bin]
  cases w
  · simp only [Tz, Bool.false_eq_true, if_false, hP, hN, prod_inv_ps]
    rw [mul_comm]
    congr 1
    · refine prod_congr rfl fun U hU => ?_
      have := (mem_filter.1 hU).2
      simp [bp, this]
    · refine prod_congr rfl fun U hU => ?_
      have := (mem_filter.1 hU).2
      simp [bp, this]
  · simp only [Tz, if_true, hP, hN, prod_inv_ps]
    congr 1
    · refine prod_congr rfl fun U hU => ?_
      have := (mem_filter.1 hU).2
      simp [bp, this]
    · refine prod_congr rfl fun U hU => ?_
      have := (mem_filter.1 hU).2
      simp [bp, this]

theorem ex_bp {p : ℕ} (hp : 0 < p) {k : ℕ} (hk : 0 < k) (e : Bool) : ex p (bp k e) = bp (p * k) e := by
  have h1 : ex p (1 - X ^ k) = 1 - X ^ (p * k) := by
    rw [ex_eq hp.ne', map_sub, map_one, map_pow, PowerSeries.expand_X, ← pow_mul]
  cases e
  · simp only [bp, Bool.false_eq_true, if_false]
    rw [ex_eq hp.ne', expand_inv _ _ _ (by simp [map_sub, hk.ne']), ← ex_eq hp.ne', h1]
  · simp only [bp, if_true]; exact h1

theorem bp_cong_one {k m : ℕ} (hk : 0 < k) (hm : m ≤ k) (e : Bool) : Cong m (bp k e) 1 := by
  have hd : (X : PowerSeries ℚ) ^ m ∣ X ^ k := pow_dvd_pow _ hm
  cases e
  · simp only [bp, Bool.false_eq_true, if_false, Cong]
    have hc : constantCoeff (1 - X ^ k : PowerSeries ℚ) ≠ 0 := by simp [map_sub, hk.ne']
    have h1 : (1 - X ^ k) * (1 - X ^ k : PowerSeries ℚ)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ hc
    have : (1 - X ^ k : PowerSeries ℚ)⁻¹ - 1 = X ^ k * (1 - X ^ k)⁻¹ := by
      linear_combination h1
    rw [this]; exact dvd_mul_of_dvd_left hd _
  · simp only [bp, if_true, Cong]
    rw [show (1 - X ^ k : PowerSeries ℚ) - 1 = -X ^ k by ring]; exact (dvd_neg).2 hd

theorem Cong_prod {ι : Type*} {m : ℕ} (s : Finset ι) {f g : ι → PowerSeries ℚ}
    (h : ∀ i ∈ s, Cong m (f i) (g i)) : Cong m (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Cong.refl _ _
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact (h a (mem_insert_self a s)).mul (ih fun i hi => h i (mem_insert_of_mem hi))

/-! ## The term list -/

theorem ble_dec (a b : ℕ) : Nat.ble a b = decide (a ≤ b) := by
  rw [Bool.eq_iff_iff, Nat.ble_eq]; simp

def tau (U : Finset ℕ) : ℕ × Bool := (pr U, decide (Even U.card))

theorem keep_map (L p : ℕ) : ∀ Us : List (Finset ℕ),
    keep L p (Us.map tau) = (Us.filter fun U => decide (pr U * p ≤ L)).map tau
  | [] => rfl
  | U :: Us => by
    simp only [List.map_cons, keep, List.filter_cons]
    have e : Nat.ble (Nat.mul (tau U).1 p) L = decide (pr U * p ≤ L) := by
      show Nat.ble (pr U * p) L = _; exact ble_dec _ _
    rw [e]
    by_cases h : pr U * p ≤ L
    · simp [h, keep_map L p Us]
    · simp [h, keep_map L p Us]

theorem mkNew_map (L p : ℕ) : ∀ Us : List (Finset ℕ),
    mkNew L p (Us.map tau) = (Us.filter fun U => decide (pr U * p ≤ L)).map
      (fun U => (p * pr U, !decide (Even U.card)))
  | [] => rfl
  | U :: Us => by
    simp only [List.map_cons, mkNew, List.filter_cons]
    have e : Nat.ble (Nat.mul p (tau U).1) L = decide (pr U * p ≤ L) := by
      show Nat.ble (p * pr U) L = _; rw [mul_comm]; exact ble_dec _ _
    rw [e]
    by_cases h : pr U * p ≤ L
    · simp [h, mkNew_map L p Us, tau]
    · simp [h, mkNew_map L p Us]

/-- the binomials of the include step multiply to `T_S^w(y^p)` modulo `y^{L+1}` -/
theorem newProd {S : Finset ℕ} (hS : ∀ r ∈ S, r.Prime) {p : ℕ} (hp : p.Prime) (w : Bool) {L : ℕ}
    {Us : List (Finset ℕ)} (hnd : Us.Nodup) (hsub : ∀ U ∈ Us, U ⊆ S)
    (hall : ∀ U ⊆ S, pr U * p ≤ L → U ∈ Us) :
    Cong (L + 1) ((mkNew L p (Us.map tau)).map fun e => bp e.1 (Bool.xor w e.2)).prod
      (ex p (Tz S w)) := by
  classical
  rw [mkNew_map, List.map_map]
  have hnd' : (Us.filter fun U => decide (pr U * p ≤ L)).Nodup := hnd.filter _
  rw [← List.prod_toFinset _ hnd']
  have hset : (Us.filter fun U => decide (pr U * p ≤ L)).toFinset =
      S.powerset.filter fun U => pr U * p ≤ L := by
    ext U
    simp only [List.mem_toFinset, List.mem_filter, mem_filter, mem_powerset, decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨hsub U h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨hall U h1 h2, h2⟩
  rw [hset, Tz_prod, ex_eq hp.ne_zero, map_prod]
  simp only [← ex_eq hp.ne_zero]
  have hpr : ∀ U ∈ S.powerset, 0 < pr U := fun U hU =>
    pr_pos fun r hr => hS r (mem_powerset.1 hU hr)
  rw [prod_congr rfl fun U hU => ex_bp hp.pos (hpr U hU) _]
  rw [← prod_filter_mul_prod_filter_not S.powerset (fun U => pr U * p ≤ L)]
  have h1 : Cong (L + 1) (∏ U ∈ S.powerset.filter (fun U => ¬ pr U * p ≤ L),
      bp (p * pr U) (Bool.xor w (!decide (Even U.card)))) 1 := by
    have := Cong_prod (m := L + 1) (S.powerset.filter (fun U => ¬ pr U * p ≤ L))
      (f := fun U => bp (p * pr U) (Bool.xor w (!decide (Even U.card)))) (g := fun _ => 1)
      (fun U hU => bp_cong_one (Nat.mul_pos hp.pos (hpr U (mem_filter.1 hU).1))
        (by have := (mem_filter.1 hU).2; rw [mul_comm]; omega) _)
    simpa using this
  have := (Cong.refl (L + 1) (∏ U ∈ S.powerset.filter (fun U => pr U * p ≤ L),
      bp (p * pr U) (Bool.xor w (!decide (Even U.card))))).mul h1
  rw [mul_one] at this
  exact this.symm

theorem coeff_int_eq {f g : PowerSeries ℤ} {m : ℕ}
    (h : Cong m (PowerSeries.map (Int.castRingHom ℚ) f) (PowerSeries.map (Int.castRingHom ℚ) g))
    {i : ℕ} (hi : i < m) : coeff i f = coeff i g := by
  have := h.coeff hi
  simp only [PowerSeries.coeff_map, eq_intCast] at this
  exact_mod_cast this

theorem mkNew_pos {S : Finset ℕ} (hS : ∀ r ∈ S, r.Prime) {p : ℕ} (hp : p.Prime) {L : ℕ}
    {Us : List (Finset ℕ)} (hsub : ∀ U ∈ Us, U ⊆ S) : ∀ e ∈ mkNew L p (Us.map tau), 0 < e.1 := by
  rw [mkNew_map]
  intro e he
  obtain ⟨U, hU, rfl⟩ := List.mem_map.1 he
  exact Nat.mul_pos hp.pos (pr_pos fun r hr => hS r (hsub U (List.mem_filter.1 hU).1 hr))

theorem l1_le {g : PG} {γ : ℕ → ℤ} (hb : ∀ i < g.len, -(2 ^ 14 : ℤ) ≤ γ i ∧ γ i < 2 ^ 14) :
    ∑ i ∈ range g.len, (γ i).natAbs ≤ g.len * 2 ^ 14 := by
  have := sum_le_sum (s := range g.len) (f := fun i => (γ i).natAbs) (g := fun _ => 2 ^ 14)
    (fun i hi => by have := hb i (mem_range.1 hi); omega)
  simpa using this

/-- **The include step** on the packed coefficients: exact digits, error `E · ‖G‖₁` -/
theorem include_a {L t W N p E : ℕ} {α : ℕ → ℤ} {Y : PowerSeries ℚ} {G : PG} {S : Finset ℕ}
    (hW : 16 ≤ W) (hL : L < 4096) (hS : ∀ r ∈ S, r.Prime) (hp : p.Prime) (z : Bool)
    {Us : List (Finset ℕ)} (hnd : Us.Nodup) (hsub : ∀ U ∈ Us, U ⊆ S)
    (hall : ∀ U ⊆ S, pr U * p ≤ L → U ∈ Us)
    (hA : ARep L W N α) (hE : ∀ i < L + 1, |(α i : ℚ) - coeff i Y| ≤ E)
    (hG : Good G (Tz S (!z))) (hlen : (G.take (L / p + 1)).len = L / p + 1)
    (hfit : (mkCtx L t W).fits N (G.take (L / p + 1)).l1 = true) :
    ∃ α', ARep L W (steps (mkCtx L t W) z (mkNew L p (Us.map tau)) N) α' ∧
      ∀ i < L + 1, |(α' i : ℚ) - coeff i (Y * ex p (Tz S (!z)))| ≤ (E * (G.take (L / p + 1)).l1 : ℕ) := by
  have hW0 : 0 < W := by omega
  set m1 := L / p + 1 with hm1
  set g := G.take m1 with hgdef
  obtain ⟨γ, hrep, hb, hco⟩ := (Good_take hG m1).1
  rw [← hgdef] at hrep hb hco
  have hm4 : g.len ≤ 4096 := by
    rw [hlen]; have := Nat.div_le_self L p; omega
  have hl1 := l1_spec hrep hb hm4
  rw [hlen] at hb hco hl1
  have hγ0 : γ 0 = 1 := by
    have := hco 0 (Nat.succ_pos _)
    rw [show coeff 0 (Tz S (!z)) = constantCoeff (Tz S (!z)) from coeff_zero_eq_constantCoeff_apply _,
      Tz_cc hS] at this
    exact_mod_cast this
  set new := mkNew L p (Us.map tau) with hnew
  have hpos := mkNew_pos (L := L) hS hp hsub
  set P := (new.map fun e => Pz e.1 (!(Bool.xor z e.2))).prod with hP
  have hrep2 := steps_rep (t := t) hW0 (by omega) z new N (PowerSeries.mk α) hpos (hA.rep hW0)
  rw [← hP] at hrep2
  have hmapP : PowerSeries.map (Int.castRingHom ℚ) P = (new.map fun e => bp e.1 (Bool.xor (!z) e.2)).prod := by
    rw [hP, map_list_prod, List.map_map]
    congr 1
    refine List.map_congr_left fun e he => ?_
    simp only [Function.comp]
    rw [map_Pz (hpos e he)]
    congr 1; cases z <;> cases e.2 <;> rfl
  have hc1 : Cong (L + 1) (PowerSeries.map (Int.castRingHom ℚ) P)
      (spr p m1 fun j => ((γ j : ℤ) : ℚ)) := by
    rw [hmapP]
    refine (newProd hS hp (!z) hnd hsub hall).trans ((spr_cong_ex0 hp.pos L _).trans ?_)
    refine Cong.of_coeff fun i _ => congrArg (coeff i) (sum_congr rfl fun j hj => ?_)
    simp only [hco j (mem_range.1 hj)]
  have hc2 : Cong (L + 1) (PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.mk α * P))
      (PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.mk α * spr p m1 γ)) := by
    rw [map_mul, map_mul, map_spr]; exact (Cong.refl _ _).mul hc1
  have heq : ∀ i < L + 1, coeff i (PowerSeries.mk α * P) = coeff i (PowerSeries.mk α * spr p m1 γ) :=
    fun i hi => coeff_int_eq hc2 hi
  have hg64 : g.l1 ≤ 2 ^ 64 := by
    have := l1_le (g := g) (γ := γ) (by rw [hlen]; exact hb); rw [hl1]; rw [hlen] at this; omega
  obtain ⟨r, e, hre, hge, hαr⟩ := fits_spec hW0 hA hg64 hfit
  have hbd : ∀ i < L + 1, -(2 ^ (W - 1) : ℤ) ≤ coeff i (PowerSeries.mk α * P) ∧
      coeff i (PowerSeries.mk α * P) < 2 ^ (W - 1) := by
    intro i hi
    rw [heq i hi, ← hre]
    refine spr_bound α p m1 γ i r e (Nat.succ_pos _) (by rw [hγ0]; norm_num)
      (fun k hk => hαr k (by omega)) ?_
    have : ∑ j ∈ range m1, |γ j| = ((∑ j ∈ range m1, (γ j).natAbs : ℕ) : ℤ) := by
      push_cast; simp [Int.natCast_natAbs]
    rw [this, ← hl1]; exact_mod_cast hge
  refine ⟨_, rep_digits hW0 hrep2 hbd, fun i hi => ?_⟩
  have hcs : Cong (L + 1) (ex p (Tz S (!z))) (spr p m1 fun j => ((γ j : ℤ) : ℚ)) :=
    (spr_cong_ex0 hp.pos L _).trans (Cong.of_coeff fun i _ =>
      congrArg (coeff i) (sum_congr rfl fun j hj => by simp only [hco j (mem_range.1 hj)]))
  have hYc : coeff i (Y * ex p (Tz S (!z))) = coeff i (Y * spr p m1 fun j => ((γ j : ℤ) : ℚ)) :=
    coeff_congr_mul (hcs.mono (by omega))
  have hαc : ((coeff i (PowerSeries.mk α * P) : ℤ) : ℚ) =
      coeff i (PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.mk α) * spr p m1 fun j => ((γ j : ℤ) : ℚ)) := by
    rw [heq i hi, ← map_spr, ← map_mul, PowerSeries.coeff_map]; rfl
  rw [hYc, hαc]
  refine (spr_err α Y p m1 _ i E fun k hk => hE k (by omega)).trans (le_of_eq ?_)
  rw [hl1]; push_cast
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [Nat.cast_natAbs]; push_cast; rfl

/-! ## The term-list invariant -/

def TermsOK (L : ℕ) (S : Finset ℕ) (m : ℕ) (terms : List (ℕ × Bool)) : Prop :=
  ∃ Us : List (Finset ℕ), terms = Us.map tau ∧ Us.Nodup ∧ (∀ U ∈ Us, U ⊆ S) ∧
    ∀ U ⊆ S, pr U * m ≤ L → U ∈ Us

theorem TermsOK.excl {L m p : ℕ} {S : Finset ℕ} {terms : List (ℕ × Bool)} (h : TermsOK L S m terms)
    (hmp : m ≤ p) : TermsOK L S p (keep L p terms) := by
  obtain ⟨Us, rfl, hnd, hsub, hall⟩ := h
  refine ⟨_, keep_map L p Us, hnd.filter _, fun U hU => hsub U (List.mem_filter.1 hU).1,
    fun U hU hle => List.mem_filter.2 ⟨hall U hU ?_, by simpa using hle⟩⟩
  exact le_trans (Nat.mul_le_mul_left _ hmp) hle

theorem TermsOK.incl {L m p : ℕ} {S : Finset ℕ} {terms : List (ℕ × Bool)} (h : TermsOK L S m terms)
    (hmp : m ≤ p) (hpS : p ∉ S) : TermsOK L (insert p S) p (keep L p (terms ++ mkNew L p terms)) := by
  classical
  obtain ⟨Us, rfl, hnd, hsub, hall⟩ := h
  have hpU : ∀ U ∈ Us, p ∉ U := fun U hU h => hpS (hsub U hU h)
  set Fs := Us.filter fun U => decide (pr U * p ≤ L) with hFs
  have hnew : mkNew L p (Us.map tau) = (Fs.map (insert p)).map tau := by
    rw [mkNew_map, List.map_map]
    refine List.map_congr_left fun U hU => ?_
    have := hpU U (List.mem_filter.1 hU).1
    simp only [Function.comp, tau, pr_insert this, card_insert_of_notMem this, Nat.even_add_one]
    simp [← Nat.not_even_iff_odd]
  rw [hnew, ← List.map_append, keep_map]
  refine ⟨_, rfl, ?_, ?_, ?_⟩
  · refine List.Nodup.filter _ (List.nodup_append.2 ⟨hnd, ?_, ?_⟩)
    · refine List.Nodup.map_on (fun U hU V hV he => ?_) (hnd.filter _)
      have h1 := hpU U (List.mem_filter.1 hU).1
      have h2 := hpU V (List.mem_filter.1 hV).1
      rw [← erase_insert h1, he, erase_insert h2]
    · intro U hU V hV he
      obtain ⟨V0, _, rfl⟩ := List.mem_map.1 hV
      exact hpU U hU (he ▸ mem_insert_self p V0)
  · intro U hU
    rcases List.mem_append.1 (List.mem_filter.1 hU).1 with h | h
    · exact (hsub U h).trans (subset_insert p S)
    · obtain ⟨V0, hV0, rfl⟩ := List.mem_map.1 h
      exact insert_subset_insert p (hsub V0 (List.mem_filter.1 hV0).1)
  · intro U hU hle
    refine List.mem_filter.2 ⟨?_, by simpa using hle⟩
    by_cases hp : p ∈ U
    · have hU0 : U.erase p ⊆ S := by
        intro x hx
        have := hU (mem_of_mem_erase hx)
        rcases mem_insert.1 this with rfl | h
        · exact absurd hx (notMem_erase x U)
        · exact h
      have hpr : pr U = p * pr (U.erase p) := by
        rw [← pr_insert (notMem_erase p U), insert_erase hp]
      have hle0 : pr (U.erase p) * p ≤ L := by
        have : pr (U.erase p) * p ≤ pr U * p := by
          rw [hpr]
          rcases Nat.eq_zero_or_pos p with h0 | hpos
          · simp [h0]
          · nlinarith [Nat.zero_le (pr (U.erase p))]
        exact le_trans this hle
      refine List.mem_append.2 (Or.inr (List.mem_map.2 ⟨U.erase p, ?_, insert_erase hp⟩))
      exact List.mem_filter.2 ⟨hall _ hU0 (le_trans (Nat.mul_le_mul_left _ hmp) hle0), by simpa using hle0⟩
    · have hU0 : U ⊆ S := fun x hx => by
        rcases mem_insert.1 (hU hx) with rfl | h
        · exact absurd hx hp
        · exact h
      exact List.mem_append.2 (Or.inl (hall U hU0 (le_trans (Nat.mul_le_mul_left _ hmp) hle)))

theorem gprod_eq (z : Bool) : ∀ ts : List (ℕ × Bool),
    gprod z ts = (ts.map fun e => bp e.1 (Bool.xor z e.2)).prod
  | [] => rfl
  | (m, mu) :: rest => by rw [gprod, gprod_eq z rest]; rfl

/-- **The include step** on `G`: it becomes `T_{S ∪ p}^{-z}` -/
theorem include_G {L m p nd : ℕ} {S : Finset ℕ} {terms : List (ℕ × Bool)} {G : PG} (z : Bool)
    (hS : ∀ r ∈ S, r.Prime) (hp : p.Prime) (hpS : p ∉ S) (hT : TermsOK L S m terms) (hmp : m ≤ p)
    (hnd : nd ≤ L + 1) (hG : Good G (Tz S (!z)))
    (hok : (gsteps z (mkNew L p terms) (G.take nd) true).2 = true) :
    Good (gsteps z (mkNew L p terms) (G.take nd) true).1 (Tz (insert p S) (!z)) ∧
      (gsteps z (mkNew L p terms) (G.take nd) true).1.len = min G.len nd := by
  obtain ⟨_, h2, h3⟩ := Good_gsteps z _ (G.take nd) true (Tz S (!z)) (fun _ => (Good_take hG nd).1) hok
  refine ⟨h2.congr ?_, by rw [h3, (Good_take hG nd).2]⟩
  obtain ⟨Us, rfl, hnd', hsub, hall⟩ := hT
  rw [gprod_eq, Tz_insert hS hp hpS, Bool.not_not, ← ex_eq hp.ne_zero]
  have := newProd hS hp z hnd' hsub (fun U hU hle => hall U hU (le_trans (Nat.mul_le_mul_left _ hmp) hle))
  refine ((Cong.refl _ _).mul this).mono ?_
  rw [h3, (Good_take hG nd).2]; omega

end MolProof
