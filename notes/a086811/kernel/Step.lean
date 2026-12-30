import PG
import Dfs
/-!
# One step of the walk: packed coefficients, exactness and error

`ARep N α`: the packed number `N` holds the integers `α 0, …, α L` (biased, in range).
-/
open Finset MolRed MolCert MolDfs

namespace MolProof

section arep

open PowerSeries

variable {L t W : ℕ}

def ARep (L W N : ℕ) (α : ℕ → ℤ) : Prop :=
  N = ofDig (2 ^ W) (bdig (2 ^ (W - 1)) α) (L + 1) ∧
    ∀ i < L + 1, -(2 ^ (W - 1) : ℤ) ≤ α i ∧ α i < 2 ^ (W - 1)

theorem bdig_lt_W {W : ℕ} (hW : 0 < W) {α : ℕ → ℤ} {i : ℕ}
    (h : -(2 ^ (W - 1) : ℤ) ≤ α i ∧ α i < 2 ^ (W - 1)) : bdig (2 ^ (W - 1)) α i < 2 ^ W := by
  obtain ⟨h1, h2⟩ := h
  unfold bdig
  have hB : ((2 ^ W : ℕ) : ℤ) = 2 * 2 ^ (W - 1) := by
    push_cast; rw [← pow_succ']; congr 1; omega
  rw [← Int.ofNat_lt, Int.toNat_of_nonneg (by push_cast; linarith), hB]; push_cast; linarith

theorem ARep.rep {N : ℕ} {α : ℕ → ℤ} (hW : 0 < W) (h : ARep L W N α) :
    Rep L t W N (PowerSeries.mk α) := by
  obtain ⟨hN, hr⟩ := h
  refine ⟨?_, ?_⟩
  · rw [hN]; exact ofDig_lt fun i hi => bdig_lt_W hW (hr i hi)
  · rw [ev_eq_sum, mkCtx_BIAS L t W hW]
    have e1 := ofDig_bdig (B := 2 ^ W) (n := L + 1) (fun i hi => (hr i hi).1)
    have e2 : (N : ZMod ((2 ^ W) ^ (L + 1))) = ((N : ℤ) : ZMod _) := by simp
    rw [e2, hN, e1]
    unfold bias sval
    push_cast
    simp [coeff_mk]

theorem rep_digits {N : ℕ} {f : PowerSeries ℤ} (hW : 0 < W) (h : Rep L t W N f)
    (hb : ∀ i < L + 1, -(2 ^ (W - 1) : ℤ) ≤ coeff i f ∧ coeff i f < 2 ^ (W - 1)) :
    ARep L W N (fun i => coeff i f) := by
  obtain ⟨hN, hc⟩ := h
  refine ⟨(digits_of_modEq hW hb hN ?_).1, hb⟩
  rw [ev_eq_sum, mkCtx_BIAS L t W hW] at hc
  rw [← ZMod.intCast_eq_intCast_iff]
  have e2 : ((N : ℤ) : ZMod ((2 ^ W) ^ (L + 1))) = (N : ZMod _) := by simp
  rw [e2, hc]
  unfold bias sval ofDig
  push_cast
  rfl

/-! ## Binomial steps on series -/

noncomputable def geom (m : ℕ) : PowerSeries ℤ := PowerSeries.mk fun i => if m ∣ i then 1 else 0

theorem geom_mul {m : ℕ} (hm : 0 < m) : geom m * (1 - X ^ m) = 1 := by
  ext i
  rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow', coeff_one]
  simp only [geom, coeff_mk]
  by_cases hi : i = 0
  · subst hi; simp; omega
  · rw [if_neg hi]
    by_cases hmi : m ≤ i
    · rw [if_pos hmi]
      have : m ∣ i ↔ m ∣ i - m := by
        constructor
        · intro h; exact Nat.dvd_sub h (dvd_refl m)
        · intro h; have := Nat.dvd_add h (dvd_refl m); rwa [Nat.sub_add_cancel hmi] at this
      by_cases h : m ∣ i
      · rw [if_pos h, if_pos (this.1 h)]; simp
      · rw [if_neg h, if_neg (fun h' => h (this.2 h'))]; simp
    · rw [if_neg hmi, if_neg (fun h => hmi (Nat.le_of_dvd (by omega) h))]; simp

noncomputable def Pz (m : ℕ) (b : Bool) : PowerSeries ℤ := if b then 1 - X ^ m else geom m

theorem ev_Pz {m : ℕ} (hm : 0 < m) (b : Bool) :
    ev (2 ^ W) (L + 1) (Pz m b) =
      ((if b then U L W m hm else (U L W m hm)⁻¹ : (ZMod ((2 ^ W) ^ (L + 1)))ˣ) : ZMod _) := by
  have h1 : ev (2 ^ W) (L + 1) (1 - X ^ m) = (U L W m hm : ZMod _) := by
    rw [ev_sub, ev_one, ev_X_pow, U_val]
  cases b
  · simp only [Pz, Bool.false_eq_true, if_false]
    have h2 : ev (2 ^ W) (L + 1) (geom m) * (U L W m hm : ZMod _) = 1 := by
      rw [← h1, ← ev_mul, geom_mul hm, ev_one]
    rw [← mul_one (ev _ _ (geom m)), ← Units.mul_inv (U L W m hm), ← mul_assoc, h2, one_mul]
  · simp only [Pz, if_true]; exact h1

theorem binom_rep {N m : ℕ} {f : PowerSeries ℤ} (hW : 0 < W) (hm : 0 < m) (hL : L < 2 ^ 14) (b : Bool)
    (h : Rep L t W N f) : Rep L t W ((mkCtx L t W).binom N m b) (f * Pz m b) := by
  have := binom_repE (t := t) hW hm hL b h
  unfold Rep; rw [ev_mul, ev_Pz hm]; exact this

theorem steps_rep (hW : 0 < W) (hL : L < 2 ^ 14) (z : Bool) : ∀ (ts : List (ℕ × Bool)) (N : ℕ)
    (f : PowerSeries ℤ), (∀ e ∈ ts, 0 < e.1) → Rep L t W N f →
    Rep L t W (steps (mkCtx L t W) z ts N) (f * (ts.map fun e => Pz e.1 (!(Bool.xor z e.2))).prod) := by
  intro ts
  induction ts with
  | nil => intro N f _ h; simpa [steps] using h
  | cons e rest ih =>
    intro N f hts h
    obtain ⟨m, mu⟩ := e
    simp only [steps, List.map_cons, List.prod_cons]
    rw [← mul_assoc]
    exact ih _ _ (fun e he => hts e (List.mem_cons_of_mem _ he))
      (binom_rep hW (hts _ List.mem_cons_self) hL _ h)

theorem map_Pz {m : ℕ} (hm : 0 < m) (b : Bool) :
    PowerSeries.map (Int.castRingHom ℚ) (Pz m b) = bp m b := by
  cases b
  · simp only [Pz, bp, Bool.false_eq_true, if_false]
    have hc : constantCoeff (1 - X ^ m : PowerSeries ℚ) ≠ 0 := by
      simp [map_sub, hm.ne']
    rw [PowerSeries.eq_inv_iff_mul_eq_one hc]
    have := congrArg (PowerSeries.map (Int.castRingHom ℚ)) (geom_mul hm)
    simpa using this
  · simp [Pz, bp]

/-! ## Sparse multipliers `∑_{j<m} c_j y^{qj}` -/

noncomputable def spr {R : Type*} [CommRing R] (q m : ℕ) (c : ℕ → R) : PowerSeries R :=
  ∑ j ∈ range m, C (c j) * X ^ (q * j)

theorem coeff_mul_spr {R : Type*} [CommRing R] (A : PowerSeries R) (q m : ℕ) (c : ℕ → R) (i : ℕ) :
    coeff i (A * spr q m c) = ∑ j ∈ range m, if q * j ≤ i then c j * coeff (i - q * j) A else 0 := by
  unfold spr
  rw [mul_sum, map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, mul_comm A, mul_assoc, coeff_C_mul, coeff_mul_X_pow']
  split_ifs <;> simp

theorem map_spr (q m : ℕ) (c : ℕ → ℤ) :
    PowerSeries.map (Int.castRingHom ℚ) (spr q m c) = spr q m fun j => (c j : ℚ) := by
  simp [spr, map_sum]

theorem ev_spr (q m : ℕ) (c : ℕ → ℤ) :
    ev (2 ^ W) (L + 1) (spr q m c) =
      ∑ j ∈ range m, ((c j : ℤ) : ZMod ((2 ^ W) ^ (L + 1))) * ((2 ^ W : ℕ) : ZMod _) ^ (q * j) := by
  unfold spr
  induction m with
  | zero => simp [ev]
  | succ m ih => rw [sum_range_succ, ev_add, ih, sum_range_succ, ev_mul, ev_C, ev_X_pow]

theorem spr_cong_ex {q : ℕ} (hq : 0 < q) (L : ℕ) (F : PowerSeries ℚ) (k : ℚ) :
    Cong (L + 1) (C k + ex q F) (spr q (L / q + 1) fun j => coeff j F + if j = 0 then k else 0) := by
  refine Cong.of_coeff fun i hi => ?_
  rw [map_add, coeff_C, ex_eq hq.ne', PowerSeries.coeff_expand]
  rw [show coeff i (spr q (L / q + 1) fun j => coeff j F + if j = 0 then k else 0)
      = coeff i (1 * spr q (L / q + 1) fun j => coeff j F + if j = 0 then k else 0) by rw [one_mul],
    coeff_mul_spr]
  simp only [coeff_one]
  have hterm : ∀ j ∈ range (L / q + 1), (if q * j ≤ i then (coeff j F + if j = 0 then k else 0) *
      (if i - q * j = 0 then (1 : ℚ) else 0) else 0) =
      if i = q * j then coeff j F + (if j = 0 then k else 0) else 0 := by
    intro j _
    by_cases h : i = q * j
    · subst h; simp
    · rw [if_neg h]; split_ifs <;> first | rfl | omega | simp
  rw [sum_congr rfl hterm]
  by_cases hd : q ∣ i
  · obtain ⟨j0, rfl⟩ := hd
    have hj0 : j0 ∈ range (L / q + 1) := by
      rw [mem_range]
      have : q * j0 ≤ L := by omega
      have := (Nat.le_div_iff_mul_le hq).2 (by linarith [mul_comm q j0] : j0 * q ≤ L)
      omega
    rw [sum_eq_single j0 (fun j _ hj => if_neg (fun h => hj (Nat.eq_of_mul_eq_mul_left hq h).symm))
      (fun h => absurd hj0 h), if_pos rfl, if_pos (dvd_mul_right q j0),
      Nat.mul_div_cancel_left _ hq]
    by_cases h0 : j0 = 0
    · subst h0; simp; ring
    · rw [if_neg h0, if_neg (by positivity)]; ring
  · rw [sum_eq_zero (fun j _ => if_neg (fun h => hd ⟨j, h⟩)), if_neg hd]
    have : i ≠ 0 := fun h => hd (h ▸ dvd_zero q)
    rw [if_neg this]; ring

theorem spr_cong_ex0 {q : ℕ} (hq : 0 < q) (L : ℕ) (F : PowerSeries ℚ) :
    Cong (L + 1) (ex q F) (spr q (L / q + 1) fun j => coeff j F) := by
  have := spr_cong_ex hq L F 0
  simpa using this

/-- the slot bound of a product: `|c_0| > 0` in the first place, `∑ |c_j| ≤ 2^e`, `|α| ≤ 2^r` -/
theorem spr_bound (α : ℕ → ℤ) (q m : ℕ) (c : ℕ → ℤ) (i r e : ℕ) (hm : 0 < m) (hc0 : 0 < c 0)
    (hα : ∀ k ≤ i, -(2 ^ r : ℤ) ≤ α k ∧ α k < 2 ^ r) (hc : ∑ j ∈ range m, |c j| ≤ 2 ^ e) :
    -(2 ^ (r + e) : ℤ) ≤ coeff i (PowerSeries.mk α * spr q m c) ∧
      coeff i (PowerSeries.mk α * spr q m c) < 2 ^ (r + e) := by
  rw [coeff_mul_spr]
  simp only [coeff_mk]
  have hb : ∀ j ∈ range m, |(if q * j ≤ i then c j * α (i - q * j) else 0)| ≤ |c j| * 2 ^ r := by
    intro j _
    split_ifs
    · rw [abs_mul]; apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      have := hα (i - q * j) (by omega); rw [abs_le]; constructor <;> linarith
    · simp
  have hpow : (2 : ℤ) ^ (r + e) = 2 ^ r * 2 ^ e := pow_add _ _ _
  constructor
  · have := (abs_sum_le_sum_abs _ _).trans (sum_le_sum hb)
    rw [← sum_mul] at this
    have h2 : (∑ j ∈ range m, |c j|) * 2 ^ r ≤ 2 ^ e * 2 ^ r :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    have := neg_abs_le (∑ j ∈ range m, if q * j ≤ i then c j * α (i - q * j) else 0)
    linarith
  · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [sum_range_succ'] at hc ⊢
    simp only [mul_zero, Nat.zero_le, if_true, Nat.sub_zero] at hc ⊢
    have h1 := (le_abs_self _).trans ((abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun j (hj : j ∈ range m') => hb (j + 1) (by simp at hj ⊢; omega)))
    rw [← sum_mul] at h1
    have h0 : c 0 * α i < c 0 * 2 ^ r := mul_lt_mul_of_pos_left (hα i le_rfl).2 hc0
    have hc0' : |c 0| = c 0 := abs_of_pos hc0
    rw [hc0'] at hc
    have h2 : (∑ j ∈ range m', |c (j + 1)| + c 0) * 2 ^ r ≤ 2 ^ e * 2 ^ r :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    nlinarith

/-- the error of a product: `|α - Y| ≤ E` gives `|(α - Y) · c| ≤ E ∑ |c_j|` -/
theorem spr_err (α : ℕ → ℤ) (Y : PowerSeries ℚ) (q m : ℕ) (c : ℕ → ℚ) (i : ℕ) (E : ℚ)
    (hα : ∀ k ≤ i, |(α k : ℚ) - coeff k Y| ≤ E) :
    |coeff i (PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.mk α) * spr q m c) - coeff i (Y * spr q m c)|
      ≤ E * ∑ j ∈ range m, |c j| := by
  rw [coeff_mul_spr, coeff_mul_spr, ← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  split_ifs with h
  · rw [← mul_sub, abs_mul, mul_comm]
    simp only [coeff_map, coeff_mk, eq_intCast]
    exact mul_le_mul_of_nonneg_right (hα _ (by omega)) (abs_nonneg _)
  · simp; exact mul_nonneg ((abs_nonneg _).trans (hα 0 (Nat.zero_le _))) (abs_nonneg _)

/-! ## The slot check `fits` -/

theorem clog2_spec (g : ℕ) : ∀ f e, g ≤ 2 ^ (e + f) → g ≤ 2 ^ clog2 g e f := by
  intro f
  induction f with
  | zero => intro e h; simpa [clog2] using h
  | succ f ih =>
    intro e h
    unfold clog2
    by_cases hg : g ≤ 2 ^ e
    · have : Nat.ble g (Nat.shiftLeft 1 e) = true := by
        rw [Nat.ble_eq]; show g ≤ 1 <<< e; rw [Nat.shiftLeft_eq, one_mul]; exact hg
      rw [this]; exact hg
    · have : Nat.ble g (Nat.shiftLeft 1 e) = false := by
        apply Bool.eq_false_iff.2; rw [ne_eq, Nat.ble_eq]; show ¬ g ≤ 1 <<< e
        rw [Nat.shiftLeft_eq, one_mul]; omega
      rw [this]; exact ih _ (by rw [show e + 1 + f = e + (f + 1) by ring]; exact h)

theorem fits_spec {N g : ℕ} {α : ℕ → ℤ} (hW : 0 < W) (hA : ARep L W N α) (hg : g ≤ 2 ^ 64)
    (h : (mkCtx L t W).fits N g = true) :
    ∃ r e, r + e = W - 1 ∧ g ≤ 2 ^ e ∧ ∀ i < L + 1, -(2 ^ r : ℤ) ≤ α i ∧ α i < 2 ^ r := by
  unfold Ctx.fits at h
  simp only [Bool.and_eq_true, mkCtx_W] at h
  obtain ⟨h1, h2⟩ := h
  set e := clog2 g 0 64
  have he : e < W := Nat.blt_eq.mp h1
  refine ⟨W - 1 - e, e, by omega, clog2_spec g 64 0 (by simpa using hg), ?_⟩
  rw [hA.1] at h2
  have := rangeOK_spec (L := L) (t := t) (W := W) (r := W - 1 - e) (by omega)
    (fun i hi => bdig_lt_W hW (hA.2 i hi)) h2
  intro i hi
  obtain ⟨h3, h4⟩ := this i hi
  obtain ⟨h5, h6⟩ := hA.2 i hi
  unfold bdig at h3 h4
  have h0 : (0 : ℤ) ≤ α i + (2 ^ (W - 1) : ℕ) := by push_cast; linarith
  have e1 := Int.toNat_of_nonneg h0
  have hle : 2 ^ (W - 1 - e) ≤ 2 ^ (W - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  constructor
  · have : ((2 ^ (W - 1) - 2 ^ (W - 1 - e) : ℕ) : ℤ) ≤ ((α i + (2 ^ (W - 1) : ℕ)).toNat : ℤ) := by
      exact_mod_cast h3
    rw [e1, Nat.cast_sub hle] at this; push_cast at this; linarith
  · have : ((α i + (2 ^ (W - 1) : ℕ)).toNat : ℤ) < ((2 ^ (W - 1) + 2 ^ (W - 1 - e) : ℕ) : ℤ) := by
      exact_mod_cast h4
    rw [e1] at this; push_cast at this; linarith

theorem ceilShift_ge (x s : ℕ) : (x : ℚ) / 2 ^ s ≤ ceilShift x s := by
  unfold ceilShift
  show (x : ℚ) / 2 ^ s ≤ ((x + (1 <<< s - 1)) >>> s : ℕ)
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, one_mul]
  have hp : 0 < 2 ^ s := by positivity
  have := Nat.lt_div_mul_add (a := x + (2 ^ s - 1)) hp
  rw [div_le_iff₀ (by positivity)]
  have : x ≤ (x + (2 ^ s - 1)) / 2 ^ s * 2 ^ s := by omega
  exact_mod_cast this

theorem floor_err (β : ℤ) (k : ℕ) (y : ℚ) :
    |((β / 2 ^ k : ℤ) : ℚ) - y| ≤ |(β : ℚ) / 2 ^ k - y| + 1 := by
  have hp : (0 : ℤ) < 2 ^ k := by positivity
  have h1 := Int.ediv_mul_le β hp.ne'
  have h2 := Int.lt_ediv_add_one_mul_self β hp
  have hq : (0 : ℚ) < 2 ^ k := by positivity
  have e1 : ((β / 2 ^ k : ℤ) : ℚ) * 2 ^ k ≤ β := by exact_mod_cast h1
  have e2 : (β : ℚ) < (((β / 2 ^ k : ℤ) : ℚ) + 1) * 2 ^ k := by exact_mod_cast h2
  have f1 : ((β / 2 ^ k : ℤ) : ℚ) ≤ β / 2 ^ k := by rw [le_div_iff₀ hq]; exact e1
  have f2 : (β : ℚ) / 2 ^ k < ((β / 2 ^ k : ℤ) : ℚ) + 1 := by rw [div_lt_iff₀ hq]; exact e2
  rw [abs_le]; constructor
  · have := neg_abs_le ((β : ℚ) / 2 ^ k - y); linarith
  · have := le_abs_self ((β : ℚ) / 2 ^ k - y); linarith

theorem cost_eq (t p : ℕ) : (mkCtx L t W).cost p = cost t p := by
  unfold Ctx.cost cost
  show (bif Nat.beq (t % p) 0 then 0 else p) = _
  by_cases h : p ∣ t
  · rw [if_pos h, Nat.mod_eq_zero_of_dvd h]; rfl
  · rw [if_neg h]
    have : t % p ≠ 0 := fun h' => h (Nat.dvd_of_mod_eq_zero h')
    have : Nat.beq (t % p) 0 = false := by
      apply Bool.eq_false_iff.2; rw [ne_eq, Nat.beq_eq]; exact this
    rw [this]; rfl

/-! ## A large prime -/

/-- the multiplier's norm bound the kernel uses -/
def g1Of (G : PG) (k0 m1 : ℕ) : ℕ :=
  let g := G.take m1
  let u0 := Nat.land g.n 65535
  Nat.add (Nat.sub g.l1 (Nat.add (Nat.sub u0 32768) (Nat.sub 32768 u0)))
    (Nat.add (Nat.sub (Nat.add k0 u0) 32768) (Nat.sub 32768 (Nat.add k0 u0)))

theorem large_cons (c : Ctx) (G : PG) (q sh : ℕ) (rest : List (ℕ × ℕ)) (a A E : ℕ) (ok : Bool) (s : St) :
    large c G ((q, sh) :: rest) a A E ok s =
      large c G rest (c.floorshift (c.mulP a q (G.take (Nat.add (Nat.div c.L q) 1)) (c.cost q)
          (Nat.add (Nat.div c.L q) 1)) sh)
        (Nat.add (ceilShift (Nat.mul A (g1Of G (c.cost q) (Nat.add (Nat.div c.L q) 1))) sh) 1)
        (Nat.add (ceilShift (Nat.mul E (g1Of G (c.cost q) (Nat.add (Nat.div c.L q) 1))) sh) 1)
        (and (and ok (Nat.beq (G.take (Nat.add (Nat.div c.L q) 1)).len (Nat.add (Nat.div c.L q) 1)))
          (c.fits a (g1Of G (c.cost q) (Nat.add (Nat.div c.L q) 1)))) s := rfl

/-- first digit of a packed `G` -/
theorem PGRep.digit0 {g : PG} {γ : ℕ → ℤ} (hg : PGRep g γ) (hl : 0 < g.len) :
    Nat.land g.n 65535 = bdig (2 ^ 15) γ 0 := by
  rw [hg.1]
  obtain ⟨l, hl'⟩ : ∃ l, g.len = l + 1 := ⟨g.len - 1, by omega⟩
  rw [hl', ofDig_succ']
  exact land_low16 (bdig_lt16 (hg.2 0 hl))

theorem g1Of_eq {G : PG} {γ : ℕ → ℤ} {m1 k0 : ℕ} (hg : PGRep (G.take m1) γ)
    (hb : ∀ i < (G.take m1).len, -(2 ^ 14 : ℤ) ≤ γ i ∧ γ i < 2 ^ 14) (hlen : (G.take m1).len = m1)
    (hm : 0 < m1) (hm4 : m1 ≤ 4096) (h0 : γ 0 = 1) :
    g1Of G k0 m1 = (∑ i ∈ range m1, (γ i).natAbs) + k0 := by
  unfold g1Of
  simp only
  rw [hg.digit0 (by omega), l1_spec hg hb (by omega), hlen]
  have hd : bdig (2 ^ 15) γ 0 = 32769 := by unfold bdig; rw [h0]; rfl
  rw [hd]
  have : 1 ≤ ∑ i ∈ range m1, (γ i).natAbs := by
    obtain ⟨l, rfl⟩ : ∃ l, m1 = l + 1 := ⟨m1 - 1, by omega⟩
    rw [sum_range_succ']; simp [h0]
  show (∑ i ∈ range m1, (γ i).natAbs) - ((32769 - 32768) + (32768 - 32769)) +
    ((k0 + 32769 - 32768) + (32768 - (k0 + 32769))) = _
  omega

theorem large_one {L t W N q sh E : ℕ} {α : ℕ → ℤ} {Y F : PowerSeries ℚ} {G : PG}
    (hW : 16 ≤ W) (hq : 0 < q) (hqL : q ≤ L) (hsh : sh < W) (hsq : 16 * (L / q + 1 + 2) ≤ W * q)
    (hL : L < 4096) (hA : ARep L W N α) (hE : ∀ i < L + 1, |(α i : ℚ) - PowerSeries.coeff i Y| ≤ E)
    (hG : Good G F) (hF : PowerSeries.coeff 0 F = 1) (hlen : (G.take (L / q + 1)).len = L / q + 1)
    (hfit : (mkCtx L t W).fits N (g1Of G (cost t q) (L / q + 1)) = true) :
    ∃ α', ARep L W ((mkCtx L t W).floorshift
        ((mkCtx L t W).mulP N q (G.take (L / q + 1)) (cost t q) (L / q + 1)) sh) α' ∧
      ∀ i < L + 1, |(α' i : ℚ) - PowerSeries.coeff i
        (Y * (PowerSeries.C (1 / 2 ^ sh : ℚ) * (PowerSeries.C (cost t q : ℚ) + ex q F)))|
        ≤ (ceilShift (E * g1Of G (cost t q) (L / q + 1)) sh + 1 : ℕ) := by
  have hW0 : 0 < W := by omega
  have hmq : (L / q + 1 - 1) * q ≤ L := by rw [Nat.add_sub_cancel]; exact Nat.div_mul_le_self L q
  have hm4 : L / q + 1 ≤ 4096 := by
    have := Nat.div_le_self L q; omega
  have hk : cost t q ≤ q := by unfold cost; split_ifs <;> omega
  have hm1p : 0 < L / q + 1 := Nat.succ_pos _
  generalize hm1 : L / q + 1 = m1 at hsq hlen hfit hmq hm4 hm1p ⊢
  generalize cost t q = k0 at hfit hk ⊢
  set g := G.take m1 with hgdef
  obtain ⟨γ, hrep, hb, hco⟩ := (Good_take hG m1).1
  rw [← hgdef] at hrep hb hco
  rw [hlen] at hb hco
  have hγ0 : γ 0 = 1 := by
    have := hco 0 hm1p; rw [hF] at this; exact_mod_cast this
  have hg1 := g1Of_eq (k0 := k0) hrep (by rw [hlen]; exact hb) hlen hm1p hm4 hγ0
  set g1 := g1Of G k0 m1 with hg1def
  -- the multiplier
  set mc : ℕ → ℤ := fun j => γ j + if j = 0 then (k0 : ℤ) else 0 with hmc
  have hmsum : ∑ j ∈ range m1, |mc j| = (g1 : ℤ) := by
    rw [hg1]
    obtain ⟨l, hl⟩ : ∃ l, m1 = l + 1 := ⟨m1 - 1, by omega⟩
    rw [hl, sum_range_succ', sum_range_succ']
    have e1 : ∀ j, mc (j + 1) = γ (j + 1) := fun j => by simp [hmc]
    have e0 : mc 0 = 1 + k0 := by simp [hmc, hγ0]
    rw [sum_congr rfl (fun j _ => by rw [e1 j]), e0, abs_of_pos (by positivity : (0 : ℤ) < 1 + k0)]
    push_cast
    simp only [Int.natCast_natAbs, hγ0]
    simp; ring
  -- mulP residue
  have hgeq : g = ⟨ofDig (2 ^ 16) (bdig (2 ^ 15) γ) m1, m1⟩ := by
    rw [← hlen, ← hrep.1]
  have hmul := mulP_repE (L := L) (q := q) (m1 := m1) (t := t) (N := N) (k0 := k0) (len := m1) hW hq (by omega) (by omega)
    hmq
    (u := bdig (2 ^ 15) γ) (fun i hi => bdig_lt16 (hrep.2 i (by rw [hlen]; exact hi)))
    (hA.rep (t := t) hW0)
  rw [← hgeq] at hmul
  have hres : ev (2 ^ W) (L + 1) (PowerSeries.mk α) * ((k0 : ZMod ((2 ^ W) ^ (L + 1))) +
      ∑ j ∈ range m1, (((bdig (2 ^ 15) γ j : ℤ) - 2 ^ 15 : ℤ) : ZMod ((2 ^ W) ^ (L + 1))) *
        ((2 ^ W : ℕ) : ZMod _) ^ (q * j)) = ev (2 ^ W) (L + 1) (PowerSeries.mk α * spr q m1 mc) := by
    rw [ev_mul, ev_spr]
    congr 1
    obtain ⟨l, hl⟩ : ∃ l, m1 = l + 1 := ⟨m1 - 1, by omega⟩
    have hbd : ∀ j < m1, ((bdig (2 ^ 15) γ j : ℤ) - 2 ^ 15) = γ j := by
      intro j hj
      have := hrep.2 j (by rw [hlen]; exact hj)
      unfold bdig; rw [Int.toNat_of_nonneg (by push_cast; linarith)]; push_cast; ring
    rw [sum_congr rfl fun j hj => by rw [hbd j (mem_range.1 hj)]]
    rw [hl, sum_range_succ', sum_range_succ']
    simp only [hmc, Nat.succ_ne_zero, if_false, add_zero, if_true, mul_zero, pow_zero, mul_one]
    push_cast; ring
  have hrep2 : Rep L t W ((mkCtx L t W).mulP N q g k0 m1) (PowerSeries.mk α * spr q m1 mc) := by
    unfold Rep; rw [← hres]; exact hmul
  -- exact digits
  have hg64 : g1 ≤ 2 ^ 64 := by
    have : ∑ i ∈ range m1, (γ i).natAbs ≤ m1 * 2 ^ 14 := by
      have := sum_le_sum (s := range m1) (f := fun i => (γ i).natAbs) (g := fun _ => 2 ^ 14)
        (fun i hi => by have := hb i (mem_range.1 hi); omega)
      simpa using this
    omega
  obtain ⟨r, e, hre, hge, hαr⟩ := fits_spec hW0 hA hg64 hfit
  have hbd : ∀ i < L + 1, -(2 ^ (W - 1) : ℤ) ≤ PowerSeries.coeff i (PowerSeries.mk α * spr q m1 mc) ∧
      PowerSeries.coeff i (PowerSeries.mk α * spr q m1 mc) < 2 ^ (W - 1) := by
    intro i hi
    rw [← hre]
    exact spr_bound α q m1 mc i r e (by omega) (by simp [hmc, hγ0]; positivity)
      (fun k hk => hαr k (by omega)) (by rw [hmsum]; exact_mod_cast hge)
  have hβ := rep_digits hW0 hrep2 hbd
  set β : ℕ → ℤ := fun i => PowerSeries.coeff i (PowerSeries.mk α * spr q m1 mc) with hβdef
  refine ⟨fun i => β i / 2 ^ sh, ?_, ?_⟩
  · rw [hβ.1]
    refine ⟨floorshift_ofDig hsh hβ.2, fun i hi => ?_⟩
    obtain ⟨h1, h2⟩ := hβ.2 i hi
    have hp : (0 : ℤ) < 2 ^ sh := by positivity
    constructor
    · rw [Int.le_ediv_iff_mul_le hp]
      have : (2 : ℤ) ^ (W - 1) ≤ 2 ^ (W - 1) * 2 ^ sh := le_mul_of_one_le_right (by positivity)
        (one_le_pow₀ (by norm_num))
      linarith
    · rw [Int.ediv_lt_iff_lt_mul hp]
      have : (2 : ℤ) ^ (W - 1) ≤ 2 ^ (W - 1) * 2 ^ sh := le_mul_of_one_le_right (by positivity)
        (one_le_pow₀ (by norm_num))
      linarith
  · intro i hi
    have hsprQ : Cong (L + 1) (PowerSeries.C (k0 : ℚ) + ex q F) (spr q m1 fun j => (mc j : ℚ)) := by
      refine (hm1 ▸ spr_cong_ex hq L F k0).trans (Cong.of_coeff fun i _ => ?_)
      unfold spr
      refine congrArg (PowerSeries.coeff i) (sum_congr rfl fun j hj => ?_)
      simp only [hmc]; push_cast; rw [hco j (mem_range.1 hj)]
    have hT : PowerSeries.coeff i (Y * (PowerSeries.C (1 / 2 ^ sh : ℚ) * (PowerSeries.C (k0 : ℚ) + ex q F)))
        = PowerSeries.coeff i (Y * spr q m1 fun j => (mc j : ℚ)) / 2 ^ sh := by
      rw [mul_left_comm, PowerSeries.coeff_C_mul, coeff_congr_mul (hsprQ.mono (by omega) |>.mono le_rfl)]
      · ring
    have hβQ : ((β i : ℤ) : ℚ) = PowerSeries.coeff i (PowerSeries.map (Int.castRingHom ℚ)
        (PowerSeries.mk α) * spr q m1 fun j => (mc j : ℚ)) := by
      rw [← map_spr, ← map_mul, PowerSeries.coeff_map]; rfl
    have herr := spr_err α Y q m1 (fun j => (mc j : ℚ)) i E (fun k hk => hE k (by omega))
    have hsumQ : ∑ j ∈ range m1, |(mc j : ℚ)| = g1 := by
      have := congrArg (fun x : ℤ => (x : ℚ)) hmsum
      simpa using this
    rw [hsumQ, ← hβQ] at herr
    rw [hT]
    refine (floor_err (β i) sh _).trans ?_
    have hp : (0 : ℚ) < 2 ^ sh := by positivity
    rw [← sub_div, abs_div, abs_of_pos hp]
    have h1 : |((β i : ℤ) : ℚ) - PowerSeries.coeff i (Y * spr q m1 fun j => (mc j : ℚ))| / 2 ^ sh
        ≤ ((E * g1 : ℕ) : ℚ) / 2 ^ sh := by
      apply div_le_div_of_nonneg_right _ hp.le; push_cast; exact herr
    have h2 := ceilShift_ge (E * g1) sh
    push_cast at h1 h2 ⊢
    linarith
end arep

end MolProof
