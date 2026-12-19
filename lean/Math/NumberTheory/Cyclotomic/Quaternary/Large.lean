/-
The bound for both large primes above D: if the finite check `checkR` accepts the class of r,
every coefficient of Φ_{pqrs} is at most B in absolute value.
-/
import Math.NumberTheory.Cyclotomic.Quaternary.Reduce
import Math.NumberTheory.Cyclotomic.Quaternary.Check
import Math.NumberTheory.Cyclotomic.Quaternary.Sample

open Polynomial Finset

namespace Quaternary

open QuatC

lemma emod_iff_zmod (P : ℕ) (x y : ℤ) : x % (P : ℤ) = y % (P : ℤ) ↔ (x : ZMod P) = (y : ZMod P) :=
  (ZMod.intCast_eq_intCast_iff' x y P).symm

/-- the table entry the checker reads is the real T. -/
lemma t_entry (p q D : ℕ) (hP : 0 < p * q) (fl : Array ℤ) (fc : ℕ → ℤ)
    (hfl : ∀ t, fl.getD t 0 = fc t) (rr ss : ℕ) (Ae Be : ℤ) (Y : ℕ) (hY : Y < D + 1)
    (rv sv am bm : ℤ)
    (h1 : rv % ((p * q : ℕ) : ℤ) = (rr : ℤ) % ((p * q : ℕ) : ℤ))
    (h2 : sv % ((p * q : ℕ) : ℤ) = (ss : ℤ) % ((p * q : ℕ) : ℤ))
    (h3 : am % ((p * q : ℕ) : ℤ) = Ae % ((p * q : ℕ) : ℤ))
    (h4 : bm % ((p * q : ℕ) : ℤ) = Be % ((p * q : ℕ) : ℤ)) :
    (table p q D fl rr ss).getD (((Ae % ((p * q : ℕ) : ℤ)).toNat * (p * q) +
        (Be % ((p * q : ℕ) : ℤ)).toNat) * (D + 1) + Y) 0 =
      Tv p q fc rv sv am bm Y := by
  have hPz : (0 : ℤ) < ((p * q : ℕ) : ℤ) := by exact_mod_cast hP
  have hA0 := Int.emod_nonneg Ae hPz.ne'
  have hA1 := Int.emod_lt_of_pos Ae hPz
  have hB0 := Int.emod_nonneg Be hPz.ne'
  have hB1 := Int.emod_lt_of_pos Be hPz
  rw [table_getD p q D hP fl rr ss _ _ Y (by omega) (by omega) hY]
  have hfc : (fun t => fl.getD t 0) = fc := funext hfl
  rw [hfc, Int.toNat_of_nonneg hA0, Int.toNat_of_nonneg hB0]
  apply Tv_congr
  · exact h1.symm
  · exact h2.symm
  · rw [Int.emod_emod_of_dvd _ (dvd_refl _), h3]
  · rw [Int.emod_emod_of_dvd _ (dvd_refl _), h4]

/-- **Both large primes above D.** -/
theorem bound_large (p q r s : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime] [hr : Fact r.Prime]
    [hs : Fact s.Prime] (hpq : p ≠ q) (hrs : r ≠ s) (hrP : ¬ r ∣ p * q) (hsP : ¬ s ∣ p * q)
    (hD1 : 1 ≤ (p - 1) * (q - 1)) (hDr : (p - 1) * (q - 1) < r) (hDs : (p - 1) * (q - 1) < s)
    (B : ℤ) (hB : 0 ≤ B) (fl : Array ℤ) (hfl : ∀ t, fl.getD t 0 = (cyclotomic (p * q) ℤ).coeff t)
    (hchk : checkR p q B fl (r % (p * q)) = true) (n : ℕ) :
    |(cyclotomic (p * q * r * s) ℤ).coeff n| ≤ B := by
  set D := (p - 1) * (q - 1) with hD
  set fc := (cyclotomic (p * q) ℤ).coeff with hfc
  have hp2 := hp.out.two_le
  have hq2 := hq.out.two_le
  have hP1 : 1 < p * q := by nlinarith
  have hP0 : 0 < p * q := by omega
  have hr0 := hr.out.pos
  have hs0 := hs.out.pos
  -- coprimality facts
  have hcopP : ∀ x : ℕ, x.Prime → ¬ x ∣ p * q → Nat.gcd (x % (p * q)) (p * q) = 1 := by
    intro x hx hxP
    have h1 : Nat.Coprime x (p * q) := (Nat.Prime.coprime_iff_not_dvd hx).2 hxP
    rw [← Nat.gcd_rec]
    exact h1.symm
  -- large n: the coefficient is 0
  by_cases hn : n < D * (r * s)
  swap
  · rw [coeff_eq_zero_of_natDegree_lt, abs_zero]
    · exact hB
    rw [natDegree_cyclotomic]
    have hc1 : Nat.Coprime (p * q * r) s := by
      apply Nat.Coprime.mul_left
      · apply Nat.Coprime.mul_left
        · exact (Nat.coprime_primes hp.out hs.out).2 (fun h => hsP (h ▸ dvd_mul_right _ _))
        · exact (Nat.coprime_primes hq.out hs.out).2 (fun h => hsP (h ▸ dvd_mul_left _ _))
      · exact (Nat.coprime_primes hr.out hs.out).2 hrs
    have hc2 : Nat.Coprime (p * q) r :=
      (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hr.out).2 hrP))
    rw [Nat.totient_mul hc1, Nat.totient_mul hc2, Nat.totient_mul (Nat.coprime_primes hp.out hq.out |>.2 hpq),
      Nat.totient_prime hp.out, Nat.totient_prime hq.out, Nat.totient_prime hr.out,
      Nat.totient_prime hs.out]
    have h3 : (r - 1) * (s - 1) < r * s :=
      Nat.mul_lt_mul_of_lt_of_le (by omega) (by omega) (by omega)
    have h4 : D * ((r - 1) * (s - 1)) < D * (r * s) := Nat.mul_lt_mul_of_pos_left h3 (by omega)
    have h5 : (p - 1) * (q - 1) * (r - 1) * (s - 1) = D * ((r - 1) * (s - 1)) := by rw [hD]; ring
    omega
  set Z := n / (r * s) with hZ
  have hZD : Z < D := (Nat.div_lt_iff_lt_mul (by positivity)).2 hn
  -- the formula, term by term
  rw [coeff_term p q r s hpq hrs hrP hsP n]
  rw [sum_congr rfl (fun e he => term_eq p q r s hs.out hrs fc n e D (by have := mem_range.1 he; omega) hDs)]
  -- the sample point
  set B0 := Bv r s n with hB0
  set sb := sbar r s with hsb
  have hsb0 : 0 < sb := Nat.pos_of_ne_zero (sbar_ne_zero hs.out hrs)
  obtain ⟨S, hS, hW, hfloor, hord⟩ := sample_exists D r B0 sb hD1 hr.out hDr (Bv_lt hs.out hrs n)
    hsb0 (sbar_lt hs.out hrs)
  obtain ⟨XN, YN, W⟩ := S
  simp only at hW hfloor hord
  -- the classes of r and s
  set rr := r % (p * q) with hrr
  set ss := s % (p * q) with hss
  have hssU := mem_units (p * q) ss (Nat.mod_lt _ hP0) (hcopP s hs.out hsP)
  obtain ⟨hri0, hri⟩ := rinv_spec (p * q) rr hP1 (hcopP r hr.out hrP)
  set ri := rinv (p * q) rr with hri_def
  have hpt := checkR_sound p q B fl rr hchk ss hssU (XN, YN, W) hS
  simp only at hpt
  -- the gate
  have hkey : ∀ e < D + 1, ∀ e' < D + 1,
      (Bt r s n e ≤ Bt r s n e' ↔ (XN - e * YN) % W ≤ (XN - e' * YN) % W) := by
    intro e he e' he'
    rw [← hord e he e' he', ← Int.ofNat_le, Bt_int hs.out hrs, Bt_int hs.out hrs]
  obtain ⟨G, hG⟩ : ∃ G : ℤ, ∀ e < D + 1,
      (n % (r * s) < e + s * Bt r s n e ↔ -((XN - (e : ℤ) * YN) % W) ≤ G) := by
    by_cases hU : ∃ e < D + 1, n % (r * s) < e + s * Bt r s n e
    · set U := (range (D + 1)).filter (fun e => n % (r * s) < e + s * Bt r s n e) with hUd
      have hUne : U.Nonempty := by
        obtain ⟨e, he, hu⟩ := hU
        exact ⟨e, mem_filter.2 ⟨mem_range.2 he, hu⟩⟩
      obtain ⟨m, hmU, hmin⟩ := U.exists_min_image (fun e => Bt r s n e) hUne
      have hm := mem_filter.1 hmU
      have hmD := mem_range.1 hm.1
      refine ⟨-((XN - (m : ℤ) * YN) % W), fun e he => ?_⟩
      rw [neg_le_neg_iff, ← hkey m hmD e he]
      constructor
      · intro hu; exact hmin e (mem_filter.2 ⟨mem_range.2 he, hu⟩)
      · intro hle
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact upper (r := r) hs.out hrs n m e D (by omega) hDs hm.2 hlt
        · have := Bt_inj hs.out hrs n m e D hDr (by omega) (by omega) heq
          subst this; exact hm.2
    · push Not at hU
      refine ⟨-W, fun e he => ?_⟩
      have hk := Int.emod_lt_of_pos (XN - (e : ℤ) * YN) hW
      constructor
      · intro hu; exact absurd hu (not_lt.2 (hU e he))
      · intro h; omega
  -- the residues the checker loops over
  set sbP := sb % (p * q) with hsbP
  set b0 := B0 % (p * q) with hb0
  set c := (ri.toNat * n) % (p * q) with hc
  have hPz : ((p * q : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hP0.ne'
  -- r ri = 1 in ZMod (p q)
  have hrinv : ((r : ℤ) : ZMod (p * q)) * ((ri : ℤ) : ZMod (p * q)) = 1 := by
    have h1 : (((rr * ri.toNat) : ℕ) : ZMod (p * q)) = 1 := by
      rw [← ZMod.natCast_mod, hri]; simp
    have h2 : ((rr : ℕ) : ZMod (p * q)) = (r : ZMod (p * q)) := by rw [hrr, ZMod.natCast_mod]
    have h3 : ((ri.toNat : ℕ) : ZMod (p * q)) = ((ri : ℤ) : ZMod (p * q)) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hri0]
    push_cast at h1
    rw [h2, h3] at h1
    simpa using h1
  -- B_e mod pq from the pattern
  have hBe : ∀ e < D + 1, ((Bt r s n e : ℤ) : ZMod (p * q)) =
      (((b0 : ℤ) - e * sbP + rr * wv XN YN W e : ℤ) : ZMod (p * q)) := by
    intro e he
    have hw : wv XN YN W e = -(((B0 : ℤ) - e * sb) / r) := by unfold wv; rw [hfloor e he]
    have hdef := Int.emod_def ((B0 : ℤ) - e * sb) r
    rw [Bt_int hs.out hrs, hdef, hw]
    push_cast
    rw [hb0, hsbP, hrr, ZMod.natCast_mod, ZMod.natCast_mod, ZMod.natCast_mod]
    ring
  -- A_e mod pq
  have hAe : ∀ e < D + 1, ((((n : ℤ) - e - s * Bt r s n e) / r : ℤ) : ZMod (p * q)) =
      (((c : ℤ) - ri * ((e : ℕ) + ss * (((b0 : ℤ) - e * sbP + rr * wv XN YN W e) % ((p * q : ℕ) : ℤ))) : ℤ) :
        ZMod (p * q)) := by
    intro e he
    have hd := dvd_Bt hs.out hrs n e
    have hmul : (r : ℤ) * (((n : ℤ) - e - s * Bt r s n e) / r) = (n : ℤ) - e - s * Bt r s n e :=
      Int.mul_ediv_cancel' hd
    have hA : ((((n : ℤ) - e - s * Bt r s n e) / r : ℤ) : ZMod (p * q)) =
        ((ri : ℤ) : ZMod (p * q)) * (((n : ℤ) - e - s * Bt r s n e : ℤ) : ZMod (p * q)) := by
      set A := ((n : ℤ) - e - s * Bt r s n e) / r with hAd
      have h1 : ((((n : ℤ) - e - s * Bt r s n e) : ℤ) : ZMod (p * q)) =
          ((r : ℤ) : ZMod (p * q)) * ((A : ℤ) : ZMod (p * q)) := by
        rw [← hmul]; push_cast; ring
      rw [h1, ← mul_assoc, mul_comm ((ri : ℤ) : ZMod (p * q)), hrinv, one_mul]
    rw [hA]
    have hB := hBe e he
    have hmod := ZMod.intCast_mod ((b0 : ℤ) - e * sbP + rr * wv XN YN W e) (p * q)
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_add, hmod]
    push_cast at hB ⊢
    rw [hc, hss, ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_mul]
    rw [show ((ri.toNat : ℕ) : ZMod (p * q)) = ((ri : ℤ) : ZMod (p * q)) by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hri0]]
    rw [← hB]
    ring
  have hr' : (r : ℤ) % ((p * q : ℕ) : ℤ) = ((rr : ℕ) : ℤ) % ((p * q : ℕ) : ℤ) := by
    rw [emod_iff_zmod]; push_cast; rw [hrr, ZMod.natCast_mod]
  have hs' : (s : ℤ) % ((p * q : ℕ) : ℤ) = ((ss : ℕ) : ℤ) % ((p * q : ℕ) : ℤ) := by
    rw [emod_iff_zmod]; push_cast; rw [hss, ZMod.natCast_mod]
  set tab := table p q D fl rr ss with htab
  set I := ivec p q D (bvec p q D XN YN W rr sbP b0) ri ss c with hI
  have hsum : ∀ e ∈ range (D + 1),
      (if n % (r * s) < e + s * Bt r s n e then
        (if Z = 0 then 0 else
          fc e * Tv p q fc r s (((n : ℤ) - e - s * Bt r s n e) / r) (Bt r s n e) (Z - 1))
      else fc e * Tv p q fc r s (((n : ℤ) - e - s * Bt r s n e) / r) (Bt r s n e) Z) =
      (if -((XN - (e : ℤ) * YN) % W) ≤ G then t1 fl tab I Z e else t0 fl tab I Z e) := by
    intro e he
    have he' := mem_range.1 he
    have hIe : I.getD e 0 = _ := ivec_getD p q D _ ri ss c e he'
    rw [bvec_getD p q D XN YN W rr sbP b0 e he'] at hIe
    have h3 := (emod_iff_zmod _ _ _).2 (hAe e he')
    have h4 := (emod_iff_zmod _ _ _).2 (hBe e he')
    unfold t0 t1
    rw [hIe, hfl e]
    by_cases hg : n % (r * s) < e + s * Bt r s n e
    · rw [if_pos hg, if_pos ((hG e he').1 hg)]
      by_cases hZ0 : Z = 0
      · rw [if_pos hZ0, if_pos hZ0]
      · rw [if_neg hZ0, if_neg hZ0,
          t_entry p q D hP0 fl fc hfl rr ss _ _ (Z - 1) (by omega) r s _ _ hr' hs' h3 h4]
    · rw [if_neg hg, if_neg (fun h => hg ((hG e he').2 h)),
        t_entry p q D hP0 fl fc hfl rr ss _ _ Z (by omega) r s _ _ hr' hs' h3 h4]
  rw [sum_congr rfl hsum]
  exact pointOK_sound p q D B fl tab rr ri ss XN YN W hpt sbP b0 c Z (Nat.mod_lt _ hP0)
    (Nat.mod_lt _ hP0) (Nat.mod_lt _ hP0) hZD G


end Quaternary
