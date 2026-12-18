import Math.NumberTheory.Cyclotomic.TernaryTwoThirds.Coefficients
import Math.NumberTheory.Cyclotomic.TernaryTwoThirds.Section3

/-!
# The Gallot–Moree bound for ternary cyclotomic polynomials

Main result: `dt_two_thirds`. For primes p < q < r, every coefficient a of Φ_pqr
satisfies 3·|a| ≤ 2p (the corrected Sister Beiter conjecture).

This file links the concrete coefficients (`Coefficients.lean`) to the abstract counting
argument of Section 3 of Juran–Moree–Riekert–Schmitz–Völlmecke (`Section3.lean`), and treats
p ≤ 5 with Bzdęga's bound.
-/

open Polynomial Finset

/-! ## Brick 8: linking Section 3 to the concrete coefficients -/

lemma dtA_r {p q r : ℕ} (hp : p.Prime) (hr : ¬ p ∣ r) : dtA p q r r = dtinv p q := by
  haveI := Fact.mk hp
  have h0 : (r : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  unfold dtA dtinv; congr 1; push_cast
  rw [mul_inv, mul_comm ((q : ZMod p)⁻¹), ← mul_assoc, mul_inv_cancel₀ h0, one_mul]

lemma dtA_q {p q r : ℕ} (hp : p.Prime) (hq : ¬ p ∣ q) : dtA p q r q = dtinv p r := by
  haveI := Fact.mk hp
  have h0 : (q : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  unfold dtA dtinv; congr 1; push_cast
  rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ h0, one_mul]

lemma dt_chain_bounds {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q)
    (hrp : r ≠ p) (hrq : r ≠ q) (hch : dtChain p (dtinv p q) (dtinv p r)) (n : ℕ) :
    (cyclotomic (p * q * r) ℤ).coeff n ≤ dtinv p r ∧
    -(cyclotomic (p * q * r) ℤ).coeff n ≤ (p : ℤ) - dtinv p r ∧
    -(cyclotomic (p * q * r) ℤ).coeff n ≤ 2 * (p : ℤ) - 2 * dtinv p q + dtinv p r := by
  have hu := dt_bzdega_upper hp hq hr hpq hrp hrq n
  have hl := dt_bzdega_lower hp hq hr hpq hrp hrq n
  rw [dtA_r hp (dt_not_dvd hp hr hrp), dtA_q hp (dt_not_dvd hp hq (Ne.symm hpq))] at hu hl
  obtain ⟨h1, h2, h3, h4, h5⟩ := hch
  split_ifs at hu hl <;> refine ⟨by omega, by omega, by omega⟩

open Classical in
theorem dt_lemma38_big {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q)
    (hrq : r ≠ q) (hrp : r ≠ p) (k : ℕ)
    (hk : 3 * (cyclotomic (p * q * r) ℤ).coeff k + 2 * p < 0) :
    2 * (p : ℤ) < 3 * (((range p).filter (dtUm p q r k (k / r + 1))).card : ℤ) ∧
    2 * (p : ℤ) < 3 * (((range p).filter (dtLp p q r k (k / r + 1))).card : ℤ) := by
  set j := k / r + 1
  have hc := dt_coeff_eq_PS hp hq hr hpq hrp hrq k
  rw [hc] at hk
  unfold dtPS at hk
  rw [dt_sum_extend hp hq] at hk
  have hup := dt_upper_sum_ge hp hq hr hpq hrq hrp k j
  have hlo := dt_lower_sum_le hp hq hr hpq hrq hrp k j
  have h0 := dt_zz0 hp hq hr hpq hrp hrq k
  rw [dt_sum_extend hp hq (fun m => dtχ p q r k m)] at h0
  have e1 : ∑ m ∈ range (p * q), (cyclotomic (p * q) ℤ).coeff m
        * ((if (j : ℤ) ≤ (m : ℤ) then 1 else 0) * dtχ p q r k m)
      = ∑ m ∈ range (p * q), (cyclotomic (p * q) ℤ).coeff m
        * (if j ≤ m then dtχ p q r k m else 0) := by
    refine Finset.sum_congr rfl (fun m _ => ?_)
    by_cases h : j ≤ m
    · rw [if_pos (by exact_mod_cast h), if_pos h]; ring
    · rw [if_neg (by exact_mod_cast h), if_neg h]; ring
  have e2 : ∑ m ∈ range (p * q), (cyclotomic (p * q) ℤ).coeff m
        * ((if (m : ℤ) < (j : ℤ) then 1 else 0) * dtχ p q r k m)
      + ∑ m ∈ range (p * q), (cyclotomic (p * q) ℤ).coeff m
        * (if j ≤ m then dtχ p q r k m else 0) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Eq.trans (Finset.sum_congr rfl (fun m _ => ?_)) h0
    by_cases h : j ≤ m
    · rw [if_neg (by push_cast; omega), if_pos h]; ring
    · rw [if_pos (by push_cast; omega), if_neg h]; ring
  rw [e1] at hup
  exact ⟨by linarith, by linarith⟩

/-- The Section 3 model attached to a chain triple and an index k. -/
noncomputable def dtMk (p q r k : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q)
    (hpr : p < r) (hqr : q ≠ r) (hch : dtChain p (dtinv p q) (dtinv p r))
    (h9 : 3 * dtinv p r < p) (hp7 : 7 ≤ p) (hpodd : p % 2 = 1) : DtS3 where
  p := p
  q := q
  P := dtPP p q
  Q := dtinv p q
  R := dtinv p r
  j := ((k / r + 1 : ℕ) : ℤ)
  b := dtbr p q r k
  e := fun x => (((k : ℤ) - x * q * r - q) % p).toNat
  ρ := (p : ℤ) * r
  K := (k : ℤ) - q
  c := (k : ℤ) - q
  t := (q : ℤ) * r
  hp2 := hp.two_le
  hpq := hpq
  hb := fun x => by haveI : NeZero q := ⟨hq.ne_zero⟩; exact dtU_lt r _
  he := fun x => by
    have h0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
    have := Int.emod_lt_of_pos ((k : ℤ) - x * q * r - q) h0
    have := Int.emod_nonneg ((k : ℤ) - x * q * r - q) h0.ne'
    omega
  hbez := (dt_bezout_PQ hp hq (by omega)).1
  hc1 := hch.1
  hc2 := hch.2.1
  hc3 := by have := hch.2.2.1; omega
  hc4 := hch.2.2.2.2
  h9 := h9
  hρ := by
    have h1 : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 (by omega)
    have h2 : Nat.Coprime r q := (Nat.coprime_primes hr hq).2 (Ne.symm hqr)
    exact (Nat.isCoprime_iff_coprime.2 h1).mul_left (Nat.isCoprime_iff_coprime.2 h2)
  hbe := fun x => by
    set y : ℤ := (k : ℤ) - x * q * r - q
    have h0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
    have hpr' : ((p * r : ℕ) : ZMod q) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro h
      rcases (Nat.Prime.dvd_mul hq).1 h with h | h
      · exact dt_not_dvd hq hp (by omega) h
      · exact dt_not_dvd hq hr hqr.symm h
    haveI : NeZero q := ⟨hq.ne_zero⟩
    have hu := (dtU_char hq hpr' y (dtU_lt r y)).1 rfl
    have he' : (((y % p).toNat : ℕ) : ℤ) = y % p :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ h0.ne')
    show (q : ℤ) ∣ (p : ℤ) * r * (dtU p q r y : ℕ) - ((k : ℤ) - q - (((y % p).toNat : ℕ) : ℤ))
    rw [he']
    have h2 : (q : ℤ) ∣ (q : ℤ) * (-(x * r)) := dvd_mul_right _ _
    have := dvd_sub h2 hu
    rw [show (q : ℤ) * (-(x * r)) - (y - ((dtU p q r y * p * r : ℕ) : ℤ) - y % p)
      = (p : ℤ) * r * (dtU p q r y : ℕ) - ((k : ℤ) - q - y % p) by simp only [y]; push_cast; ring]
      at this
    exact this
  hea := fun x => by
    have h0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
    have he' : (((((k : ℤ) - x * q * r - q) % p).toNat : ℕ) : ℤ) = ((k : ℤ) - x * q * r - q) % p :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ h0.ne')
    show (p : ℤ) ∣ ((((((k : ℤ) - x * q * r - q) % p).toNat : ℕ) : ℤ)) - ((k : ℤ) - q - x * (q * r))
    rw [he']
    have := dvd_neg.2 (dt_dvd_sub_emod ((k : ℤ) - x * q * r - q) p)
    rw [show -((k : ℤ) - x * q * r - q - ((k : ℤ) - x * q * r - q) % p)
      = ((k : ℤ) - x * q * r - q) % p - ((k : ℤ) - q - x * (q * r)) by ring] at this
    exact this
  hRt := by
    haveI := Fact.mk hp
    have h0 : (r : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]; exact dt_not_dvd hp hr (by omega)
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    unfold dtinv
    rw [ZMod.natCast_zmod_val, mul_comm (q : ZMod p), ← mul_assoc, inv_mul_cancel₀ h0, one_mul,
      sub_self]
  ht := by
    have h1 : Nat.Coprime q p := (Nat.coprime_primes hq hp).2 (by omega)
    have h2 : Nat.Coprime r p := (Nat.coprime_primes hr hp).2 (by omega)
    exact (Nat.isCoprime_iff_coprime.2 h1).mul_left (Nat.isCoprime_iff_coprime.2 h2)
  hp7 := hp7
  hpodd := hpodd

section Link
variable {p q r k : ℕ} {hp : p.Prime} {hq : q.Prime} {hr : r.Prime} {hpq : p < q}
    {hpr : p < r} {hqr : q ≠ r} {hch : dtChain p (dtinv p q) (dtinv p r)}
    {h9 : 3 * dtinv p r < p} {hp7 : 7 ≤ p} {hpodd : p % 2 = 1}

lemma dtMk_U (v : ℕ) (hv : v < p) :
    dtUm p q r k (k / r + 1) v ↔
      (dtMk p q r k hp hq hr hpq hpr hqr hch h9 hp7 hpodd).S v ∨
      (dtMk p q r k hp hq hr hpq hpr hqr hch h9 hp7 hpodd).Pp v := by
  simp only [dtUm, dtb0, dtb1, DtS3.S, DtS3.Pp, DtS3.C11, DtS3.C21, DtS3.C12, DtS3.C22, dtMk]
  push_cast
  constructor
  · rintro (⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩)
    · by_cases hb : dtbr p q r k v < dtPP p q
      · left; left
        refine ⟨⟨by omega, by exact_mod_cast a1, a2, a3⟩, by omega, by exact_mod_cast a1, hb, ?_⟩
        by_contra hc; exact a4 ⟨hb, by push_cast; linarith⟩
      · right; left
        exact ⟨⟨by omega, by exact_mod_cast a1, a2, a3⟩, by omega⟩
    · by_cases hb : dtPP p q ≤ dtbr p q r k (v - dtinv p r)
      · left; right
        refine ⟨⟨by exact_mod_cast a1, by exact_mod_cast hv, a2, a3⟩, by exact_mod_cast a1,
          by exact_mod_cast hv, hb, ?_⟩
        by_contra hc; exact a4 ⟨hb, by push_cast; linarith⟩
      · right; right
        exact ⟨⟨by exact_mod_cast a1, by exact_mod_cast hv, a2, a3⟩, by omega⟩
  · rintro ((⟨⟨b1, b2, b3, b4⟩, b5⟩ | ⟨⟨b1, b2, b3, b4⟩, b5⟩) | (⟨⟨b1, b2, b3, b4⟩, b5⟩ | ⟨⟨b1, b2, b3, b4⟩, b5⟩))
    · left; refine ⟨by exact_mod_cast b2, b3, b4, ?_⟩
      rintro ⟨-, h⟩; push_cast at h; linarith [b5.2.2.2]
    · right; refine ⟨by exact_mod_cast b1, b3, b4, ?_⟩
      rintro ⟨-, h⟩; push_cast at h; linarith [b5.2.2.2]
    · left; refine ⟨by exact_mod_cast b2, b3, b4, ?_⟩
      rintro ⟨h, -⟩; omega
    · right; refine ⟨by exact_mod_cast b1, b3, b4, ?_⟩
      rintro ⟨h, -⟩; omega

lemma dtMk_L (v : ℕ) (hv : v < p) :
    dtLp p q r k (k / r + 1) v ↔
      (dtMk p q r k hp hq hr hpq hpr hqr hch h9 hp7 hpodd).S v ∨
      (dtMk p q r k hp hq hr hpq hpr hqr hch h9 hp7 hpodd).Pm v := by
  simp only [dtLp, dtb0, dtb1, DtS3.S, DtS3.Pm, DtS3.C11, DtS3.C21, DtS3.C12, DtS3.C22, dtMk]
  push_cast
  constructor
  · rintro (⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩)
    · by_cases hb : dtbr p q r k (v - dtinv p r) < dtPP p q
      · left; left
        refine ⟨⟨by omega, by exact_mod_cast a1, hb, ?_⟩, by omega, by exact_mod_cast a1, a2, a3⟩
        by_contra hc; exact a4 ⟨hb, by push_cast; linarith⟩
      · right; left
        exact ⟨⟨by omega, by exact_mod_cast a1, a2, a3⟩, by omega⟩
    · by_cases hb : dtPP p q ≤ dtbr p q r k v
      · left; right
        refine ⟨⟨by exact_mod_cast a1, by exact_mod_cast hv, hb, ?_⟩, by exact_mod_cast a1,
          by exact_mod_cast hv, a2, a3⟩
        by_contra hc; exact a4 ⟨hb, by push_cast; linarith⟩
      · right; right
        exact ⟨⟨by exact_mod_cast a1, by exact_mod_cast hv, a2, a3⟩, by omega⟩
  · rintro ((⟨b5, ⟨b1, b2, b3, b4⟩⟩ | ⟨b5, ⟨b1, b2, b3, b4⟩⟩) | (⟨⟨b1, b2, b3, b4⟩, b5⟩ | ⟨⟨b1, b2, b3, b4⟩, b5⟩))
    · left; refine ⟨by exact_mod_cast b2, b3, b4, ?_⟩
      rintro ⟨-, h⟩; push_cast at h; linarith [b5.2.2.2]
    · right; refine ⟨by exact_mod_cast b1, b3, b4, ?_⟩
      rintro ⟨-, h⟩; push_cast at h; linarith [b5.2.2.2]
    · left; refine ⟨by exact_mod_cast b2, b3, b4, ?_⟩
      rintro ⟨h, -⟩; omega
    · right; refine ⟨by exact_mod_cast b1, b3, b4, ?_⟩
      rintro ⟨h, -⟩; omega

end Link

lemma dt_card_transfer (p : ℕ) (A : ℕ → Prop) (B : ℤ → Prop) [DecidablePred A] [DecidablePred B]
    (h : ∀ v : ℕ, v < p → (A v ↔ B v)) :
    ((range p).filter A).card = ((Finset.Ico (0 : ℤ) p).filter B).card := by
  apply Finset.card_bij (fun (v : ℕ) _ => (v : ℤ))
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hv ⊢
    exact ⟨⟨by omega, by exact_mod_cast hv.1⟩, (h v hv.1).1 hv.2⟩
  · intro a _ b _ e; exact_mod_cast e
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_Ico] at hb
    refine ⟨b.toNat, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    have e : ((b.toNat : ℕ) : ℤ) = b := Int.toNat_of_nonneg hb.1.1
    refine ⟨by omega, (h _ (by omega)).2 (by rw [e]; exact hb.2)⟩

open Classical in
/-- **The Gallot–Moree bound** (corrected Sister Beiter conjecture, proved on paper by
Juran–Moree–Riekert–Schmitz–Völlmecke): every coefficient of Φ_pqr has absolute value
at most 2p/3. -/
theorem dt_two_thirds {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (n : ℕ) :
    3 * |(cyclotomic (p * q * r) ℤ).coeff n| ≤ 2 * p := by
  have hpq' : p ≠ q := by omega
  have hrp : r ≠ p := by omega
  have hrq : r ≠ q := by omega
  by_cases h2 : p = 2
  · subst h2
    have hu := dt_bzdega_upper hp hq hr hpq' hrp hrq n
    have hl := dt_bzdega_lower hp hq hr hpq' hrp hrq n
    rw [dtA_r hp (dt_not_dvd hp hr hrp), dtA_q hp (dt_not_dvd hp hq (Ne.symm hpq'))] at hu hl
    have a := dtinv_range hp (dt_not_dvd hp hq (Ne.symm hpq'))
    have b := dtinv_range hp (dt_not_dvd hp hr hrp)
    have ea : dtinv 2 q = 1 := by omega
    have eb : dtinv 2 r = 1 := by omega
    rw [ea, eb] at hu hl
    norm_num at hu hl
    rcases abs_cases ((cyclotomic (2 * q * r) ℤ).coeff n) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> omega
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  by_contra hbig
  push_neg at hbig
  have hg : dtGood p q r ((cyclotomic (p * q * r) ℤ).coeff n) :=
    ⟨hq, hr, hpq, by omega, by omega, ⟨n, rfl⟩⟩
  obtain ⟨q2, r2, c2, ⟨hq2, hr2, hpq2, hpr2, hqr2, n2, hn2⟩, -, habs, hch⟩ := dt_reduction hp hp3 hg
  have hb := dt_chain_bounds hp hq2 hr2 (by omega) (by omega) (by omega) hch n2
  rw [hn2] at hb
  rw [← habs] at hbig
  have hR1 := dtinv_range hp (dt_not_dvd hp hr2 (by omega))
  have hQ1 := dtinv_range hp (dt_not_dvd hp hq2 (by omega))
  obtain ⟨x1, x2, x3, x4, x5⟩ := hch
  have hneg : c2 < 0 := by
    rcases abs_cases c2 with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h] at hbig; omega
    · omega
  rw [abs_of_neg hneg] at hbig
  have h9 : 3 * dtinv p r2 < p := by omega
  have hp7 : 7 ≤ p := by
    by_contra hlt7
    have hp4 : p ≠ 4 := by rintro rfl; norm_num at hp
    have hp6 : p ≠ 6 := by rintro rfl; norm_num at hp
    omega
  have hpodd : p % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one p with h | h
    · rcases hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega
    · exact h
  have hk : 3 * (cyclotomic (p * q2 * r2) ℤ).coeff n2 + 2 * p < 0 := by rw [hn2]; omega
  obtain ⟨hU, hL⟩ := dt_lemma38_big hp hq2 hr2 (by omega) (by omega) (by omega) n2 hk
  have hch : dtChain p (dtinv p q2) (dtinv p r2) := ⟨x1, x2, x3, x4, x5⟩
  set C := dtMk p q2 r2 n2 hp hq2 hr2 hpq2 hpr2 hqr2 hch h9 hp7 hpodd with hC
  have eU := dt_card_transfer p (dtUm p q2 r2 n2 (n2 / r2 + 1)) (fun v => C.S v ∨ C.Pp v)
    (fun v hv => dtMk_U v hv)
  have eL := dt_card_transfer p (dtLp p q2 r2 n2 (n2 / r2 + 1)) (fun v => C.S v ∨ C.Pm v)
    (fun v hv => dtMk_L v hv)
  have hCp : C.p = p := rfl
  have bU : 2 * (C.p : ℤ) < 3 * C.UU.card := by
    unfold DtS3.UU DtS3.I
    rw [hCp]
    convert hU using 3
    rw [eU]
  have bL : 2 * (C.p : ℤ) < 3 * C.LL.card := by
    unfold DtS3.LL DtS3.I
    rw [hCp]
    convert hL using 3
    rw [eL]
  exact C.not_big ⟨bU, bL⟩
