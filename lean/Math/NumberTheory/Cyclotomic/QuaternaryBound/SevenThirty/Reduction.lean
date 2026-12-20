import Math.NumberTheory.Cyclotomic.QuaternaryBound.SevenThirty.Lam

/-!
# The finite inequality for each pair of primes

Main result: `column_reduction`. For odd primes p < q and further primes r, s with
‖s⁻¹‖ ≤ ‖r⁻¹‖ modulo p, twice any coefficient of Φ_pqrs is at most

  p · (u · J(b, a) + (p − u) · J(p − b, q − a))    for b = u or b = p − u,

where a·p + u·q = pq + 1 and J is the column bound `Jcol`. This is inequality (1) in Section 4
of an OpenAI model's draft "A complementary sum for cyclotomic heights" (December 2026).
-/

open Polynomial Finset

namespace QuaternaryBound

/-- The column bound J(b, W) of the draft: arcs of lengths b and B for the wanted sign, and
p − b and B for the other sign. -/
def Jcol (p q B d b W : ℕ) (Sel : Finset ℕ) : ℕ := Jgen p q B d b B (p - b) B W Sel

/-- A selection of positions is admissible for J(b, ·). -/
def SelOK (p B d b : ℕ) (Sel : Finset ℕ) : Prop :=
  Sel ⊆ range (max b B) ∧ Sel.card + C0g p d b B (p - b) B ≤ max b B + McG p B b B

lemma hgt_comm (x y : ℕ) : hgt x y = hgt y x := by unfold hgt; rw [max_comm, min_comm]

lemma McG_comm (p B x y : ℕ) : McG p B x y = McG p B y x := by unfold McG; rw [max_comm]

lemma C1g_comm (p B d x y : ℕ) : C1g p B d x y = C1g p B d y x := by
  unfold C1g; rw [McG_comm, hgt_comm]

lemma C0g_comm1 (p d x y x' y' : ℕ) : C0g p d x y x' y' = C0g p d y x x' y' := by
  unfold C0g; rw [hgt_comm x y]

lemma C0g_comm2 (p d x y x' y' : ℕ) : C0g p d x y x' y' = C0g p d x y y' x' := by
  unfold C0g; rw [hgt_comm x' y']

lemma posCnt_comm (p q x y w : ℕ) : posCnt p q x y w = posCnt p q y x w := by
  unfold posCnt; rw [add_comm]

lemma Jgen_comm1 (p q B d x y x' y' W : ℕ) (Sel : Finset ℕ) :
    Jgen p q B d x y x' y' W Sel = Jgen p q B d y x x' y' W Sel := by
  unfold Jgen
  rw [C0g_comm1 p d x y, C1g_comm p B d x y, McG_comm p B x y, max_comm x y]
  simp only [posCnt_comm p q x y]

lemma Jgen_comm2 (p q B d x y x' y' W : ℕ) (Sel : Finset ℕ) :
    Jgen p q B d x y x' y' W Sel = Jgen p q B d x y y' x' W Sel := by
  unfold Jgen
  rw [C0g_comm2 p d x y x' y']

lemma norm_J {p q B d b1 b2 x y x' y' : ℕ} (hb : b1 + b2 = p)
    (hxy : (x = B ∧ y = b1) ∨ (x = b1 ∧ y = B))
    (hx'y' : (x' = B ∧ y' = b2) ∨ (x' = b2 ∧ y' = B)) (W : ℕ) (Sel : Finset ℕ) :
    Jgen p q B d x y x' y' W Sel = Jcol p q B d b1 W Sel := by
  have e : p - b1 = b2 := by omega
  unfold Jcol
  rw [e]
  rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hx'y' with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    rw [h1, h2, h3, h4]
  · rw [Jgen_comm1, Jgen_comm2]
  · rw [Jgen_comm1]
  · rw [Jgen_comm2]

lemma norm_Sel {p B d b1 b2 x y x' y' : ℕ} (hb : b1 + b2 = p)
    (hxy : (x = B ∧ y = b1) ∨ (x = b1 ∧ y = B))
    (hx'y' : (x' = B ∧ y' = b2) ∨ (x' = b2 ∧ y' = B)) {Sel : Finset ℕ}
    (h : SelOK p B d b1 Sel) :
    Sel ⊆ range (max x y) ∧ Sel.card + C0g p d x y x' y' ≤ max x y + McG p B x y := by
  have e : p - b1 = b2 := by omega
  unfold SelOK at h
  rw [e] at h
  rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hx'y' with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    rw [h1, h2, h3, h4]
  · rw [max_comm, C0g_comm1, C0g_comm2, McG_comm]; exact h
  · rw [max_comm, C0g_comm1, McG_comm]; exact h
  · rw [C0g_comm2]; exact h
  · exact h

/-- `column_lam_abs` with the bounds written as `Jcol`. -/
theorem column_lam_norm {p q r a B d s t b1 b2 x y x' y' : ℕ} {f : ℤ[X]} (hb : b1 + b2 = p)
    (hxy : (x = B ∧ y = b1) ∨ (x = b1 ∧ y = B))
    (hx'y' : (x' = B ∧ y' = b2) ∨ (x' = b2 ∧ y' = B))
    (hT : ArcSign p q r a x y (fun k => f.coeff k))
    (hN : ArcSign p q r a x' y' (fun k => -f.coeff k))
    (hp : p % 2 = 1) (hp3 : 3 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r)
    (cpq : Nat.Coprime p q) (csp : Nat.Coprime s p) (hcop : Nat.Coprime s (p * (q * r)))
    (hs : 0 < s) {Dg : ℕ} (hDg : Dg = (p - 1) * (q - 1) * (r - 1))
    (hdeg : f.natDegree < p * (q * r)) (hdB : d ≤ B) (hB : 2 * B ≤ p)
    (hcap : ∀ k, |f.coeff k| ≤ ((p - B : ℕ) : ℤ))
    (hsym : ∀ k, k ≤ Dg → f.coeff (Dg - k) = f.coeff k) (hzero : ∀ k, Dg < k → f.coeff k = 0)
    (hlow : ∀ N k, k < N * (q * r) → |f.coeff k| ≤ 2 * N)
    (hhigh : ∀ N k, p * (q * r) ≤ k + (N + 1) * (q * r) → |f.coeff k| ≤ 2 * N)
    (hdiff : ∀ N k, |f.coeff (k + N * (q * r)) - f.coeff k| ≤ 2 * N)
    (ht1 : 1 ≤ t) (htp : t < p) (hst : s * t ≡ 1 [MOD p])
    (n K e0 W : ℕ) (hn : 2 * n ≤ Dg * s) (hWq : W ≤ q)
    (hK : s * (p * (q * r)) + (e0 + p * W + q * r) ≤ p * (q * r) * K)
    (sel : ℕ → ℕ → Finset ℕ) (hsel : ∀ b W, SelOK p B d b (sel b W)) :
    (d = p - t →
      lam (p * (q * r)) K (n + 1) (n + p * (q * r) * K)
          (expand ℤ s f * (1 - X ^ (q * r)) * geomP p W * X ^ e0)
        ≤ (Jcol p q B d b1 W (sel b1 W) : ℕ) ∧
      -((Jcol p q B d b2 W (sel b2 W) : ℕ) : ℤ)
        ≤ lam (p * (q * r)) K (n + 1) (n + p * (q * r) * K)
          (expand ℤ s f * (1 - X ^ (q * r)) * geomP p W * X ^ e0)) ∧
    (d = t →
      lam (p * (q * r)) K (n + 1) (n + p * (q * r) * K)
          (expand ℤ s f * (1 - X ^ (q * r)) * geomP p W * X ^ e0)
        ≤ (Jcol p q B d b2 W (sel b2 W) : ℕ) ∧
      -((Jcol p q B d b1 W (sel b1 W) : ℕ) : ℤ)
        ≤ lam (p * (q * r)) K (n + 1) (n + p * (q * r) * K)
          (expand ℤ s f * (1 - X ^ (q * r)) * geomP p W * X ^ e0)) := by
  have hb' : b2 + b1 = p := by omega
  have sT := norm_Sel hb hxy hx'y' (hsel b1 W)
  have sN := norm_Sel hb' hx'y' hxy (hsel b2 W)
  have key := column_lam_abs hT hN hp hp3 hq hr cpq csp hcop hs hDg hdeg hdB hB hcap hsym hzero
    hlow hhigh hdiff ht1 htp hst n K e0 W hn hWq hK (sel b1 W) (sel b2 W) sT.1 sT.2 sN.1 sN.2
  rw [norm_J hb hxy hx'y', norm_J hb' hx'y' hxy] at key
  exact key

/-- The reduction for indices n in the lower half, when ‖s⁻¹‖ ≤ ‖r⁻¹‖ modulo p. -/
theorem column_reduction_core {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (hpq : p < q) (hrp : r ≠ p) (hrq : r ≠ q) (hsp : s ≠ p) (hsq : s ≠ q)
    (hsr : s ≠ r) (hp3 : 3 ≤ p)
    (hd : min (dtA p q s q) (p - dtA p q s q) ≤ min (dtA p q r q) (p - dtA p q r q))
    (sel : ℕ → ℕ → Finset ℕ)
    (hsel : ∀ b W, SelOK p (min (dtA p q r q) (p - dtA p q r q))
      (min (dtA p q s q) (p - dtA p q s q)) b (sel b W))
    (Z : ℤ)
    (hZ : ∀ a a' b, a + a' = q → a * p + dtA p q r r * q = p * q + 1 →
      (b = dtA p q r r ∨ b = p - dtA p q r r) →
      ((p * (dtA p q r r * Jcol p q (min (dtA p q r q) (p - dtA p q r q))
            (min (dtA p q s q) (p - dtA p q s q)) b a (sel b a)
          + (p - dtA p q r r) * Jcol p q (min (dtA p q r q) (p - dtA p q r q))
            (min (dtA p q s q) (p - dtA p q s q)) (p - b) a' (sel (p - b) a')) : ℕ) : ℤ) ≤ Z)
    (n : ℕ) (hn : 2 * n ≤ (p - 1) * (q - 1) * (r - 1) * s) :
    2 * |(cyclotomic (p * q * r * s) ℤ).coeff n| ≤ Z := by
  have := Fact.mk hp
  have hp2 := hp.two_le
  have cpq : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 hpq.ne
  have cqr : Nat.Coprime q r := (Nat.coprime_primes hq hr).2 (Ne.symm hrq)
  have crp : Nat.Coprime r p := (Nat.coprime_primes hr hp).2 hrp
  have cqs : Nat.Coprime q s := (Nat.coprime_primes hq hs).2 (Ne.symm hsq)
  have csp : Nat.Coprime s p := (Nat.coprime_primes hs hp).2 hsp
  have csr : Nat.Coprime s r := (Nat.coprime_primes hs hr).2 hsr
  have tr : DtTriple p q r := ⟨hp.two_le, hq.two_le, hr.two_le, cpq, cqr, crp⟩
  have ts : DtTriple p q s := ⟨hp.two_le, hq.two_le, hs.two_le, cpq, cqs, csp⟩
  have hpodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  -- the three inverses modulo p
  have hwr : dtA p q r q * r ≡ 1 [MOD p] := dtA_inv tr
  have hts : dtA p q s q * s ≡ 1 [MOD p] := dtA_inv ts
  have huq : dtA p q r r * q ≡ 1 [MOD p] := by
    have := dtA_inv tr.swap
    rwa [dtA_swap] at this
  have hu1 := pos_of_mul_modEq_one hp.one_lt huq
  have hw1 := pos_of_mul_modEq_one hp.one_lt hwr
  have ht1 := pos_of_mul_modEq_one hp.one_lt hts
  have hup : dtA p q r r < p := dtA_lt q r _
  have hwp : dtA p q r q < p := dtA_lt q r _
  have htp : dtA p q s q < p := dtA_lt q s _
  have hU := dt_bzdega_upper hp hq hr hpq.ne hrp hrq
  have hL := dt_bzdega_lower hp hq hr hpq.ne hrp hrq
  have hcaps := caps_arith (d := min (dtA p q r q) (p - dtA p q r q)) hu1 hup hw1 hwp le_rfl
  generalize dtA p q r r = u at *
  generalize dtA p q r q = w at *
  generalize dtA p q s q = t at *
  have hBle : 2 * min w (p - w) ≤ p := by
    rcases le_total w (p - w) with h | h
    · rw [min_eq_left h]; omega
    · rw [min_eq_right h]; omega
  have hdt : min t (p - t) = t ∨ min t (p - t) = p - t := by
    rcases le_total t (p - t) with h | h
    · exact Or.inl (min_eq_left h)
    · exact Or.inr (min_eq_right h)
  -- Lam–Leung numbers; b = u
  obtain ⟨a, b, a', b', ha, hb, hab⟩ := exists_lam_leung hp hq hpq.ne
  have hbu : b = u := by
    have h1 : b * q ≡ 1 [MOD p] := by
      show b * q % p = 1 % p
      have e1 : (b * q + p * a) % p = b * q % p := Nat.add_mul_mod_self_left _ _ _
      have e2 : (1 + p * q) % p = 1 % p := Nat.add_mul_mod_self_left _ _ _
      rw [← e1, ← e2]
      congr 1
      rw [mul_comm p a]; omega
    have h2 : b ≡ u [MOD p] := Nat.ModEq.cancel_right_of_coprime cpq (h1.trans huq.symm)
    by_cases hbp : b < p
    · exact h2.eq_of_lt_of_lt hbp hup
    · exfalso
      have hbe : b = p := by omega
      have h3 : b % p = u % p := h2
      rw [hbe, Nat.mod_self, Nat.mod_eq_of_lt hup] at h3
      omega
  rw [hbu] at hb hab
  clear hbu b
  have hb'e : p - u = b' := by omega
  have harcs := ternary_arcs hp hq hr hpq.ne (Ne.symm hrp) (Ne.symm hrq)
    (by omega : a ≤ q) hup.le hab hwr hw1 hwp
  generalize min w (p - w) = B at *
  generalize min t (p - t) = d at *
  -- sizes
  have hQpos : 0 < q * r := Nat.mul_pos hq.pos hr.pos
  have hMQ : p * q * r = p * (q * r) := mul_assoc _ _ _
  have hM1 : 1 < p * (q * r) := by
    have := Nat.mul_le_mul hp.two_le (Nat.mul_le_mul hq.two_le hr.two_le)
    omega
  have hcop : Nat.Coprime s (p * (q * r)) :=
    Nat.Coprime.mul_right csp (Nat.Coprime.mul_right cqs.symm csr)
  have htot : Nat.totient (p * q * r) = (p - 1) * (q - 1) * (r - 1) := by
    rw [Nat.totient_mul (Nat.Coprime.mul_left crp.symm cqr), Nat.totient_mul cpq,
      Nat.totient_prime hp, Nat.totient_prime hq, Nat.totient_prime hr]
  have hDgM := Dg_add_lt hp.two_le hq.two_le hr.two_le
  set f := cyclotomic (p * q * r) ℤ with hf
  have hdeg : f.natDegree < p * (q * r) := by
    rw [hf, natDegree_cyclotomic, htot]; omega
  -- the step facts for the coefficients of Φ_pqr
  have hstep := ternary_step hp hq hr hpq.ne hrp hrq
  have h0 : ∀ k, k < q * r → |f.coeff k| ≤ 2 := by
    intro k hk
    have h := hstep k
    rwa [mul_sub, mul_one, coeff_sub, coeff_mul_X_pow', if_neg (by omega), sub_zero] at h
  have hs1 : ∀ k, |f.coeff (k + q * r) - f.coeff k| ≤ 2 := by
    intro k
    have h := hstep (k + q * r)
    rwa [mul_sub, mul_one, coeff_sub, coeff_mul_X_pow', if_pos (by omega),
      Nat.add_sub_cancel] at h
  have hzero : ∀ k, (p - 1) * (q - 1) * (r - 1) < k → f.coeff k = 0 := by
    intro k hk
    apply coeff_eq_zero_of_natDegree_lt
    rw [hf, natDegree_cyclotomic, htot]; exact hk
  have hz : ∀ k, p * (q * r) ≤ k + q * r → f.coeff k = 0 := fun k hk => hzero k (by omega)
  have hlow := step_low h0 hs1
  have hhigh := step_high hz hs1
  have hdiff := step_diff hs1
  have hsym : ∀ k, k ≤ (p - 1) * (q - 1) * (r - 1) →
      f.coeff ((p - 1) * (q - 1) * (r - 1) - k) = f.coeff k := by
    intro k hk
    rw [← htot] at hk ⊢
    exact cyclotomic_coeff_symm (p * q * r) (by omega) hk
  have hcap : ∀ k, |f.coeff k| ≤ ((p - B : ℕ) : ℤ) := by
    intro k
    have h1 : f.coeff k ≤ ((capU p u w : ℕ) : ℤ) := hU k
    have h2 : -f.coeff k ≤ ((capL p u w : ℕ) : ℤ) := hL k
    have m1 := le_max_left (capU p u w) B
    have m2 := le_max_right (capU p u w) B
    have m3 := le_max_left (capL p u w) B
    have m4 := le_max_right (capL p u w) B
    have c1 : capU p u w ≤ p - B := by omega
    have c2 : capL p u w ≤ p - B := by omega
    have c1' : ((capU p u w : ℕ) : ℤ) ≤ ((p - B : ℕ) : ℤ) := by exact_mod_cast c1
    have c2' : ((capL p u w : ℕ) : ℤ) ≤ ((p - B : ℕ) : ℤ) := by exact_mod_cast c2
    rw [abs_le]
    constructor <;> linarith
  -- the polynomials
  set Φ := cyclotomic (p * q * r * s) ℤ
  set Er := geomP r p
  set W1 := geomP q u * Er with hW1
  set W2 := X * geomP q b' * Er with hW2
  have hEr : Nonneg Er := nonneg_geomP _ _
  have hW1n : Nonneg W1 := (nonneg_geomP _ _).mul hEr
  have hW2n : Nonneg W2 := by
    have := ((nonneg_X_pow 1).mul (nonneg_geomP q b')).mul hEr
    simpa using this
  have eW1 : W1.eval 1 = (u : ℤ) * p := by simp [W1, Er, eval_geomP]
  have eW2 : W2.eval 1 = (b' : ℤ) * p := by simp [W2, Er, eval_geomP]
  set G := expand ℤ s f * (1 - X ^ (q * r)) with hG
  have hid : Φ * (1 - X ^ (p * (q * r))) = G * geomP p a * W1 - G * geomP p a' * W2 := by
    rw [← hMQ, quaternary_identity' hp hq hr hs hpq.ne hrp hrq hsp hsq hsr,
      lam_leung hp hq hpq.ne ha hb hab]
    simp only [G, W1, W2, Er]
    ring
  set K := Φ.natDegree + 1 + s * (p * (q * r)) + W1.natDegree + W2.natDegree + p * q + q * r
  have hKK : K ≤ p * (q * r) * K := Nat.le_mul_of_pos_left K (by omega)
  have hlam := lam_half (M := p * (q * r)) (by omega) Φ n K (by omega)
  rw [hid, lam_sub] at hlam
  have hst : s * t ≡ 1 [MOD p] := by rw [mul_comm]; exact hts
  have hpa : p * a ≤ p * q := Nat.mul_le_mul_left p (by omega)
  have hpa' : p * a' ≤ p * q := Nat.mul_le_mul_left p (by omega)
  -- the column bounds, with the orientation b
  obtain ⟨b, hbb, hcolumn⟩ : ∃ b, (b = u ∨ b = p - u) ∧ ∀ e0 W, W ≤ q →
      s * (p * (q * r)) + (e0 + p * W + q * r) ≤ p * (q * r) * K →
      lam (p * (q * r)) K (n + 1) (n + p * (q * r) * K) (G * geomP p W * X ^ e0)
          ≤ (Jcol p q B d b W (sel b W) : ℕ) ∧
        -((Jcol p q B d (p - b) W (sel (p - b) W) : ℕ) : ℤ)
          ≤ lam (p * (q * r)) K (n + 1) (n + p * (q * r) * K) (G * geomP p W * X ^ e0) := by
    obtain ⟨b1, b2, hb12, hb1, x, y, x', y', hxy, hx'y', hT, hN⟩ : ∃ b1 b2, b1 + b2 = p ∧
        (b1 = u ∨ b1 = p - u) ∧ ∃ x y x' y', ((x = B ∧ y = b1) ∨ (x = b1 ∧ y = B)) ∧
        ((x' = B ∧ y' = b2) ∨ (x' = b2 ∧ y' = B)) ∧
        ArcSign p q r a x y (fun k => f.coeff k) ∧
        ArcSign p q r a x' y' (fun k => -f.coeff k) := by
      rcases harcs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨p - u, u, by omega, Or.inr rfl, B, p - u, u, B, Or.inl ⟨rfl, rfl⟩,
          Or.inr ⟨rfl, rfl⟩, h1, h2⟩
      · exact ⟨u, p - u, by omega, Or.inl rfl, u, B, B, p - u, Or.inr ⟨rfl, rfl⟩,
          Or.inl ⟨rfl, rfl⟩, h1, h2⟩
    have key := fun e0 W (hW : W ≤ q)
        (hK : s * (p * (q * r)) + (e0 + p * W + q * r) ≤ p * (q * r) * K) =>
      column_lam_norm hb12 hxy hx'y' hT hN hpodd hp3 hq.two_le hr.two_le cpq csp hcop hs.pos rfl
        hdeg hd hBle hcap hsym hzero hlow hhigh hdiff ht1 htp hst n K e0 W hn hW hK sel hsel
    rcases hdt with hdc | hdc
    · -- d = t
      refine ⟨b2, by omega, fun e0 W hW hK => ?_⟩
      have := (key e0 W hW hK).2 hdc
      rw [show p - b2 = b1 by omega]
      exact this
    · -- d = p − t
      refine ⟨b1, hb1, fun e0 W hW hK => ?_⟩
      have := (key e0 W hW hK).1 hdc
      rw [show p - b1 = b2 by omega]
      exact this
  have bp := lam_mul_bounds (p * (q * r)) K (n + 1) (n + p * (q * r) * K) (G * geomP p a) hW1n
    (lo := -((Jcol p q B d (p - b) a (sel (p - b) a) : ℕ) : ℤ))
    (hi := ((Jcol p q B d b a (sel b a) : ℕ) : ℤ))
    (fun e he => by
      have := hcolumn e a (by omega) (by omega)
      exact ⟨this.2, this.1⟩)
  have bn := lam_mul_bounds (p * (q * r)) K (n + 1) (n + p * (q * r) * K) (G * geomP p a') hW2n
    (lo := -((Jcol p q B d (p - b) a' (sel (p - b) a') : ℕ) : ℤ))
    (hi := ((Jcol p q B d b a' (sel b a') : ℕ) : ℤ))
    (fun e he => by
      have := hcolumn e a' (by omega) (by omega)
      exact ⟨this.2, this.1⟩)
  rw [eW1] at bp
  rw [eW2] at bn
  -- the two values of b
  have hbp' : p - b = u ∨ p - b = p - u := by omega
  have Z1 := hZ a a' b ha hab hbb
  have Z2 := hZ a a' (p - b) ha hab hbp'
  rw [show p - (p - b) = b by omega] at Z2
  rw [hb'e] at Z1 Z2
  push_cast at Z1 Z2
  obtain ⟨bp1, bp2⟩ := bp
  obtain ⟨bn1, bn2⟩ := bn
  rcases abs_cases (Φ.coeff n) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith

/-- **The finite inequality for each pair of primes** (inequality (1) of the draft). Let p < q
be odd primes and r, s further primes with ‖s⁻¹‖ ≤ ‖r⁻¹‖ modulo p. Write u = q⁻¹, B = ‖r⁻¹‖,
d = ‖s⁻¹‖ modulo p and a·p + u·q = pq + 1. If Z bounds
p·(u·J(b, a) + (p − u)·J(p − b, q − a)) for b = u and for b = p − u, with any admissible
selections of positions, then twice every coefficient of Φ_pqrs is at most Z in absolute value. -/
theorem column_reduction {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (hpq : p < q) (hrp : r ≠ p) (hrq : r ≠ q) (hsp : s ≠ p) (hsq : s ≠ q)
    (hsr : s ≠ r) (hp3 : 3 ≤ p)
    (hd : min (dtA p q s q) (p - dtA p q s q) ≤ min (dtA p q r q) (p - dtA p q r q))
    (sel : ℕ → ℕ → Finset ℕ)
    (hsel : ∀ b W, SelOK p (min (dtA p q r q) (p - dtA p q r q))
      (min (dtA p q s q) (p - dtA p q s q)) b (sel b W))
    (Z : ℤ)
    (hZ : ∀ a a' b, a + a' = q → a * p + dtA p q r r * q = p * q + 1 →
      (b = dtA p q r r ∨ b = p - dtA p q r r) →
      ((p * (dtA p q r r * Jcol p q (min (dtA p q r q) (p - dtA p q r q))
            (min (dtA p q s q) (p - dtA p q s q)) b a (sel b a)
          + (p - dtA p q r r) * Jcol p q (min (dtA p q r q) (p - dtA p q r q))
            (min (dtA p q s q) (p - dtA p q s q)) (p - b) a' (sel (p - b) a')) : ℕ) : ℤ) ≤ Z)
    (n : ℕ) : 2 * |(cyclotomic (p * q * r * s) ℤ).coeff n| ≤ Z := by
  have core := column_reduction_core hp hq hr hs hpq hrp hrq hsp hsq hsr hp3 hd sel hsel Z hZ
  have cpq : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 hpq.ne
  have cqr : Nat.Coprime q r := (Nat.coprime_primes hq hr).2 (Ne.symm hrq)
  have crp : Nat.Coprime r p := (Nat.coprime_primes hr hp).2 hrp
  have cqs : Nat.Coprime q s := (Nat.coprime_primes hq hs).2 (Ne.symm hsq)
  have csp : Nat.Coprime s p := (Nat.coprime_primes hs hp).2 hsp
  have csr : Nat.Coprime s r := (Nat.coprime_primes hs hr).2 hsr
  have htot : Nat.totient (p * q * r * s) = (p - 1) * (q - 1) * (r - 1) * (s - 1) := by
    rw [Nat.totient_mul (Nat.Coprime.mul_left (Nat.Coprime.mul_left csp.symm cqs) csr.symm),
      Nat.totient_mul (Nat.Coprime.mul_left crp.symm cqr), Nat.totient_mul cpq,
      Nat.totient_prime hp, Nat.totient_prime hq, Nat.totient_prime hr, Nat.totient_prime hs]
  have hN2 : 2 ≤ p * q * r * s := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp.two_le hq.two_le) hr.two_le)
      hs.two_le
    omega
  set Dg := (p - 1) * (q - 1) * (r - 1) with hDg
  have hmono : Dg * (s - 1) ≤ Dg * s := Nat.mul_le_mul_left Dg (Nat.sub_le s 1)
  have hZ0 : 0 ≤ Z := by
    have := core 0 (by omega)
    have := abs_nonneg ((cyclotomic (p * q * r * s) ℤ).coeff 0)
    linarith
  by_cases h1 : 2 * n ≤ Dg * (s - 1)
  · exact core n (by omega)
  · by_cases h2 : n ≤ Dg * (s - 1)
    · have hsymm := cyclotomic_coeff_symm (p * q * r * s) hN2 (k := n) (by rw [htot]; exact h2)
      rw [htot] at hsymm
      rw [← hsymm]
      exact core (Dg * (s - 1) - n) (by omega)
    · have : (cyclotomic (p * q * r * s) ℤ).coeff n = 0 := by
        apply coeff_eq_zero_of_natDegree_lt
        rw [natDegree_cyclotomic, htot]; omega
      rw [this]; simpa using hZ0

end QuaternaryBound
