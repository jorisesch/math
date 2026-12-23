import Math.NumberTheory.Cyclotomic.Quinary.Lift

/-!
# The lift with half the Ramanujan bound

`Lift.lean` proves the lift of column sums under `g w < s` (`g = φ(m)`), bounding the
Ramanujan sum `c_m` by `g`. Here `m` is odd and squarefree, and two things improve the range:

* `ram_le_half`: `|c_m(x)| ≤ g / 2` when `m ∤ x` (split off a prime `p ∣ m` with `p ∤ x`:
  `c_{pn}(x) = -c_n(x)`, `csum_mul_prime`, and `p ≥ 3`);
* `cyclotomic_coeff_one_sq`: the coefficient of `X` in `Φ_m` is `±1`, so `B = Φ_m(X^w)/Φ_m`
  has `b_0 = 1` and `b_1 = ±1`.

When `g (w - 1) < s` the indices `0` and `1` of `B` are alone in their classes modulo `s`, and
the two choices `wj ≡ i + s w k` (`i = 0, 1`) give Ramanujan arguments one apart, so one of
them is not a multiple of `m`. Then `s (K g + 1) - w g / 2 ≤ |C_j(ms, u)|`, which beats
`K φ(ms)` when `g w < 2 s` (`lift_half`). For `w = 2` this needs only `g < s`; for `w = 3` it
is the paper's range `g (w + 1) < 2 s`.
-/

open Polynomial Finset

namespace Quinary.Lift

/-- `Σ_{c < n, (c, n) = 1} ζ^(c x)`. -/
noncomputable def csum (n : ℕ) (ζ : ℂ) (x : ℕ) : ℂ :=
  ∑ c ∈ (range n).filter (fun c => c.Coprime n), ζ ^ (c * x)

lemma sum_range_mul' (n p : ℕ) (f : ℕ → ℂ) :
    ∑ c ∈ range (n * p), f c = ∑ b ∈ range p, ∑ a ∈ range n, f (n * b + a) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

lemma csum_mul_prime {p n x : ℕ} (hp : p.Prime) (hpn : p.Coprime n) (hn : 0 < n)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (n * p)) (hx : ¬ p ∣ x) :
    csum (n * p) ζ x = - csum n (ζ ^ p) x := by
  -- split off the multiples of `p`
  have hsplit : (range (n * p)).filter (fun c => c.Coprime (n * p))
      = ((range (n * p)).filter (fun c => c.Coprime n)).filter (fun c => ¬ p ∣ c) := by
    ext c
    simp only [mem_filter, Nat.coprime_mul_iff_right, and_assoc]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, fun hd => by
        have := Nat.Coprime.coprime_dvd_left hd h3
        exact hp.one_lt.ne' ((Nat.coprime_self p).1 this)⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 h3))⟩
  have htotal : ∑ c ∈ (range (n * p)).filter (fun c => c.Coprime n), ζ ^ (c * x) = 0 := by
    rw [sum_filter, sum_range_mul', sum_comm]
    refine sum_eq_zero fun a _ => ?_
    have hcop : ∀ b, (n * b + a).Coprime n ↔ a.Coprime n := fun b => by
      rw [Nat.Coprime, Nat.Coprime, Nat.gcd_comm, Nat.gcd_mul_left_add_right, Nat.gcd_comm]
    simp_rw [hcop]
    split_ifs with ha
    · have : ∀ b, ζ ^ ((n * b + a) * x) = ζ ^ (a * x) * (ζ ^ (n * x)) ^ b := fun b => by
        rw [← pow_mul, ← pow_add]; ring_nf
      simp_rw [this, ← mul_sum]
      refine mul_eq_zero_of_right _ ?_
      have hne : ζ ^ (n * x) ≠ 1 := by
        rw [Ne, hζ.pow_eq_one_iff_dvd]
        intro h
        exact hx (Nat.dvd_of_mul_dvd_mul_left hn h)
      have hpow : (ζ ^ (n * x)) ^ p = 1 := by
        rw [← pow_mul, show n * x * p = (n * p) * x by ring, pow_mul, hζ.pow_eq_one, one_pow]
      have := geom_sum_mul (ζ ^ (n * x)) p
      rw [hpow, sub_self] at this
      exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hne)
    · simp
  have hmult : ∑ c ∈ ((range (n * p)).filter (fun c => c.Coprime n)).filter (fun c => p ∣ c),
      ζ ^ (c * x) = csum n (ζ ^ p) x := by
    rw [csum]
    symm
    refine sum_nbij' (fun c => p * c) (fun c => c / p) ?_ ?_ ?_ ?_ ?_
    · intro c hc
      simp only [mem_filter, mem_range] at hc ⊢
      refine ⟨⟨by rw [mul_comm n p]; exact Nat.mul_lt_mul_of_pos_left hc.1 hp.pos,
        Nat.coprime_mul_iff_left.2 ⟨hpn, hc.2⟩⟩, dvd_mul_right p c⟩
    · intro c hc
      simp only [mem_filter, mem_range] at hc ⊢
      obtain ⟨⟨h1, h2⟩, ⟨d, rfl⟩⟩ := hc
      rw [Nat.mul_div_cancel_left d hp.pos]
      exact ⟨by rw [mul_comm n p] at h1; exact Nat.lt_of_mul_lt_mul_left h1,
        Nat.Coprime.coprime_dvd_left (dvd_mul_left d p) h2⟩
    · intro c _; simp [Nat.mul_div_cancel_left c hp.pos]
    · intro c hc
      simp only [mem_filter, mem_range] at hc
      exact Nat.mul_div_cancel' hc.2
    · intro c _
      rw [← pow_mul]; ring_nf
  rw [csum, hsplit, ← sub_eq_zero]
  have := sum_filter_add_sum_filter_not ((range (n * p)).filter (fun c => c.Coprime n))
    (fun c => p ∣ c) (fun c => ζ ^ (c * x))
  rw [htotal, hmult] at this
  rw [← this]; ring

lemma norm_csum_le (n : ℕ) {ζ : ℂ} (hζ : ‖ζ‖ = 1) (x : ℕ) : ‖csum n ζ x‖ ≤ n.totient := by
  calc ‖csum n ζ x‖ ≤ ∑ c ∈ (range n).filter (fun c => c.Coprime n), ‖ζ ^ (c * x)‖ :=
        norm_sum_le _ _
    _ = ∑ c ∈ (range n).filter (fun c => c.Coprime n), (1 : ℝ) :=
        sum_congr rfl fun c _ => by rw [norm_pow, hζ, one_pow]
    _ = n.totient := by
        rw [sum_const, nsmul_eq_mul, mul_one, Nat.totient]
        congr 2
        exact filter_congr fun c _ => Nat.coprime_comm

lemma ram_eq_csum {m N : ℕ} (hm : 0 < m) (a : ZMod N) :
    ram m N a = csum m (Complex.exp (2 * Real.pi * Complex.I / m)) a.val := by
  have hζ := Complex.isPrimitiveRoot_exp m (by omega)
  set ζ := Complex.exp (2 * Real.pi * Complex.I / m)
  have : NeZero m := ⟨by omega⟩
  rw [ram, csum]
  have himg : primitiveRoots m ℂ = ((range m).filter (fun c => c.Coprime m)).image (ζ ^ ·) := by
    ext α
    rw [mem_primitiveRoots hm, hζ.isPrimitiveRoot_iff]
    simp only [mem_image, mem_filter, mem_range]
    constructor
    · rintro ⟨i, hi, hc, rfl⟩; exact ⟨i, ⟨hi, hc⟩, rfl⟩
    · rintro ⟨i, ⟨hi, hc⟩, rfl⟩; exact ⟨i, hi, hc, rfl⟩
  rw [himg, sum_image]
  · exact sum_congr rfl fun c _ => by rw [← pow_mul]
  · intro i hi j hj h
    exact hζ.injOn_pow (mem_range.2 (mem_range.1 (mem_filter.1 hi).1))
      (mem_range.2 (mem_range.1 (mem_filter.1 hj).1)) h

/-- **Ramanujan sums are at most half the totient off the multiples.** For an odd squarefree
`m` and `m ∤ x`, `|c_m(x)| ≤ φ(m) / 2`. -/
theorem ram_le_half {m N : ℕ} (hm : 0 < m) (hsq : Squarefree m) (hodd : Odd m) (a : ZMod N)
    (ha : ¬ m ∣ a.val) : 2 * ‖ram m N a‖ ≤ m.totient := by
  -- a prime of `m` not dividing `a.val`
  obtain ⟨p, hp, hpm, hpa⟩ : ∃ p, p.Prime ∧ p ∣ m ∧ ¬ p ∣ a.val := by
    set d := Nat.gcd a.val m
    have hd : d ∣ m := Nat.gcd_dvd_right _ _
    obtain ⟨e, he⟩ := hd
    have he1 : e ≠ 1 := by
      rintro rfl
      rw [mul_one] at he
      exact ha (he ▸ Nat.gcd_dvd_left _ _)
    obtain ⟨p, hp, hpe⟩ := Nat.exists_prime_and_dvd he1
    refine ⟨p, hp, he ▸ dvd_mul_of_dvd_right hpe d, fun hpa => ?_⟩
    have hpd : p ∣ d := Nat.dvd_gcd hpa (he ▸ dvd_mul_of_dvd_right hpe d)
    have : p * p ∣ m := he ▸ Nat.mul_dvd_mul hpd hpe
    exact hp.one_lt.ne' (Nat.isUnit_iff.1 (hsq p this))
  obtain ⟨n, rfl⟩ := hpm
  have hn : 0 < n := Nat.pos_of_mul_pos_left hm
  have hpn : p.Coprime n := by
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    rintro ⟨k, rfl⟩
    have : p * p ∣ p * (p * k) := ⟨k, by ring⟩
    exact hp.one_lt.ne' (Nat.isUnit_iff.1 (hsq p this))
  have hp3 : 3 ≤ p := by
    rcases hp.eq_two_or_odd' with rfl | h
    · exact absurd (Nat.odd_iff.1 hodd) (by rw [Nat.mul_mod_right]; omega)
    · have := hp.two_le
      rcases h with ⟨k, rfl⟩; omega
  rw [ram_eq_csum hm, mul_comm p n]
  rw [mul_comm p n] at hm
  have hζ := Complex.isPrimitiveRoot_exp (n * p) (by positivity)
  rw [Nat.cast_mul] at hζ ⊢
  rw [csum_mul_prime hp hpn hn hζ hpa, norm_neg]
  have h1 := norm_csum_le n (ζ := Complex.exp (2 * Real.pi * Complex.I / (n * p)) ^ p) (by rw [norm_pow, hζ.norm'_eq_one (Nat.mul_ne_zero hn.ne' hp.ne_zero), one_pow]) a.val
  rw [Nat.totient_mul (Nat.coprime_comm.1 hpn), Nat.totient_prime hp, Nat.cast_mul]
  have h2 : (2 : ℝ) ≤ (p - 1 : ℕ) := by exact_mod_cast (by omega : 2 ≤ p - 1)
  nlinarith [norm_nonneg (csum n (Complex.exp (2 * Real.pi * Complex.I / (n * p)) ^ p) a.val)]


/-- For a squarefree `m ≥ 2`, the coefficient of `X` in `Φ_m` is `±1`. -/
theorem cyclotomic_coeff_one_sq : ∀ {m : ℕ}, 2 ≤ m → Squarefree m →
    (cyclotomic m ℤ).coeff 1 = 1 ∨ (cyclotomic m ℤ).coeff 1 = -1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro hm hsq
  obtain ⟨p, hp, n, rfl⟩ : ∃ p, p.Prime ∧ ∃ n, m = n * p := by
    obtain ⟨p, hp, ⟨n, hn⟩⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    exact ⟨p, hp, n, by rw [hn, mul_comm]⟩
  have hn0 : 0 < n := Nat.pos_of_mul_pos_right (by omega : 0 < n * p)
  have hpn : ¬ p ∣ n := by
    rintro ⟨k, rfl⟩
    have : p * p ∣ p * k * p := ⟨k, by ring⟩
    exact hp.one_lt.ne' (Nat.isUnit_iff.1 (hsq p this))
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by omega
    left
    rw [one_mul]
    have := Fact.mk hp
    rw [cyclotomic_prime ℤ p, finsetSum_coeff]
    simp only [coeff_X_pow]
    rw [sum_eq_single 1]
    · simp
    · intro b _ hb; rw [if_neg (Ne.symm hb)]
    · intro h1; exact absurd (mem_range.2 hp.one_lt) h1
  · have hlt : n < n * p := lt_mul_right hn0 hp.one_lt
    have ihn := ih n hlt h (hsq.squarefree_of_dvd (dvd_mul_right n p))
    have hE := congrArg (fun f => f.coeff 1) (cyclotomic_expand_eq_cyclotomic_mul hp hpn ℤ)
    simp only [coeff_expand hp.pos, Nat.dvd_one, hp.one_lt.ne', if_false] at hE
    rw [coeff_mul, Finset.Nat.antidiagonal_succ] at hE
    simp only [Finset.Nat.antidiagonal_zero, Finset.sum_cons, Finset.sum_map,
      Finset.sum_singleton, Function.Embedding.coe_prodMap, Prod.map,
      Function.Embedding.coeFn_mk, Nat.succ_eq_add_one, zero_add] at hE
    rw [Function.Embedding.refl_apply, cyclotomic_coeff_zero ℤ (by omega : 1 < n),
      cyclotomic_coeff_zero ℤ (by omega : 1 < n * p)] at hE
    rcases ihn with h1 | h1
    · right; linarith
    · left; linarith


/-- **The lift with half the Ramanujan bound.** For an odd squarefree `m ≥ 2`, a prime
`s ≡ ±1 (mod m)` and `u w ≡ 1 (mod m s)` with `2 ≤ w`, `g (w - 1) < s` and `g w < 2 s`
(`g = φ(m)`): if `K g < |C_k(m, u)|`, then `K φ(m s) < |C_j(m s, u)|` for some `j`. -/
theorem lift_half {m s u w : ℕ} [NeZero m] [NeZero (m * s)] (hm : 2 ≤ m) (hsq : Squarefree m)
    (hodd : Odd m) (hs : s.Prime) (hdiv : ¬ s ∣ m) (huw : (u * w) % (m * s) = 1) (hw : 2 ≤ w)
    (hτ : s % m = 1 ∨ s % m = m - 1) (hG : m.totient * (w - 1) < s)
    (hgw : m.totient * w < 2 * s) (K : ℕ) (k : ZMod m)
    (hK : (K * m.totient : ℤ) < |col m (u : ZMod m) k|) :
    ∃ j, (K * (m * s).totient : ℤ) < |col (m * s) (u : ZMod (m * s)) j| := by
  have hm0 : 0 < m := by omega
  have hw0 : 0 < w := by omega
  obtain ⟨B, hB⟩ : cyclotomic m ℤ ∣ expand ℤ w (cyclotomic m ℤ) := by
    have huwm := unit_m huw
    have hwm : IsUnit (w : ZMod m) := ⟨⟨_, _, by rw [mul_comm]; exact huwm, huwm⟩, rfl⟩
    exact cyclotomic_dvd_expand w ((ZMod.isUnit_iff_coprime w m).1 hwm) hw0
  have hcop : Nat.Coprime s m := (Nat.Prime.coprime_iff_not_dvd hs).2 hdiv
  set g := m.totient with hg
  have hBdeg : B.natDegree < s := by
    have hB0 : B ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hB
      exact (expand_ne_zero hw0).2 (cyclotomic_ne_zero m ℤ) hB
    have h := congrArg natDegree hB
    rw [natDegree_expand, natDegree_mul (cyclotomic_ne_zero m ℤ) hB0, natDegree_cyclotomic] at h
    have : g * w = g + B.natDegree := h
    have : g * (w - 1) = g * w - g := Nat.mul_sub_one g w
    have : g ≤ g * w := Nat.le_mul_of_pos_right g hw0
    omega
  have hB0 : B.coeff 0 = 1 := by
    have h := congrArg (fun P => P.coeff 0) hB
    simp only [coeff_expand hw0, dvd_zero, if_true, Nat.zero_div, mul_coeff_zero,
      cyclotomic_coeff_zero ℤ (by omega : 1 < m), one_mul] at h
    exact h.symm
  have hB1 : B.coeff 1 = 1 ∨ B.coeff 1 = -1 := by
    have h := congrArg (fun P => P.coeff 1) hB
    simp only [coeff_expand hw0, Nat.dvd_one] at h
    rw [coeff_mul, Finset.Nat.antidiagonal_succ] at h
    simp only [Finset.Nat.antidiagonal_zero, Finset.sum_cons, Finset.sum_map,
      Finset.sum_singleton, Function.Embedding.coe_prodMap, Prod.map,
      Function.Embedding.coeFn_mk, Nat.succ_eq_add_one, zero_add,
      Function.Embedding.refl_apply, cyclotomic_coeff_zero ℤ (by omega : 1 < m), hB0] at h
    rw [if_neg (by omega : w ≠ 1)] at h
    rcases cyclotomic_coeff_one_sq hm hsq with h1 | h1
    · right; linarith
    · left; linarith
  have huwN := unit_N huw
  have huwm := unit_m huw
  set N := m * s with hNdef
  have hN2 : 2 ≤ N := le_trans hm (Nat.le_mul_of_pos_right m hs.pos)
  let τ := if s % m = 1 then 0 else (w - 1) * g
  have hτ' : (s % m = 1 ∧ τ = 0) ∨ (s % m = m - 1 ∧ τ = (w - 1) * g) := by
    by_cases h1 : s % m = 1
    · exact Or.inl ⟨h1, if_pos h1⟩
    · exact Or.inr ⟨hτ.resolve_left h1, if_neg h1⟩
  -- the two candidates `j_i = u (i + s (w k))`, `i = 0, 1`
  set y0 := (w : ZMod m) * k with hy0
  let X : ℕ → ℕ := fun i => i + s * y0.val
  let J : ℕ → ZMod N := fun i => (u : ZMod N) * ((X i : ℕ) : ZMod N)
  have hwJ : ∀ i, (w : ZMod N) * J i = ((X i : ℕ) : ZMod N) := fun i => by
    show (w : ZMod N) * ((u : ZMod N) * _) = _
    rw [← mul_assoc, mul_comm (w : ZMod N), huwN, one_mul]
  have hcond : ∀ (i i' : ℕ) (y : ZMod m), i < s → i' < s →
      (((i' + s * y.val : ℕ) : ZMod N) = (w : ZMod N) * J i ↔ i' = i ∧ y = y0) := by
    intro i i' y hi hi'
    rw [hwJ, ZMod.natCast_eq_natCast_iff]
    constructor
    · intro h
      have hs' : i' + s * y.val ≡ i + s * y0.val [MOD s] := Nat.ModEq.of_mul_left m h
      have hii : i' = i := by
        have h1 : i' ≡ i [MOD s] := by
          simpa [Nat.ModEq, Nat.add_mul_mod_self_left] using hs'
        unfold Nat.ModEq at h1
        rwa [Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hi] at h1
      refine ⟨hii, ?_⟩
      subst hii
      have h1 := Nat.ModEq.add_left_cancel' i' h
      rw [hNdef, mul_comm m s] at h1
      have h2 := Nat.ModEq.mul_left_cancel' hs.ne_zero h1
      have h3 := (ZMod.natCast_eq_natCast_iff _ _ m).2 h2
      rwa [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at h3
    · rintro ⟨rfl, rfl⟩; rfl
  have hrhs1 : ∀ i, i ≤ 1 → rhs1 m s u w B (J i) = (B.coeff i : ℂ) * (col m (u : ZMod m) k : ℂ) := by
    intro i hi1
    have his : i < s := lt_of_le_of_lt hi1 hs.one_lt
    rw [rhs1, sum_eq_single i]
    · rw [sum_eq_single y0]
      · rw [if_pos ((hcond i i y0 his his).2 ⟨rfl, rfl⟩), hy0, mul_assoc, mul_comm k,
          ← mul_assoc, mul_comm (w : ZMod m), huwm, one_mul]
      · intro y _ hy
        rw [if_neg fun h => hy ((hcond i i y his his).1 h).2]
      · intro h; exact absurd (mem_univ _) h
    · intro i' hi' hii
      refine mul_eq_zero_of_right _ (sum_eq_zero fun y _ => if_neg fun h => hii ?_)
      exact ((hcond i i' y his (lt_of_lt_of_le (mem_range.1 hi') (by omega))).1 h).1
    · intro h
      exfalso
      rcases Nat.lt_or_ge B.natDegree i with hd | hd
      · -- `deg B ≥ 1` since `w ≥ 2`
        have : B.natDegree = 0 := by omega
        rw [eq_C_of_natDegree_eq_zero this, coeff_C] at hB1
        simp at hB1
      · exact h (mem_range.2 (by omega))
  -- one of the two Ramanujan arguments is not a multiple of `m`
  have hX1 : ((X 1 : ℕ) : ZMod N) = ((X 0 : ℕ) : ZMod N) + 1 := by
    show (((1 + s * y0.val : ℕ)) : ZMod N) = ((0 + s * y0.val : ℕ) : ZMod N) + 1
    push_cast; ring
  obtain ⟨i, hi1, hnd⟩ : ∃ i, i ≤ 1 ∧
      ¬ m ∣ ((w : ZMod N) * J i - (τ : ZMod N)).val := by
    by_contra hall
    push_neg at hall
    have h0 := hall 0 (by omega)
    have h1 := hall 1 le_rfl
    rw [hwJ] at h0 h1
    rw [hX1, add_sub_right_comm, ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hN2]
      at h1
    have hmN : m ∣ N := dvd_mul_right m s
    have : m ∣ (((X 0 : ℕ) : ZMod N) - (τ : ZMod N)).val + 1 := (Nat.dvd_mod_iff hmN).1 h1
    have := (Nat.dvd_add_right h0).1 this
    exact absurd (Nat.le_of_dvd one_pos this) (by omega)
  refine ⟨J i, ?_⟩
  have hid := lift_identity hm hs hdiv huw hw0 B hB τ hτ' (J i)
  rw [rhs, hrhs1 i hi1] at hid
  have hbi : |(B.coeff i : ℝ)| = 1 := by
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · rw [hB0]; simp
    · rcases hB1 with h | h <;> rw [h] <;> simp
  have hram := ram_le_half hm0 hsq hodd _ hnd
  have hnorm : (s : ℝ) * |(col m (u : ZMod m) k : ℝ)|
      ≤ |(col N (u : ZMod N) (J i) : ℝ)| + w * (g / 2) := by
    have h1 : (s : ℂ) * ((B.coeff i : ℂ) * (col m (u : ZMod m) k : ℂ))
        = (col N (u : ZMod N) (J i) : ℂ)
          + w * ram m N ((w : ZMod N) * J i - (τ : ZMod N)) := by
      rw [hid]; ring
    have h2 := congrArg norm h1
    rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_intCast,
      Complex.norm_intCast, hbi, one_mul] at h2
    rw [h2]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_intCast, norm_mul, Complex.norm_natCast]
    gcongr
    linarith
  have htot : (N.totient : ℝ) = g * (s - 1) := by
    rw [hNdef, Nat.totient_mul hcop.symm, Nat.totient_prime hs, Nat.cast_mul,
      Nat.cast_sub hs.one_lt.le, Nat.cast_one]
  have hK' : (K * g + 1 : ℝ) ≤ |(col m (u : ZMod m) k : ℝ)| := by
    have := Int.add_one_le_of_lt hK
    exact_mod_cast (by simpa [Int.cast_abs] using this)
  have hgw' : (g * w : ℝ) < 2 * s := by exact_mod_cast hgw
  have hK0 : (0 : ℝ) ≤ K * g := by positivity
  have key : (K * N.totient : ℝ) < |(col N (u : ZMod N) (J i) : ℝ)| := by
    rw [htot]
    nlinarith [mul_le_mul_of_nonneg_left hK' (by positivity : (0 : ℝ) ≤ s)]
  exact_mod_cast key


/-- **Non-flatness from the lift, half range.** Let `m ≥ 2` be odd and squarefree, `s` a prime
with `s ≡ ±1 (mod m)`, `t` a prime with `m s < t`, and `w ≥ 2` the inverse of `t` modulo
`m s`, with `φ(m) (w - 1) < s` and `φ(m) w < 2 s`. If some column sum of the base `m` in the
class of `t` exceeds `φ(m)`, then `Φ_{mst}` is not flat. -/
theorem not_flat_of_lift_half {m s t w : ℕ} (hm : 2 ≤ m) (hsq : Squarefree m) (hodd : Odd m)
    (hs : s.Prime) (hdiv : ¬ s ∣ m) (hτ : s % m = 1 ∨ s % m = m - 1) (ht : t.Prime)
    (hmst : m * s < t) (htw : (t * w) % (m * s) = 1) (hw : 2 ≤ w)
    (hG : m.totient * (w - 1) < s) (hgw : m.totient * w < 2 * s) (k : ZMod m)
    (hcol : (m.totient : ℤ) < |col m (t : ZMod m) k|) :
    ∃ n, 2 ≤ |(cyclotomic (m * s * t) ℤ).coeff n| := by
  have : NeZero m := ⟨by omega⟩
  have : NeZero (m * s) := ⟨Nat.mul_ne_zero (by omega) hs.ne_zero⟩
  obtain ⟨j, hj⟩ := lift_half hm hsq hodd hs hdiv htw hw hτ hG hgw 1 k (by simpa using hcol)
  by_contra hflat
  push_neg at hflat
  have hN2 : 2 ≤ m * s := le_trans hm (Nat.le_mul_of_pos_right m hs.pos)
  have htdiv : ¬ t ∣ m * s := fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega)
  have := col_le_of_flat hN2 ht htdiv hmst (fun n => by have := hflat n; omega) j
  push_cast at hj
  rw [one_mul] at hj
  exact absurd hj (not_lt.2 this)

end Quinary.Lift
