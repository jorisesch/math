import Math.NumberTheory.Cyclotomic.Quinary.ParentPlace
import Math.NumberTheory.Cyclotomic.Quinary.Ancestors

/-!
# Parents from a gap on a circle (Theorem 1 of the parent-step draft)

Let `m ≥ 2`, `D = φ(m)`, `E = m - D`, `I = supp Φ_m`, `J = supp ψ_m` (the support of
`ψ_m = (X^m - 1)/Φ_m`, which is also the support of `H_m = -ψ_m`) and
`T(m) = min(E |I|, D |J|)`. For primes `u ∤ m`, `v ∤ mu` with `T(m) < v`, a flat `Φ_{muv}` forces
`A(mu) ≤ 2` (`parent_height_gap`). For five primes `p < q < r < s < t` and `m = pqr` this gives:
`T(m) < t` implies `A(ms) ≤ 2`, and `T(m) < s` implies `A(ms) ≤ 2` and `A(mt) ≤ 2`
(`parents_gap`). There is no bound on the number of entries in a residue class and no spacing
condition.

The proof (Ada Crumb, draft of 24 December 2026):

* `exists_gap`: distinct marks on a circle `ℤ/v` with `v > B · #marks` leave a mark with no
  other mark in the `B` steps behind it.
* `support_gap`, `support_card`: if `f h = X^m - 1`, successive exponents of `f` differ by at most
  `deg h`, so `m ≤ deg h · |supp f|`. Hence `E |I| ≥ m > D` and `D |J| ≥ m > E`.
* If `D |J| < v`, the marks `u j` (`j ∈ J`) are distinct modulo `v` (since `v > E`), and the
  pair `(0, j₀)` at a mark with `D` empty steps behind it is a lone place. If `E |I| < v`, the
  same holds for the marks `u⁻¹ i` (`i ∈ I`), gap `E`, and the pair `(i₀, 0)`. Then
  `parent_height_place` applies.

The draft's follow-up for one parent: with `M = ms` and `L = M - φ(M) = E s + D`, a flat `Φ_{Mt}`
with `L < 2t` forces `A(M) ≤ 2`, for any `s` (`parent_height_parity`, `parent_parity_five`).
Below `t` the coefficients of `ψ_M` are those of `-Φ_{Mt}` (`psi_coeff_low`), and with
reciprocity all of them have size at most `1`. Each class modulo `t` holds at most two
exponents, and some class has an odd coefficient sum (`exists_odd_class`), since otherwise
`X^t - 1` would divide `X^M - 1` modulo `2`. That class holds a lone monomial.
-/

open Polynomial Finset

namespace Quinary

/-- **Gap on a circle.** A nonempty set `S` of residues modulo `v` with `B · |S| < v` has an
element `x` such that none of `x - 1, …, x - B` lies in `S`. -/
theorem exists_gap {v B : ℕ} [NeZero v] (S : Finset (ZMod v)) (hS : S.Nonempty)
    (hv : B * S.card < v) :
    ∃ x ∈ S, ∀ d : ℕ, 1 ≤ d → d ≤ B → x - (d : ZMod v) ∉ S := by
  by_contra hno
  push Not at hno
  have hcover : (univ : Finset (ZMod v)) ⊆
      S.biUnion (fun x => (range B).image (fun d : ℕ => x - (d : ZMod v))) := by
    intro z _
    obtain ⟨x, hx, hmin⟩ := S.exists_min_image (fun x => (x - z).val) hS
    rw [mem_biUnion]
    refine ⟨x, hx, mem_image.2 ⟨(x - z).val, ?_, by rw [ZMod.natCast_zmod_val]; ring⟩⟩
    rw [mem_range]
    by_contra hk
    push Not at hk
    obtain ⟨d, hd1, hdB, hy⟩ := hno x hx
    have hmin' := hmin _ hy
    have hlt := ZMod.val_lt (x - z)
    have heq : x - (d : ZMod v) - z = (((x - z).val - d : ℕ) : ZMod v) := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_zmod_val]; ring
    rw [heq, ZMod.val_cast_of_lt (by omega)] at hmin'
    omega
  have h1 := card_le_card hcover
  rw [card_univ, ZMod.card] at h1
  have h2 := card_biUnion_le (s := S)
    (t := fun x => (range B).image (fun d : ℕ => x - (d : ZMod v)))
  have h3 : ∑ x ∈ S, ((range B).image (fun d : ℕ => x - (d : ZMod v))).card ≤ ∑ _x ∈ S, B :=
    sum_le_sum fun x _ => card_image_le.trans (by rw [card_range])
  rw [sum_const, smul_eq_mul] at h3
  have : v ≤ S.card * B := h1.trans (h2.trans h3)
  rw [mul_comm] at this
  omega

/-- **A gap in the support of a factor of `X^m - 1`.** If `f h = X^m - 1` with
`deg f + deg h = m`, then after every exponent `a < deg f` of `f` (with `0 < a + deg h`) the next
one comes within `deg h` steps. -/
theorem support_gap {f h : ℤ[X]} {m a : ℕ} (hfh : f * h = X ^ m - 1)
    (hdeg : f.natDegree + h.natDegree = m) (hh : h ≠ 0) (ha : f.coeff a ≠ 0)
    (haf : a < f.natDegree) (hpos : 0 < a + h.natDegree) :
    ∃ b, a < b ∧ b ≤ a + h.natDegree ∧ f.coeff b ≠ 0 := by
  by_contra hno
  push Not at hno
  have hc : (f * h).coeff (a + h.natDegree) = (X ^ m - 1 : ℤ[X]).coeff (a + h.natDegree) := by
    rw [hfh]
  rw [coeff_mul, sum_eq_single (a, h.natDegree)] at hc
  · have hne1 : a + h.natDegree ≠ m := by omega
    have hne0 : a + h.natDegree ≠ 0 := by omega
    simp only [coeff_sub, coeff_X_pow, coeff_one, hne1, hne0, ite_false, sub_zero] at hc
    exact mul_ne_zero ha (leadingCoeff_ne_zero.2 hh) hc
  · rintro ⟨k, l⟩ hkl hne
    rw [HasAntidiagonal.mem_antidiagonal] at hkl
    by_cases hl : h.natDegree < l
    · rw [coeff_eq_zero_of_natDegree_lt hl, mul_zero]
    · have hk : a < k := by
        by_contra hk
        apply hne
        simp only [Prod.mk.injEq]
        omega
      rw [hno k hk (by omega), zero_mul]
  · intro hn
    exact absurd (by simp) hn

/-- Counting form of `support_gap`: a set of naturals containing `0`, in which every element
below `N` has a successor within `B` steps, has at least `(N + B)/B` elements up to `N`. -/
theorem card_of_gaps {S : Finset ℕ} {N B : ℕ} (h0 : 0 ∈ S)
    (hgap : ∀ a ∈ S, a < N → ∃ b ∈ S, a < b ∧ b ≤ a + B) :
    ∀ y ∈ S, y ≤ N → y + B ≤ B * (S.filter (· ≤ y)).card := by
  intro y
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    intro hy hyN
    rcases Nat.eq_zero_or_pos y with rfl | hypos
    · have : 1 ≤ (S.filter (· ≤ 0)).card :=
        card_pos.2 ⟨0, mem_filter.2 ⟨h0, le_refl 0⟩⟩
      nlinarith
    · have hT : (S.filter (· < y)).Nonempty := ⟨0, mem_filter.2 ⟨h0, hypos⟩⟩
      set y' := (S.filter (· < y)).max' hT with hy'
      have hy'mem := mem_filter.1 ((S.filter (· < y)).max'_mem hT)
      rw [← hy'] at hy'mem
      obtain ⟨b, hb, hb1, hb2⟩ := hgap y' hy'mem.1 (by omega)
      have hby : y ≤ b := by
        by_contra hlt
        push Not at hlt
        have := (S.filter (· < y)).le_max' b (mem_filter.2 ⟨hb, hlt⟩)
        rw [← hy'] at this
        omega
      have hih := ih y' hy'mem.2 hy'mem.1 (by omega)
      have hsub : insert y (S.filter (· ≤ y')) ⊆ S.filter (· ≤ y) := by
        intro z hz
        rw [mem_insert] at hz
        rcases hz with rfl | hz
        · exact mem_filter.2 ⟨hy, le_refl _⟩
        · have := mem_filter.1 hz
          exact mem_filter.2 ⟨this.1, by omega⟩
      have hnot : y ∉ S.filter (· ≤ y') := fun h => by
        have := (mem_filter.1 h).2
        omega
      have hcard := card_le_card hsub
      rw [card_insert_of_notMem hnot] at hcard
      have := Nat.mul_le_mul_left B hcard
      rw [Nat.mul_add, mul_one] at this
      omega

/-- If `f h = X^m - 1` with `deg f + deg h = m`, `f(0) ≠ 0` and `deg h ≥ 1`, then
`m ≤ deg h · |supp f|`. -/
theorem support_card {f h : ℤ[X]} {m : ℕ} (hfh : f * h = X ^ m - 1)
    (hdeg : f.natDegree + h.natDegree = m) (hh : h ≠ 0) (hH : 0 < h.natDegree)
    (h0 : f.coeff 0 ≠ 0) : m ≤ h.natDegree * f.support.card := by
  have hf : f ≠ 0 := fun hf => h0 (by rw [hf, coeff_zero])
  have key := card_of_gaps (S := f.support) (N := f.natDegree) (B := h.natDegree)
    (mem_support_iff.2 h0) (fun a ha haN => by
      obtain ⟨b, h1, h2, h3⟩ := support_gap hfh hdeg hh (mem_support_iff.1 ha) haN (by omega)
      exact ⟨b, mem_support_iff.2 h3, h1, h2⟩)
    f.natDegree (mem_support_iff.2 (leadingCoeff_ne_zero.2 hf)) (le_refl _)
  have := Nat.mul_le_mul_left h.natDegree (card_le_card (filter_subset (· ≤ f.natDegree) f.support))
  omega

/-- The threshold `T(m) = min(E |I|, D |J|)` of Theorem 1, with `D = φ(m)`, `E = m - D`,
`I = supp Φ_m` and `J = supp ψ_m`. -/
noncomputable def gapT (m : ℕ) : ℕ :=
  min ((m - m.totient) * (cyclotomic m ℤ).support.card) (m.totient * (psi m).support.card)

/-- `E |I| ≥ m` and `D |J| ≥ m`; in particular both exceed `max(D, E)`. -/
theorem support_card_bounds {m : ℕ} (hm : 2 ≤ m) :
    m ≤ (m - m.totient) * (cyclotomic m ℤ).support.card ∧
      m ≤ m.totient * (psi m).support.card := by
  have hm0 : 0 < m := by omega
  have hdeg := psi_natDegree hm0
  have hD := Nat.totient_pos.2 hm0
  have hDm := Nat.totient_lt m (by omega)
  have hE : (psi m).natDegree = m - m.totient := by omega
  constructor
  · have := support_card (cyclotomic_mul_psi hm0) (by rw [natDegree_cyclotomic]; omega)
      (psi_ne_zero hm0) (by omega)
      (by rw [cyclotomic_coeff_zero ℤ (by omega : 1 < m)]; exact one_ne_zero)
    rwa [hE] at this
  · have := support_card (f := psi m) (h := cyclotomic m ℤ)
      (by rw [mul_comm]; exact cyclotomic_mul_psi hm0) (by rw [natDegree_cyclotomic]; omega)
      (cyclotomic_ne_zero m ℤ) (by rw [natDegree_cyclotomic]; exact hD)
      (by rw [psi_coeff_zero hm]; exact neg_ne_zero.2 one_ne_zero)
    rwa [natDegree_cyclotomic] at this

/-- **Theorem 1, one parent.** Let `m ≥ 2`, `u ∤ m` and `v ∤ mu` be primes with `T(m) < v`. If
`Φ_{muv}` is flat, then `Φ_{mu}` has height at most `2`. -/
theorem parent_height_gap {m u v : ℕ} (hm : 2 ≤ m) (hu : u.Prime) (hdiv : ¬ u ∣ m)
    (hv : v.Prime) (hvdiv : ¬ v ∣ m * u) (hT : gapT m < v)
    (hflat : ∀ k, |(cyclotomic (m * u * v) ℤ).coeff k| ≤ 1) (k : ℕ) :
    |(cyclotomic (m * u) ℤ).coeff k| ≤ 2 := by
  have := Fact.mk hv
  have hm0 : 0 < m := by omega
  have hdeg := psi_natDegree hm0
  obtain ⟨hI, hJ⟩ := support_card_bounds hm
  have hu0 : (u : ZMod v) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => hvdiv (Dvd.dvd.mul_left h m)
  have hiD : ∀ i, (cyclotomic m ℤ).coeff i ≠ 0 → i ≤ m.totient := fun i hi => by
    have := le_natDegree_of_ne_zero hi
    rwa [natDegree_cyclotomic] at this
  have hjE : ∀ j, (psi m).coeff j ≠ 0 → j ≤ m - m.totient := fun j hj => by
    have := le_natDegree_of_ne_zero hj
    omega
  have hmodZ : ∀ a b : ℕ, a % v = b % v → (a : ZMod v) = b := fun a b h =>
    (ZMod.natCast_eq_natCast_iff' a b v).2 h
  have hmodN : ∀ a b : ℕ, a < v → b < v → (a : ZMod v) = b → a = b := fun a b ha hb h => by
    have := (ZMod.natCast_eq_natCast_iff' a b v).1 h
    rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  unfold gapT at hT
  rcases min_lt_iff.1 hT with hTI | hTJ
  · -- marks `u⁻¹ i`, `i ∈ I`, gap `E`; lone place `(i₀, 0)`
    set S := (cyclotomic m ℤ).support.image (fun i : ℕ => (u : ZMod v)⁻¹ * (i : ZMod v))
    have hS : S.Nonempty := ⟨_, mem_image_of_mem _ (mem_support_iff.2
      (by rw [cyclotomic_coeff_zero ℤ (by omega : 1 < m)]; exact one_ne_zero))⟩
    have hcard : (m - m.totient) * S.card < v :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ card_image_le) hTI
    obtain ⟨x, hx, hgap⟩ := exists_gap S hS hcard
    obtain ⟨i₀, hi₀, rfl⟩ := mem_image.1 hx
    have hi₀' := mem_support_iff.1 hi₀
    refine parent_height_place hm hu hdiv hv hvdiv hi₀' (j₀ := 0)
      (by rw [psi_coeff_zero hm]; exact neg_ne_zero.2 one_ne_zero) (fun i j hi hj hmod => ?_)
      hflat k
    have hz := hmodZ _ _ hmod
    push_cast at hz
    -- `u⁻¹ i = u⁻¹ i₀ - j`
    have hz' : (u : ZMod v)⁻¹ * i = (u : ZMod v)⁻¹ * i₀ - (j : ZMod v) := by
      have hz2 : (i : ZMod v) = i₀ - u * j := by linear_combination hz
      rw [hz2, mul_sub, ← mul_assoc, inv_mul_cancel₀ hu0, one_mul]
    have hj0 : j = 0 := by
      by_contra hj0
      exact hgap j (by omega) (hjE j hj) (hz' ▸ mem_image_of_mem _ (mem_support_iff.2 hi))
    subst hj0
    refine ⟨hmodN _ _ (by have := hiD i hi; omega) (by have := hiD i₀ hi₀'; omega) ?_, rfl⟩
    simpa using hz
  · -- marks `u j`, `j ∈ J`, gap `D`; lone place `(0, j₀)`
    set S := (psi m).support.image (fun j : ℕ => (u : ZMod v) * (j : ZMod v))
    have hS : S.Nonempty := ⟨_, mem_image_of_mem _ (mem_support_iff.2
      (by rw [psi_coeff_zero hm]; exact neg_ne_zero.2 one_ne_zero))⟩
    have hcard : m.totient * S.card < v :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ card_image_le) hTJ
    obtain ⟨x, hx, hgap⟩ := exists_gap S hS hcard
    obtain ⟨j₀, hj₀, rfl⟩ := mem_image.1 hx
    have hj₀' := mem_support_iff.1 hj₀
    refine parent_height_place hm hu hdiv hv hvdiv (i₀ := 0)
      (by rw [cyclotomic_coeff_zero ℤ (by omega : 1 < m)]; exact one_ne_zero) hj₀'
      (fun i j hi hj hmod => ?_) hflat k
    have hz := hmodZ _ _ hmod
    push_cast at hz
    have hz' : (u : ZMod v) * j = (u : ZMod v) * j₀ - (i : ZMod v) := by
      linear_combination hz
    have hi0 : i = 0 := by
      by_contra hi0
      exact hgap i (by omega) (hiD i hi) (hz' ▸ mem_image_of_mem _ (mem_support_iff.2 hj))
    subst hi0
    refine ⟨rfl, hmodN _ _ (by have := hjE j hj; omega) (by have := hjE j₀ hj₀'; omega) ?_⟩
    simp only [Nat.cast_zero, zero_add] at hz
    exact mul_left_cancel₀ hu0 hz

/-- A prime larger than three primes does not divide their product. -/
lemma not_dvd_three {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hps : p < s) (hqs : q < s) (hrs : r < s) : ¬ s ∣ p * q * r := by
  intro h
  rcases (Nat.Prime.dvd_mul hs).1 h with h | h
  · rcases (Nat.Prime.dvd_mul hs).1 h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hs hp).1 h) (by omega)
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hs hq).1 h) (by omega)
  · exact absurd ((Nat.prime_dvd_prime_iff_eq hs hr).1 h) (by omega)

/-- **Theorem 1 of the parent-step draft.** Let `p < q < r < s < t` be primes, `m = pqr` and
`Φ_{mst}` flat. If `T(m) < t` then `A(ms) ≤ 2`; if `T(m) < s` then `A(ms) ≤ 2` and `A(mt) ≤ 2`.
No spacing condition and no relation between `m` and `s` is assumed. -/
theorem parents_gap {p q r s t : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (ht : t.Prime) (hpq : p < q) (hqr : q < r) (hrs : r < s) (hst : s < t)
    (hflat : ∀ k, |(cyclotomic (p * q * r * s * t) ℤ).coeff k| ≤ 1) :
    (gapT (p * q * r) < t → ∀ k, |(cyclotomic (p * q * r * s) ℤ).coeff k| ≤ 2) ∧
    (gapT (p * q * r) < s → (∀ k, |(cyclotomic (p * q * r * s) ℤ).coeff k| ≤ 2) ∧
      ∀ k, |(cyclotomic (p * q * r * t) ℤ).coeff k| ≤ 2) := by
  have hm : 2 ≤ p * q * r := by
    have := hp.two_le; have := hq.two_le; have := hr.two_le
    exact le_trans (by omega) (Nat.le_mul_of_pos_left _ (by positivity) : r ≤ p * q * r) |>.trans' (by omega)
  have hsm : ¬ s ∣ p * q * r := not_dvd_three hp hq hr hs (by omega) (by omega) hrs
  have htm : ¬ t ∣ p * q * r := not_dvd_three hp hq hr ht (by omega) (by omega) (by omega)
  have htms : ¬ t ∣ p * q * r * s := by
    intro h
    rcases (Nat.Prime.dvd_mul ht).1 h with h | h
    · exact htm h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq ht hs).1 h) (by omega)
  have hsmt : ¬ s ∣ p * q * r * t := by
    intro h
    rcases (Nat.Prime.dvd_mul hs).1 h with h | h
    · exact hsm h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hs ht).1 h) (by omega)
  have hflat' : ∀ k, |(cyclotomic (p * q * r * t * s) ℤ).coeff k| ≤ 1 := by
    rw [mul_right_comm (p * q * r) t s]; exact hflat
  have hS : gapT (p * q * r) < t → ∀ k, |(cyclotomic (p * q * r * s) ℤ).coeff k| ≤ 2 :=
    fun hT => parent_height_gap hm hs hsm ht htms hT hflat
  refine ⟨hS, fun hT => ⟨hS (by omega), parent_height_gap hm ht htm hs hsmt hT hflat'⟩⟩

/-! ### The parity test for `L < 2t` -/

/-- Below `t` (and below `M`), `ψ_M` agrees with `-Φ_{Mt}`. -/
lemma psi_coeff_low {M t x : ℕ} (hM : 2 ≤ M) (ht : t.Prime) (htM : ¬ t ∣ M) (hx : x < t)
    (hxM : x < M) : (psi M).coeff x = - (cyclotomic (M * t) ℤ).coeff x := by
  have hM0 : 0 < M := by omega
  have hAB : cyclotomic (M * t) ℤ * (X ^ M - 1) = expand ℤ t (cyclotomic M ℤ) * psi M := by
    rw [cyclotomic_expand_eq_cyclotomic_mul ht htM, ← cyclotomic_mul_psi hM0]
    ring
  have h := congrArg (fun f => f.coeff x) hAB
  simp only [mul_sub, mul_one, coeff_sub, coeff_mul_X_pow'] at h
  rw [coeff_expand_mul_low hx, cyclotomic_coeff_zero ℤ (by omega : 1 < M), one_mul,
    if_neg (by omega : ¬ M ≤ x)] at h
  linarith

/-- If `deg ψ_M < 2t` and `t ∤ M`, some class `{x, x + t}` modulo `t` has an odd coefficient
sum. -/
lemma exists_odd_class {M t : ℕ} (hM : 2 ≤ M) (ht : t.Prime) (htM : ¬ t ∣ M)
    (hL : (psi M).natDegree < 2 * t) :
    ∃ x < t, Odd ((psi M).coeff x + (psi M).coeff (x + t)) := by
  by_contra hno
  push Not at hno
  have hM0 : 0 < M := by omega
  have ht0 := ht.pos
  set φ2 := Int.castRingHom (ZMod 2)
  set P := (psi M).map φ2
  set Q : (ZMod 2)[X] := ∑ x ∈ range t, C (φ2 ((psi M).coeff (x + t))) * X ^ x
  have hQ : ∀ n, Q.coeff n = if n < t then φ2 ((psi M).coeff (n + t)) else 0 := by
    intro n
    simp only [Q, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [sum_ite_eq (range t) n]
    simp [mem_range]
  have hPQ : P = (X ^ t - 1) * Q := by
    ext n
    rw [sub_mul, one_mul, coeff_sub, coeff_X_pow_mul', coeff_map]
    by_cases hn : n < t
    · rw [if_neg (by omega), hQ n, if_pos hn, zero_sub]
      obtain ⟨c, hc⟩ := hno n hn
      have h0 : φ2 ((psi M).coeff n) + φ2 ((psi M).coeff (n + t)) = 0 := by
        rw [← map_add, hc, map_add]
        generalize φ2 c = z
        fin_cases z <;> decide
      exact eq_neg_of_add_eq_zero_left h0
    · rw [if_pos (by omega), hQ n, if_neg hn, sub_zero, hQ (n - t)]
      by_cases hn2 : n - t < t
      · rw [if_pos hn2, Nat.sub_add_cancel (by omega)]
      · rw [if_neg hn2, coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
  -- `X^t - 1` divides `X^M - 1` over `ZMod 2`
  have hdvd : (X ^ t - 1 : (ZMod 2)[X]) ∣ X ^ M - 1 := by
    have h := congrArg (Polynomial.map φ2) (cyclotomic_mul_psi hM0)
    rw [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_one] at h
    rw [← h]
    rw [show (psi M).map φ2 = P from rfl, hPQ]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have hk : (X ^ t - 1 : (ZMod 2)[X]) ∣ X ^ (t * (M / t)) - 1 := by
    have := sub_dvd_pow_sub_pow (X ^ t : (ZMod 2)[X]) 1 (M / t)
    rwa [one_pow, ← pow_mul] at this
  have hr : (X ^ t - 1 : (ZMod 2)[X]) ∣ X ^ (M % t) - 1 := by
    have hsplit : (X ^ (M % t) - 1 : (ZMod 2)[X])
        = (X ^ M - 1) - X ^ (M % t) * (X ^ (t * (M / t)) - 1) := by
      have hX : (X : (ZMod 2)[X]) ^ M = X ^ (M % t) * X ^ (t * (M / t)) := by
        rw [← pow_add, Nat.mod_add_div]
      rw [hX]
      ring
    rw [hsplit]
    exact dvd_sub hdvd (dvd_mul_of_dvd_right hk _)
  have hpos : 0 < M % t := Nat.pos_of_ne_zero fun h => htM (Nat.dvd_of_mod_eq_zero h)
  have hne : (X ^ (M % t) - 1 : (ZMod 2)[X]) ≠ 0 := by
    intro h
    have := congrArg (fun f => f.coeff (M % t)) h
    have hne0 : M % t ≠ 0 := by omega
    simp [coeff_one, hne0] at this
  have hdeg := natDegree_le_of_dvd hr hne
  have e1 : (X ^ t - 1 : (ZMod 2)[X]).natDegree = t := by
    rw [show (X ^ t - 1 : (ZMod 2)[X]) = X ^ t - C 1 by simp, natDegree_X_pow_sub_C]
  have e2 : (X ^ (M % t) - 1 : (ZMod 2)[X]).natDegree = M % t := by
    rw [show (X ^ (M % t) - 1 : (ZMod 2)[X]) = X ^ (M % t) - C 1 by simp, natDegree_X_pow_sub_C]
  have := Nat.mod_lt M ht0
  omega

/-- **The parity test (one parent).** Let `M ≥ 2` and `t ∤ M` prime with
`deg ψ_M = M - φ(M) < 2t`. If `Φ_{Mt}` is flat, then `Φ_M` has height at most `2`. -/
theorem parent_height_parity {M t : ℕ} (hM : 2 ≤ M) (ht : t.Prime) (htM : ¬ t ∣ M)
    (hL : (psi M).natDegree < 2 * t)
    (hflat : ∀ k, |(cyclotomic (M * t) ℤ).coeff k| ≤ 1) (k : ℕ) :
    |(cyclotomic M ℤ).coeff k| ≤ 2 := by
  have hM0 : 0 < M := by omega
  have hLM := psi_natDegree_lt hM0
  set L := (psi M).natDegree with hLdef
  -- every coefficient of `ψ_M` has size at most `1`
  have hsmall : ∀ y, |(psi M).coeff y| ≤ 1 := by
    intro y
    by_cases hyL : y ≤ L
    · by_cases hyt : y < t
      · rw [psi_coeff_low hM ht htM hyt (by omega), abs_neg]; exact hflat y
      · have h := psi_coeff_symm hM hyL
        rw [← hLdef] at h
        rw [show (psi M).coeff y = - (psi M).coeff (L - y) by rw [h]; ring, abs_neg,
          psi_coeff_low hM ht htM (by omega) (by omega), abs_neg]
        exact hflat _
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp
  obtain ⟨x, hxt, hodd⟩ := exists_odd_class hM ht htM hL
  set a := (psi M).coeff x
  set b := (psi M).coeff (x + t)
  have ha := abs_le.1 (hsmall x)
  have hb := abs_le.1 (hsmall (x + t))
  -- exactly one of `a`, `b` is nonzero
  have hone : (a ≠ 0 ∧ b = 0) ∨ (a = 0 ∧ b ≠ 0) := by
    obtain ⟨c, hc⟩ := hodd
    have : a = -1 ∨ a = 0 ∨ a = 1 := by omega
    have : b = -1 ∨ b = 0 ∨ b = 1 := by omega
    omega
  have hcls : ∀ h, (psi M).coeff h ≠ 0 → h % t = x → h = x ∨ h = x + t := by
    intro h hh hmod
    have hhL : h ≤ L := le_natDegree_of_ne_zero hh
    rcases Nat.lt_or_ge h t with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt] at hmod; left; exact hmod
    · rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at hmod
      right; omega
  -- the lone exponent `e`
  obtain ⟨e, he, hc, halone⟩ : ∃ e, e % t = x ∧ (psi M).coeff e ≠ 0 ∧
      ∀ h, (psi M).coeff h ≠ 0 → h % t = e % t → h = e := by
    rcases hone with ⟨ha0, hb0⟩ | ⟨ha0, hb0⟩
    · refine ⟨x, Nat.mod_eq_of_lt hxt, ha0, fun h hh hmod => ?_⟩
      rw [Nat.mod_eq_of_lt hxt] at hmod
      rcases hcls h hh hmod with rfl | rfl
      · rfl
      · exact absurd hb0 hh
    · have hxt' : (x + t) % t = x := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hxt]
      refine ⟨x + t, hxt', hb0, fun h hh hmod => ?_⟩
      rw [hxt'] at hmod
      rcases hcls h hh hmod with rfl | rfl
      · exact absurd ha0 hh
      · rfl
  have h := coeff_parent_lone hM0 ht htM halone k
  set c := (psi M).coeff e
  have h1 := hflat (e + t * k)
  have h2 := hflat (e + t * k - M)
  have hd : |c * (cyclotomic M ℤ).coeff k| ≤ 2 := by
    rw [h]
    split_ifs
    · calc _ ≤ |(cyclotomic (M * t) ℤ).coeff (e + t * k - M)|
              + |(cyclotomic (M * t) ℤ).coeff (e + t * k)| := abs_sub _ _
        _ ≤ 2 := by linarith
    · rw [zero_sub, abs_neg]; linarith
  have hc1 : 1 ≤ |c| := Int.one_le_abs hc
  rw [abs_mul] at hd
  nlinarith [abs_nonneg ((cyclotomic M ℤ).coeff k)]

/-- `ms - φ(ms) = (m - φ(m)) s + φ(m)` for a prime `s ∤ m`. -/
lemma sub_totient_mul_prime {m s : ℕ} (hs : s.Prime) (hsm : ¬ s ∣ m) :
    m * s - (m * s).totient = (m - m.totient) * s + m.totient := by
  have hcop : Nat.Coprime m s := Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hs).2 hsm)
  rw [Nat.totient_mul hcop, Nat.totient_prime hs]
  obtain ⟨E, hE⟩ : ∃ E, m = m.totient + E := ⟨m - m.totient, by have := Nat.totient_le m; omega⟩
  obtain ⟨s', hs'⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by have := hs.two_le; omega⟩
  set D := m.totient
  rw [hs', Nat.add_sub_cancel, show m - D = E by omega, hE,
    show (D + E) * (s' + 1) = D * s' + (E * (s' + 1) + D) by ring, Nat.add_sub_cancel_left]

/-- **The parity test for five primes.** Let `p < q < r < s < t` be primes, `m = pqr`,
`D = φ(m)`, `E = m - D` and `L = E s + D`. If `L < 2t` and `Φ_{mst}` is flat, then
`A(ms) ≤ 2`. There is no condition on `s`. -/
theorem parent_parity_five {p q r s t : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (ht : t.Prime) (hpq : p < q) (hqr : q < r) (hrs : r < s) (hst : s < t)
    (hL : (p * q * r - (p * q * r).totient) * s + (p * q * r).totient < 2 * t)
    (hflat : ∀ k, |(cyclotomic (p * q * r * s * t) ℤ).coeff k| ≤ 1) (k : ℕ) :
    |(cyclotomic (p * q * r * s) ℤ).coeff k| ≤ 2 := by
  have hm0 : 0 < p * q * r := by have := hp.pos; have := hq.pos; have := hr.pos; positivity
  have hsm : ¬ s ∣ p * q * r := not_dvd_three hp hq hr hs (by omega) (by omega) hrs
  have htm : ¬ t ∣ p * q * r := not_dvd_three hp hq hr ht (by omega) (by omega) (by omega)
  have htms : ¬ t ∣ p * q * r * s := by
    intro h
    rcases (Nat.Prime.dvd_mul ht).1 h with h | h
    · exact htm h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq ht hs).1 h) (by omega)
  have hM : 2 ≤ p * q * r * s := by
    have := hs.two_le
    exact le_trans this (Nat.le_mul_of_pos_left s hm0)
  have hdeg := psi_natDegree (by omega : 0 < p * q * r * s)
  have hid := sub_totient_mul_prime (m := p * q * r) hs hsm
  exact parent_height_parity hM ht htms (by omega) hflat k

end Quinary
