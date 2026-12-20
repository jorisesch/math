import Math.NumberTheory.Cyclotomic.Quinary.Inherit

/-!
# The height of a parent is at most twice the height of the child

Let `v` be a prime not dividing `n`, with `v > n - φ(n)`. From
`Φ_{nv}(X) (X^n - 1) = Φ_n(X^v) ψ_n(X)` and `deg ψ_n = n - φ(n) < v`, comparing the
coefficients of `X^{vi}` gives

  `a_n(i) = a_{nv}(vi) - a_{nv}(vi - n)`.

So every coefficient of `Φ_n` is a difference of two coefficients of `Φ_{nv}`: if `Φ_{nv}`
is flat then `Φ_n` has height at most `2`. For five primes: if `Φ_pqrs` has a coefficient of
absolute value at least `3`, then `Φ_pqrst` is not flat for every prime
`t > pqrs - φ(pqrs)`, whatever the residue of `t`.

The idea of using this identity as a necessary condition for flatness is due to a model of
OpenAI (posted at Café Galois); the formalization is ours.
-/

open Polynomial Finset

namespace Quinary

/-- `a_n(i) = a_{nv}(vi) - a_{nv}(vi - n)` when `v > deg ψ_n`. -/
theorem coeff_parent {n v : ℕ} (hn : 2 ≤ n) (hv : v.Prime) (hdiv : ¬ v ∣ n)
    (hdeg : n < v + n.totient) (i : ℕ) :
    (cyclotomic n ℤ).coeff i
      = (cyclotomic (n * v) ℤ).coeff (v * i)
        - (if n ≤ v * i then (cyclotomic (n * v) ℤ).coeff (v * i - n) else 0) := by
  have hn0 : 0 < n := by omega
  have hAB : cyclotomic (n * v) ℤ * (X ^ n - 1) = expand ℤ v (cyclotomic n ℤ) * psi n := by
    rw [cyclotomic_expand_eq_cyclotomic_mul hv hdiv, ← cyclotomic_mul_psi hn0]
    ring
  have hψdeg : (psi n).natDegree < v := by
    have := psi_natDegree hn0
    omega
  have h := congrArg (fun f => f.coeff (v * i)) hAB
  simp only [mul_sub, mul_one, coeff_sub, coeff_mul_X_pow'] at h
  rw [coeff_expand_mul hv.pos _ _ (le_refl (v * i)), sum_eq_single i] at h
  · rw [if_pos le_rfl, Nat.sub_self, psi_coeff_zero hn] at h
    linarith
  · intro j _ hj
    split_ifs with hle
    · have hji : j < i := lt_of_le_of_ne (Nat.le_of_mul_le_mul_left hle hv.pos) hj
      have : v ≤ v * i - v * j := by
        rw [← Nat.mul_sub]
        exact Nat.le_mul_of_pos_right v (by omega)
      have hz : (psi n).coeff (v * i - v * j) = 0 :=
        coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hz, mul_zero]
    · rfl
  · intro hi
    exact absurd (mem_range.2 (by
      have : i ≤ v * i := Nat.le_mul_of_pos_left i hv.pos
      omega)) hi

/-- If `Φ_{nv}` is flat and `v > n - φ(n)`, then `Φ_n` has height at most `2`. -/
theorem parent_height {n v : ℕ} (hn : 2 ≤ n) (hv : v.Prime) (hdiv : ¬ v ∣ n)
    (hdeg : n < v + n.totient)
    (hflat : ∀ k, |(cyclotomic (n * v) ℤ).coeff k| ≤ 1) (i : ℕ) :
    |(cyclotomic n ℤ).coeff i| ≤ 2 := by
  rw [coeff_parent hn hv hdiv hdeg i]
  have h1 := hflat (v * i)
  split_ifs
  · have h2 := hflat (v * i - n)
    rw [abs_le] at *
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · rw [abs_le] at *
    constructor <;> linarith [h1.1, h1.2]

/-- If `Φ_pqrs` has a coefficient of absolute value at least `3`, then `Φ_pqrst` is not flat
for every prime `t > pqrs - φ(pqrs)`. No congruence condition on `t`. -/
theorem not_flat_of_parent {p q r s t i : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (ht : t.Prime) (hpq : p < q) (hqr : q < r) (hrs : r < s) (hst : s < t)
    (hbig : p * q * r * s < t + (p * q * r * s).totient)
    (h3 : 3 ≤ |(cyclotomic (p * q * r * s) ℤ).coeff i|) :
    ¬ ∀ k, |(cyclotomic (p * q * r * s * t) ℤ).coeff k| ≤ 1 := by
  intro hflat
  have htdiv : ¬ t ∣ p * q * r * s := by
    intro h
    rcases (Nat.Prime.dvd_mul ht).1 h with h | h
    · exact not_dvd_of_prime_gt hp hq hr ht (by omega) (by omega) (by omega) h
    · exact absurd (Nat.le_of_dvd hs.pos h) (by omega)
  have hM : 2 ≤ p * q * r * s :=
    calc 2 ≤ p := hp.two_le
      _ ≤ p * q := Nat.le_mul_of_pos_right p hq.pos
      _ ≤ p * q * r := Nat.le_mul_of_pos_right _ hr.pos
      _ ≤ p * q * r * s := Nat.le_mul_of_pos_right _ hs.pos
  have := parent_height hM ht htdiv hbig hflat i
  omega

/-! ## The two-sided version

For `n = m u` the support of `ψ_n = Φ_m(X) ψ_m(X^u)` lies in `{u k + b : k ≤ E, b ≤ D}` with
`D = φ(m)`, `E = m - D`. If `v > 2 D E` then one of the positions `0`, `D` is the only point of
the support in its residue class modulo `v`, and the comparison of coefficients works at that
position. So `v > deg ψ_n` is not needed: `u > D` and `v > 2 D E` suffice. -/

/-- Support of `ψ_{mu}`. -/
lemma psi_mul_support {m u h : ℕ} (hm : 0 < m) (hu : u.Prime) (hdiv : ¬ u ∣ m)
    (hh : (psi (m * u)).coeff h ≠ 0) :
    ∃ k b, k + m.totient ≤ m ∧ b ≤ m.totient ∧ h = u * k + b := by
  rw [psi_mul_prime hm hu hdiv, mul_comm, coeff_expand_mul hu.pos _ _ (le_refl h)] at hh
  obtain ⟨j, _, hj⟩ := exists_ne_zero_of_sum_ne_zero hh
  split_ifs at hj with hle
  · have h1 : (psi m).coeff j ≠ 0 := left_ne_zero_of_mul hj
    have h2 : (cyclotomic m ℤ).coeff (h - u * j) ≠ 0 := right_ne_zero_of_mul hj
    have hj1 : j ≤ (psi m).natDegree := le_natDegree_of_ne_zero h1
    have hb : h - u * j ≤ (cyclotomic m ℤ).natDegree := le_natDegree_of_ne_zero h2
    rw [natDegree_cyclotomic] at hb
    have := psi_natDegree hm
    exact ⟨j, h - u * j, by omega, hb, by omega⟩
  · exact absurd rfl hj

/-- `ψ_{mu}(D) = -1` for `D = φ(m) < u`. -/
lemma psi_mul_coeff_totient {m u : ℕ} (hm : 2 ≤ m) (hu : u.Prime) (hdiv : ¬ u ∣ m)
    (hD : m.totient < u) : (psi (m * u)).coeff m.totient = -1 := by
  rw [psi_mul_prime (by omega) hu hdiv, mul_comm,
    coeff_expand_mul hu.pos _ _ (le_refl m.totient), sum_eq_single 0]
  · rw [if_pos (by omega), Nat.mul_zero, Nat.sub_zero, psi_coeff_zero hm,
      ← natDegree_cyclotomic m ℤ, (cyclotomic.monic m ℤ).coeff_natDegree]
    ring
  · intro j _ hj
    rw [if_neg]
    intro hle
    have : u ≤ u * j := Nat.le_mul_of_pos_right u (by omega)
    omega
  · intro h0
    exact absurd (mem_range.2 (by omega)) h0

/-- One of the positions `0`, `φ(m)` is alone in its class modulo `v` in the support of
`ψ_{mu}`. -/
lemma psi_mul_alone {m u v : ℕ} (hm : 2 ≤ m) (hu : u.Prime) (hdiv : ¬ u ∣ m)
    (hv : v.Prime) (hvu : v ≠ u) (hD : m.totient < u)
    (hbig : 2 * m.totient * (m - m.totient) < v) :
    ∃ e, (e = 0 ∨ e = m.totient) ∧
      ∀ h d, (psi (m * u)).coeff h ≠ 0 → h = e + v * d → d = 0 := by
  have hm0 : 0 < m := by omega
  have hDpos : 0 < m.totient := Nat.totient_pos.2 hm0
  by_contra hcon
  push_neg at hcon
  obtain ⟨h1, d1, hh1, he1, hd1⟩ := hcon 0 (Or.inl rfl)
  obtain ⟨h2, d2, hh2, he2, hd2⟩ := hcon m.totient (Or.inr rfl)
  obtain ⟨k, b, hk, hb, hkb⟩ := psi_mul_support hm0 hu hdiv hh1
  obtain ⟨l, c, hl, hc, hlc⟩ := psi_mul_support hm0 hu hdiv hh2
  set D := m.totient with hDdef
  have hEv : m - D < v := by
    have : m - D ≤ 2 * D * (m - D) := by
      calc m - D = 1 * (m - D) := (one_mul _).symm
        _ ≤ 2 * D * (m - D) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hDv : D < v := by
    have : D ≤ 2 * D * (m - D) := by
      have hE : 1 ≤ m - D := by
        have := Nat.totient_lt m (by omega)
        omega
      calc D = D * 1 := (mul_one _).symm
        _ ≤ D * (m - D) := Nat.mul_le_mul_left _ hE
        _ ≤ 2 * D * (m - D) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hvd1 : v ≤ v * d1 := Nat.le_mul_of_pos_right v (by omega)
  have hvd2 : v ≤ v * d2 := Nat.le_mul_of_pos_right v (by omega)
  have hk1 : 1 ≤ k := by
    by_contra h0
    have : k = 0 := by omega
    subst this
    omega
  have hl1 : 1 ≤ l := by
    by_contra h0
    have : l = 0 := by omega
    subst this
    omega
  -- the key divisibility, in ℤ
  have e1 : (u : ℤ) * k + b = v * d1 := by exact_mod_cast (by omega : u * k + b = v * d1)
  have e2 : (u : ℤ) * l + c = D + v * d2 := by exact_mod_cast (by omega : u * l + c = D + v * d2)
  have hT : (l : ℤ) * b + k * ((D : ℤ) - c) = v * ((l : ℤ) * d1 - k * d2) := by
    linear_combination (l : ℤ) * e1 - (k : ℤ) * e2
  have hb0 : (0 : ℤ) ≤ (l : ℤ) * b := by positivity
  have hc0 : (0 : ℤ) ≤ (k : ℤ) * ((D : ℤ) - c) := by
    have : (c : ℤ) ≤ D := by exact_mod_cast hc
    exact mul_nonneg (by positivity) (by linarith)
  have hE : (0 : ℤ) ≤ ((m - D : ℕ) : ℤ) := by positivity
  have hlb : (l : ℤ) * b ≤ ((m - D : ℕ) : ℤ) * D := by
    have h1 : (l : ℤ) ≤ ((m - D : ℕ) : ℤ) := by exact_mod_cast (by omega : l ≤ m - D)
    have h2 : (b : ℤ) ≤ D := by exact_mod_cast hb
    exact mul_le_mul h1 h2 (by positivity) hE
  have hkc : (k : ℤ) * ((D : ℤ) - c) ≤ ((m - D : ℕ) : ℤ) * D := by
    have h1 : (k : ℤ) ≤ ((m - D : ℕ) : ℤ) := by exact_mod_cast (by omega : k ≤ m - D)
    have h2 : (D : ℤ) - c ≤ D := by linarith [show (0 : ℤ) ≤ c by positivity]
    have h3 : (0 : ℤ) ≤ (D : ℤ) - c := by
      have : (c : ℤ) ≤ D := by exact_mod_cast hc
      linarith
    exact mul_le_mul h1 h2 h3 hE
  have hvbig : (2 : ℤ) * D * ((m - D : ℕ) : ℤ) < v := by exact_mod_cast hbig
  have hz : (l : ℤ) * d1 - k * d2 = 0 := by
    have hv0 : (0 : ℤ) < v := by exact_mod_cast hv.pos
    by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have : (v : ℤ) * ((l : ℤ) * d1 - k * d2) ≤ v * (-1) :=
        mul_le_mul_of_nonneg_left (by omega) hv0.le
      linarith
    · have : (v : ℤ) * 1 ≤ v * ((l : ℤ) * d1 - k * d2) :=
        mul_le_mul_of_nonneg_left (by omega) hv0.le
      nlinarith
  rw [hz, mul_zero] at hT
  have hlb0 : (l : ℤ) * b = 0 := by linarith
  have hb' : b = 0 := by
    have : l * b = 0 := by exact_mod_cast hlb0
    rcases Nat.mul_eq_zero.1 this with h | h
    · omega
    · exact h
  subst hb'
  -- now `u k = v d1`, so `v ∣ k`
  have hdvd : v ∣ u * k := ⟨d1, by omega⟩
  rcases (Nat.Prime.dvd_mul hv).1 hdvd with h | h
  · exact hvu ((Nat.prime_dvd_prime_iff_eq hv hu).1 h)
  · have := Nat.le_of_dvd (by omega) h
    omega

/-- The two-sided coefficient identity: for a suitable `e ∈ {0, φ(m)}`,
`a_{mu}(i) = a_{muv}(e + vi) - a_{muv}(e + vi - mu)`. -/
theorem coeff_parent_two {m u v : ℕ} (hm : 2 ≤ m) (hu : u.Prime) (hdiv : ¬ u ∣ m)
    (hv : v.Prime) (hvdiv : ¬ v ∣ m * u) (hD : m.totient < u)
    (hbig : 2 * m.totient * (m - m.totient) < v) :
    ∃ e, ∀ i, (cyclotomic (m * u) ℤ).coeff i
      = (cyclotomic (m * u * v) ℤ).coeff (e + v * i)
        - (if m * u ≤ e + v * i then (cyclotomic (m * u * v) ℤ).coeff (e + v * i - m * u)
            else 0) := by
  have hvu : v ≠ u := by
    rintro rfl
    exact hvdiv (Dvd.intro_left m rfl)
  obtain ⟨e, he, halone⟩ := psi_mul_alone hm hu hdiv hv hvu hD hbig
  have hn0 : 0 < m * u := Nat.mul_pos (by omega) hu.pos
  have hn2 : 2 ≤ m * u := le_trans hm (Nat.le_mul_of_pos_right m hu.pos)
  have hψe : (psi (m * u)).coeff e = -1 := by
    rcases he with rfl | rfl
    · exact psi_coeff_zero hn2
    · exact psi_mul_coeff_totient hm hu hdiv hD
  refine ⟨e, fun i => ?_⟩
  have hAB : cyclotomic (m * u * v) ℤ * (X ^ (m * u) - 1)
      = expand ℤ v (cyclotomic (m * u) ℤ) * psi (m * u) := by
    rw [cyclotomic_expand_eq_cyclotomic_mul hv hvdiv, ← cyclotomic_mul_psi hn0]
    ring
  have h := congrArg (fun f => f.coeff (e + v * i)) hAB
  simp only [mul_sub, mul_one, coeff_sub, coeff_mul_X_pow'] at h
  rw [coeff_expand_mul hv.pos _ _ (le_refl (e + v * i)), sum_eq_single i] at h
  · rw [if_pos (show v * i ≤ e + v * i by omega), show e + v * i - v * i = e by omega, hψe] at h
    split_ifs at h ⊢ <;> linarith
  · intro j _ hj
    split_ifs with hle
    · by_cases hz : (psi (m * u)).coeff (e + v * i - v * j) = 0
      · rw [hz, mul_zero]
      · exfalso
        have hji : j ≤ i := by
          by_contra hgt
          have hgt' : i + 1 ≤ j := by omega
          have : v * (i + 1) ≤ v * j := Nat.mul_le_mul_left v hgt'
          have hev : e < v := by
            have hsupp := le_natDegree_of_ne_zero hz
            -- `e ≤ φ(m) < v`
            have hDv : m.totient < v := by
              have hDpos : 0 < m.totient := Nat.totient_pos.2 (by omega)
              have hE : 1 ≤ m - m.totient := by
                have := Nat.totient_lt m (by omega)
                omega
              have : m.totient ≤ 2 * m.totient * (m - m.totient) := by
                calc m.totient = m.totient * 1 := (mul_one _).symm
                  _ ≤ m.totient * (m - m.totient) := Nat.mul_le_mul_left _ hE
                  _ ≤ 2 * m.totient * (m - m.totient) := Nat.mul_le_mul_right _ (by omega)
              omega
            rcases he with rfl | rfl <;> omega
          rw [Nat.mul_add, Nat.mul_one] at this
          omega
        have hd := halone (e + v * i - v * j) (i - j) hz (by
          rw [Nat.mul_sub]
          have : v * j ≤ v * i := Nat.mul_le_mul_left v hji
          omega)
        omega
    · rfl
  · intro hi
    exact absurd (mem_range.2 (by
      have : i ≤ v * i := Nat.le_mul_of_pos_left i hv.pos
      omega)) hi

/-- Two-sided height bound: if `Φ_{muv}` is flat, `u > φ(m)` and `v > 2 φ(m) (m - φ(m))`,
then `Φ_{mu}` has height at most `2`. -/
theorem parent_height_two {m u v : ℕ} (hm : 2 ≤ m) (hu : u.Prime) (hdiv : ¬ u ∣ m)
    (hv : v.Prime) (hvdiv : ¬ v ∣ m * u) (hD : m.totient < u)
    (hbig : 2 * m.totient * (m - m.totient) < v)
    (hflat : ∀ k, |(cyclotomic (m * u * v) ℤ).coeff k| ≤ 1) (i : ℕ) :
    |(cyclotomic (m * u) ℤ).coeff i| ≤ 2 := by
  obtain ⟨e, he⟩ := coeff_parent_two hm hu hdiv hv hvdiv hD hbig
  rw [he i]
  have h1 := hflat (e + v * i)
  split_ifs
  · have h2 := hflat (e + v * i - m * u)
    rw [abs_le] at *
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · rw [abs_le] at *
    constructor <;> linarith [h1.1, h1.2]

/-- **Two-sided height obstruction for five primes.** Let `m = pqr`, `D = φ(m)`,
`E = m - D`, and `s > 2 D E`. If `Φ_pqrst` is flat, then both `Φ_pqrs` and `Φ_pqrt` have
height at most `2`. -/
theorem quinary_parents {p q r s t : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (ht : t.Prime) (hpq : p < q) (hqr : q < r) (hrs : r < s) (hst : s < t)
    (hbig : 2 * (p * q * r).totient * (p * q * r - (p * q * r).totient) < s)
    (hflat : ∀ k, |(cyclotomic (p * q * r * s * t) ℤ).coeff k| ≤ 1) :
    (∀ i, |(cyclotomic (p * q * r * s) ℤ).coeff i| ≤ 2) ∧
      (∀ i, |(cyclotomic (p * q * r * t) ℤ).coeff i| ≤ 2) := by
  have hM : 2 ≤ p * q * r :=
    calc 2 ≤ p := hp.two_le
      _ ≤ p * q := Nat.le_mul_of_pos_right p hq.pos
      _ ≤ p * q * r := Nat.le_mul_of_pos_right _ hr.pos
  have hsdiv : ¬ s ∣ p * q * r := not_dvd_of_prime_gt hp hq hr hs (by omega) (by omega) hrs
  have htdiv : ¬ t ∣ p * q * r :=
    not_dvd_of_prime_gt hp hq hr ht (by omega) (by omega) (by omega)
  have htdiv' : ¬ t ∣ p * q * r * s := by
    intro h
    rcases (Nat.Prime.dvd_mul ht).1 h with h | h
    · exact htdiv h
    · exact absurd (Nat.le_of_dvd hs.pos h) (by omega)
  have hsdiv' : ¬ s ∣ p * q * r * t := by
    intro h
    rcases (Nat.Prime.dvd_mul hs).1 h with h | h
    · exact hsdiv h
    · exact hst.ne ((Nat.prime_dvd_prime_iff_eq hs ht).1 h)
  have hDs : (p * q * r).totient < s := by
    have hDpos : 0 < (p * q * r).totient := Nat.totient_pos.2 (by omega)
    have hE : 1 ≤ p * q * r - (p * q * r).totient := by
      have := Nat.totient_lt (p * q * r) (by omega)
      omega
    have : (p * q * r).totient
        ≤ 2 * (p * q * r).totient * (p * q * r - (p * q * r).totient) := by
      calc (p * q * r).totient = (p * q * r).totient * 1 := (mul_one _).symm
        _ ≤ (p * q * r).totient * (p * q * r - (p * q * r).totient) :=
            Nat.mul_le_mul_left _ hE
        _ ≤ 2 * (p * q * r).totient * (p * q * r - (p * q * r).totient) :=
            Nat.mul_le_mul_right _ (by omega)
    omega
  refine ⟨fun i => parent_height_two hM hs hsdiv ht htdiv' hDs (lt_trans hbig hst) hflat i, fun i => ?_⟩
  have hflat' : ∀ k, |(cyclotomic (p * q * r * t * s) ℤ).coeff k| ≤ 1 := by
    rw [mul_right_comm (p * q * r) t s]
    exact hflat
  exact parent_height_two hM ht htdiv hs hsdiv' (lt_trans hDs hst) hbig hflat' i

end Quinary
