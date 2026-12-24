import Math.NumberTheory.Cyclotomic.Quinary.Parent
import Math.NumberTheory.Cyclotomic.Quinary.Lone

/-!
# Parents without spacing

`Parent.lean` shows that a flat `Φ_{muv}` has a parent `Φ_{mu}` of height at most `2` when
`2 φ(m) (m - φ(m)) < v`. Here the same conclusion is reached under a threshold that does not
grow with the largest prime of `m`.

Write `ψ_N = (X^N - 1)/Φ_N`. If `ψ_N = ∏_k f_k(X^{d_k})` where every `f_k` has constant and
leading coefficient `±1`, then a vertex of the box `∏ [0, deg f_k]` alone in its class modulo
`v` (`Lone.exists_lone`) is a monomial of `ψ_N` with coefficient `±1` that is alone in its
class modulo `v` (`lone_of_prod`). Comparing the coefficients of `X^{e + vi}` in
`Φ_{Nv} (X^N - 1) = Φ_N(X^v) ψ_N` then gives `±a_N(i) = a_{Nv}(e + vi - N) - a_{Nv}(e + vi)`
(`coeff_parent_lone`), so `A(N) ≤ 2 A(Nv)`.

For `m = pqr`, `D = φ(m)`, `g = φ(pq)` and `N = mu` there are three factorizations:

* `ψ_{mu} = Φ_m(X) ψ_m(X^u)`, threshold `2 D (m - D) < v` (the bound of `Parent.lean`, now
  without the condition `φ(m) < u`);
* `ψ_{mu} = Φ_m(X) Φ_pq(X^u) ψ_pq(X^{ru})`, threshold `6 D g (p + q - 1) < v`;
* `ψ_{mu} = Φ_m(X) Φ_pq(X^u) Φ_p(X^{ru}) (X^{qru} - 1)`, threshold `24 D g (p - 1) < v`.

The last two do not depend on `r`, and they beat the first when `r` is large compared with
`φ(pq)`. The statement and the Minkowski argument are due to a model of OpenAI (café Galois,
lines 507–508); the formalization is ours.
-/

open Polynomial Finset

namespace Quinary

/-- `Φ_n` has constant coefficient `1` and is monic (for `n ≥ 2`). -/
lemma cyclotomic_ends {n : ℕ} (hn : 2 ≤ n) :
    |(cyclotomic n ℤ).coeff 0| = 1 ∧ |(cyclotomic n ℤ).leadingCoeff| = 1 := by
  rw [cyclotomic_coeff_zero ℤ (by omega : 1 < n), (cyclotomic.monic n ℤ).leadingCoeff]
  simp

lemma psi_monic (n : ℕ) : (psi n).Monic :=
  monic_prod_of_monic _ _ fun d _ => cyclotomic.monic d ℤ

lemma psi_ends {n : ℕ} (hn : 2 ≤ n) :
    |(psi n).coeff 0| = 1 ∧ |(psi n).leadingCoeff| = 1 := by
  rw [psi_coeff_zero hn, (psi_monic n).leadingCoeff]
  simp

/-- The coefficients of a product of expanded polynomials, as a sum over the box. -/
theorem coeff_prod_expand {n : ℕ} (f : Fin n → ℤ[X]) (d : Fin n → ℕ) (h : ℕ) :
    (∏ k, expand ℤ (d k) (f k)).coeff h =
      ∑ x ∈ Fintype.piFinset (fun k => range ((f k).natDegree + 1)),
        if ∑ k, d k * x k = h then ∏ k, (f k).coeff (x k) else 0 := by
  have hk : ∀ k, expand ℤ (d k) (f k) =
      ∑ j ∈ range ((f k).natDegree + 1), C ((f k).coeff j) * X ^ (d k * j) := by
    intro k
    conv_lhs => rw [as_sum_range_C_mul_X_pow (f k)]
    simp [map_sum, expand_C, expand_X, pow_mul]
  rw [Finset.prod_congr rfl (fun k _ => hk k), Finset.prod_univ_sum, finsetSum_coeff]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.prod_mul_distrib, ← map_prod C, Finset.prod_pow_eq_pow_sum, coeff_C_mul_X_pow]
  split_ifs with h1 h2 h2 <;> first | rfl | omega

/-- **A lone monomial.** If `F = ∏_k f_k(X^{d_k})` with `deg f_k ≥ 1`, constant and leading
coefficients `±1`, `v` a prime not dividing any `d_k`, and `n! · ∏ deg f_k < v`, then `F` has a
coefficient `±1` at some `e` and no other nonzero coefficient in the class of `e` mod `v`. -/
theorem lone_of_prod {n v : ℕ} (hv : v.Prime) (f : Fin n → ℤ[X]) (d : Fin n → ℕ)
    (hdeg : ∀ k, 1 ≤ (f k).natDegree)
    (hends : ∀ k, |(f k).coeff 0| = 1 ∧ |(f k).leadingCoeff| = 1)
    (hvd : ∀ k, ¬ v ∣ d k) (hB : n.factorial * ∏ k, (f k).natDegree < v) :
    ∃ e, |(∏ k, expand ℤ (d k) (f k)).coeff e| = 1 ∧
      ∀ h, (∏ k, expand ℤ (d k) (f k)).coeff h ≠ 0 → h % v = e % v → h = e := by
  classical
  haveI := Fact.mk hv
  obtain ⟨x₀, hvert, hlone⟩ := Lone.exists_lone v (fun k => (d k : ℤ))
    (fun k => (f k).natDegree) (fun k h => hvd k (by exact_mod_cast h)) hdeg hB
  let y : Fin n → ℕ := fun k => (x₀ k).toNat
  have hy : ∀ k, (y k : ℤ) = x₀ k := fun k => by
    rcases hvert k with h | h <;> simp [y, h]
  have hyv : ∀ k, y k = 0 ∨ y k = (f k).natDegree := fun k => by
    rcases hvert k with h | h
    · left; simp [y, h]
    · right; simp [y, h]
  set e := ∑ k, d k * y k with he
  -- a point of the box in the class of `e` is `y`
  have huniq : ∀ x ∈ Fintype.piFinset (fun k => range ((f k).natDegree + 1)),
      (∑ k, d k * x k) % v = e % v → x = y := by
    intro x hx hmod
    rw [Fintype.mem_piFinset] at hx
    have hxz := hlone (fun k => (x k : ℤ)) (fun k => ⟨by positivity, by
      have := mem_range.1 (hx k); exact_mod_cast (by omega : x k ≤ (f k).natDegree)⟩) (by
      have h1 : ((∑ k, d k * x k : ℕ) : ℤ) ≡ ((e : ℕ) : ℤ) [ZMOD v] := by
        exact_mod_cast hmod
      have h2 := (Int.ModEq.dvd h1.symm)
      simp only [he, Nat.cast_sum, Nat.cast_mul] at h2
      rw [← Finset.sum_sub_distrib] at h2
      convert h2 using 2 with k
      rw [← hy k]; ring)
    funext k
    have := congrFun hxz k
    rw [← hy k] at this
    exact_mod_cast this
  have hymem : y ∈ Fintype.piFinset (fun k => range ((f k).natDegree + 1)) := by
    rw [Fintype.mem_piFinset]
    intro k
    rcases hyv k with h | h <;> rw [h] <;> exact mem_range.2 (by omega)
  refine ⟨e, ?_, ?_⟩
  · rw [coeff_prod_expand, Finset.sum_eq_single y]
    · rw [if_pos rfl, Finset.abs_prod]
      refine Finset.prod_eq_one fun k _ => ?_
      rcases hyv k with h | h
      · rw [h]; exact (hends k).1
      · rw [h]; exact (hends k).2
    · intro x hx hxy
      rw [if_neg]
      intro hxe
      exact hxy (huniq x hx (by rw [hxe]))
    · intro h; exact absurd hymem h
  · intro h hh hmod
    rw [coeff_prod_expand] at hh
    obtain ⟨x, hx, hxh⟩ := Finset.exists_ne_zero_of_sum_ne_zero hh
    split_ifs at hxh with hxe
    · have := huniq x hx (by rw [hxe, hmod])
      rw [← hxe, this]
    · exact absurd rfl hxh

/-- **Parent identity at a lone monomial.** If `ψ_N` has coefficient `ε` at `e` and no
other nonzero coefficient in the class of `e` mod `v`, then
`ε a_N(i) = a_{Nv}(e + vi - N) - a_{Nv}(e + vi)` (the first term only when `N ≤ e + vi`). -/
theorem coeff_parent_lone {N v e : ℕ} (hN : 0 < N) (hv : v.Prime) (hvdiv : ¬ v ∣ N)
    (halone : ∀ h, (psi N).coeff h ≠ 0 → h % v = e % v → h = e) (i : ℕ) :
    (psi N).coeff e * (cyclotomic N ℤ).coeff i
      = (if N ≤ e + v * i then (cyclotomic (N * v) ℤ).coeff (e + v * i - N) else 0)
        - (cyclotomic (N * v) ℤ).coeff (e + v * i) := by
  have hAB : cyclotomic (N * v) ℤ * (X ^ N - 1) = expand ℤ v (cyclotomic N ℤ) * psi N := by
    rw [cyclotomic_expand_eq_cyclotomic_mul hv hvdiv, ← cyclotomic_mul_psi hN]
    ring
  have h := congrArg (fun f => f.coeff (e + v * i)) hAB
  simp only [mul_sub, mul_one, coeff_sub, coeff_mul_X_pow'] at h
  rw [coeff_expand_mul hv.pos _ _ (le_refl (e + v * i)), sum_eq_single i] at h
  · rw [if_pos (show v * i ≤ e + v * i by omega), show e + v * i - v * i = e by omega] at h
    rw [h, mul_comm]
  · intro j _ hj
    split_ifs with hle
    · by_cases hz : (psi N).coeff (e + v * i - v * j) = 0
      · rw [hz, mul_zero]
      · exfalso
        have hmod : (e + v * i - v * j) % v = e % v := by
          rcases le_total j i with hji | hij
          · have h1 := Nat.mul_le_mul_left v hji
            have h2 : v * (i - j) = v * i - v * j := Nat.mul_sub_left_distrib v i j
            rw [show e + v * i - v * j = e + v * (i - j) by omega, Nat.add_mul_mod_self_left]
          · have h1 := Nat.mul_le_mul_left v hij
            have h2 : v * (j - i) = v * j - v * i := Nat.mul_sub_left_distrib v j i
            rw [show e + v * i - v * j = e - v * (j - i) by omega]
            conv_rhs => rw [show e = (e - v * (j - i)) + v * (j - i) by omega]
            rw [Nat.add_mul_mod_self_left]
        have := halone _ hz hmod
        have : v * j = v * i := by omega
        exact hj (Nat.eq_of_mul_eq_mul_left hv.pos this)
    · rfl
  · intro hi
    exact absurd (mem_range.2 (by
      have : i ≤ v * i := Nat.le_mul_of_pos_left i hv.pos
      omega)) hi

/-- **Parents without spacing, general form.** If `ψ_N = ∏_k f_k(X^{d_k})` as in
`lone_of_prod` and `Φ_{Nv}` is flat, then `Φ_N` has height at most `2`. -/
theorem parent_height_prod {N v n : ℕ} (hN : 0 < N) (hv : v.Prime) (hvdiv : ¬ v ∣ N)
    (f : Fin n → ℤ[X]) (d : Fin n → ℕ) (hψ : psi N = ∏ k, expand ℤ (d k) (f k))
    (hdeg : ∀ k, 1 ≤ (f k).natDegree)
    (hends : ∀ k, |(f k).coeff 0| = 1 ∧ |(f k).leadingCoeff| = 1)
    (hvd : ∀ k, ¬ v ∣ d k) (hB : n.factorial * ∏ k, (f k).natDegree < v)
    (hflat : ∀ k, |(cyclotomic (N * v) ℤ).coeff k| ≤ 1) (i : ℕ) :
    |(cyclotomic N ℤ).coeff i| ≤ 2 := by
  obtain ⟨e, he, halone⟩ := lone_of_prod hv f d hdeg hends hvd hB
  rw [← hψ] at he halone
  have h := coeff_parent_lone hN hv hvdiv halone i
  have hε : (psi N).coeff e = 1 ∨ (psi N).coeff e = -1 := by
    rcases abs_eq (zero_le_one) |>.1 he with h | h
    · exact Or.inl h
    · exact Or.inr h
  have h1 := hflat (e + v * i)
  have h2 := hflat (e + v * i - N)
  rw [abs_le] at h1 h2 ⊢
  split_ifs at h <;> rcases hε with hε | hε <;> rw [hε] at h <;> constructor <;> linarith

/-! ## Four primes below five -/

section Five

variable {p q r u v : ℕ}

/-- Divisibility facts for primes `p < q < r < u` and a prime `v` with `r < v`, `v ≠ u`. -/
lemma not_dvd_facts (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hu : u.Prime) (hv : v.Prime)
    (hpq : p < q) (hqr : q < r) (hru : r < u) (hrv : r < v) (hvu : v ≠ u) :
    ¬ q ∣ p ∧ ¬ r ∣ p * q ∧ ¬ u ∣ p * q * r ∧ ¬ v ∣ p * q * r * u ∧ ¬ v ∣ u ∧
      ¬ v ∣ r * u ∧ ¬ v ∣ q * r * u := by
  have hvpqr : ¬ v ∣ p * q * r := not_dvd_of_prime_gt hp hq hr hv (by omega) (by omega) hrv
  have hvu' : ¬ v ∣ u := fun h => hvu ((Nat.prime_dvd_prime_iff_eq hv hu).1 h)
  have hvr : ¬ v ∣ r := fun h => by have := Nat.le_of_dvd hr.pos h; omega
  have hvq : ¬ v ∣ q := fun h => by have := Nat.le_of_dvd hq.pos h; omega
  refine ⟨fun h => ?_, fun h => ?_, not_dvd_of_prime_gt hp hq hr hu (by omega) (by omega) hru,
    fun h => ?_, hvu', fun h => ?_, fun h => ?_⟩
  · have := Nat.le_of_dvd hp.pos h; omega
  · rcases (Nat.Prime.dvd_mul hr).1 h with h | h
    · have := Nat.le_of_dvd hp.pos h; omega
    · have := Nat.le_of_dvd hq.pos h; omega
  · rcases (Nat.Prime.dvd_mul hv).1 h with h | h
    · exact hvpqr h
    · exact hvu' h
  · rcases (Nat.Prime.dvd_mul hv).1 h with h | h
    · exact hvr h
    · exact hvu' h
  · rcases (Nat.Prime.dvd_mul hv).1 h with h | h
    · rcases (Nat.Prime.dvd_mul hv).1 h with h | h
      · exact hvq h
      · exact hvr h
    · exact hvu' h

lemma two_le_mul_of_prime (hp : p.Prime) (hq : q.Prime) : 2 ≤ p * q :=
  le_trans hp.two_le (Nat.le_mul_of_pos_right p hq.pos)

/-- **Parents, threshold `2 D E`, without `φ(m) < u`.** For any `m ≥ 2`, a prime `u ∤ m` and a
prime `v ∤ mu` with `2 φ(m) (m - φ(m)) < v`: if `Φ_{muv}` is flat, `Φ_{mu}` has height at most
`2`. -/
theorem parent_height_lone_two {m : ℕ} (hm : 2 ≤ m) (hu : u.Prime) (hdiv : ¬ u ∣ m)
    (hv : v.Prime) (hvdiv : ¬ v ∣ m * u) (hvu : ¬ v ∣ u)
    (hbig : 2 * m.totient * (m - m.totient) < v)
    (hflat : ∀ k, |(cyclotomic (m * u * v) ℤ).coeff k| ≤ 1) (i : ℕ) :
    |(cyclotomic (m * u) ℤ).coeff i| ≤ 2 := by
  have hm0 : 0 < m := by omega
  have hprod : ∏ k : Fin 2, expand ℤ (![1, u] k) (![cyclotomic m ℤ, psi m] k)
      = expand ℤ 1 (cyclotomic m ℤ) * expand ℤ u (psi m) := by
    rw [Fin.prod_univ_two]; rfl
  have hψ : psi (m * u) = ∏ k : Fin 2, expand ℤ (![1, u] k) (![cyclotomic m ℤ, psi m] k) := by
    rw [hprod, psi_mul_prime hm0 hu hdiv, expand_one]
  have hD : 1 ≤ m.totient := Nat.totient_pos.2 hm0
  have hψd : (psi m).natDegree = m - m.totient := by have := psi_natDegree hm0; omega
  have hE : 1 ≤ m - m.totient := by have := Nat.totient_lt m (by omega); omega
  refine parent_height_prod (Nat.mul_pos hm0 hu.pos) hv hvdiv _ _ hψ ?_ ?_ ?_ ?_ hflat i
  · intro k; fin_cases k
    · show 1 ≤ (cyclotomic m ℤ).natDegree; rw [natDegree_cyclotomic]; exact hD
    · show 1 ≤ (psi m).natDegree; rw [hψd]; exact hE
  · intro k; fin_cases k
    · exact cyclotomic_ends hm
    · exact psi_ends hm
  · intro k; fin_cases k
    · show ¬ v ∣ 1; exact Nat.Prime.not_dvd_one hv
    · exact hvu
  · have : Nat.factorial 2 * ∏ k : Fin 2, (![cyclotomic m ℤ, psi m] k).natDegree
        = 2 * ((cyclotomic m ℤ).natDegree * (psi m).natDegree) := by
      rw [Fin.prod_univ_two]; rfl
    rw [this, natDegree_cyclotomic, hψd, ← mul_assoc]
    exact hbig

/-- **Parents, threshold `6 φ(pqr) φ(pq) (p + q - 1)`** (three factors). For primes
`p < q < r < u` and a prime `v ≠ u` with `r < v`: if `Φ_{pqruv}` is flat and
`6 φ(pqr) φ(pq) (p + q - 1) < v`, then `Φ_{pqru}` has height at most `2`. -/
theorem parent_height_lone_three (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hu : u.Prime)
    (hv : v.Prime) (hpq : p < q) (hqr : q < r) (hru : r < u) (hrv : r < v) (hvu : v ≠ u)
    (hbig : 6 * (p * q * r).totient * (p * q).totient * (p + q - 1) < v)
    (hflat : ∀ k, |(cyclotomic (p * q * r * u * v) ℤ).coeff k| ≤ 1) (i : ℕ) :
    |(cyclotomic (p * q * r * u) ℤ).coeff i| ≤ 2 := by
  obtain ⟨hqp, hrpq, hupqr, hvN, hvu', hvru, -⟩ :=
    not_dvd_facts hp hq hr hu hv hpq hqr hru hrv hvu
  have hpq2 := two_le_mul_of_prime hp hq
  have hm2 : 2 ≤ p * q * r := le_trans hpq2 (Nat.le_mul_of_pos_right _ hr.pos)
  let f : Fin 3 → ℤ[X] := ![cyclotomic (p * q * r) ℤ, cyclotomic (p * q) ℤ, psi (p * q)]
  let d : Fin 3 → ℕ := ![1, u, u * r]
  have hprod : ∏ k, expand ℤ (d k) (f k) = expand ℤ 1 (cyclotomic (p * q * r) ℤ) *
      expand ℤ u (cyclotomic (p * q) ℤ) * expand ℤ (u * r) (psi (p * q)) := by
    rw [Fin.prod_univ_three]; rfl
  have hψ : psi (p * q * r * u) = ∏ k, expand ℤ (d k) (f k) := by
    rw [hprod, psi_mul_prime (by omega) hu hupqr, psi_mul_prime (by omega) hr hrpq, map_mul,
      expand_expand, expand_one]
    ring
  have hψdeg : (psi (p * q)).natDegree = p + q - 1 := by
    have h1 := psi_natDegree (by omega : 0 < p * q)
    have hg : (p * q).totient = (p - 1) * (q - 1) := by
      rw [Nat.totient_mul ((Nat.coprime_primes hp hq).2 hpq.ne), Nat.totient_prime hp,
        Nat.totient_prime hq]
    have h2 := hp.two_le
    have h3 := hq.two_le
    have : (p - 1) * (q - 1) + (p + q - 1) = p * q := by
      zify [show 1 ≤ p by omega, show 1 ≤ q by omega, show 1 ≤ p + q by omega]; ring
    omega
  refine parent_height_prod (Nat.mul_pos (by omega) hu.pos) hv hvN f d hψ ?_ ?_ ?_ ?_ hflat i
  · intro k; fin_cases k
    · show 1 ≤ (cyclotomic (p * q * r) ℤ).natDegree
      rw [natDegree_cyclotomic]; exact Nat.totient_pos.2 (by omega)
    · show 1 ≤ (cyclotomic (p * q) ℤ).natDegree
      rw [natDegree_cyclotomic]; exact Nat.totient_pos.2 (by omega)
    · show 1 ≤ (psi (p * q)).natDegree
      rw [hψdeg]; have := hp.two_le; omega
  · intro k; fin_cases k
    · exact cyclotomic_ends hm2
    · exact cyclotomic_ends hpq2
    · exact psi_ends hpq2
  · intro k; fin_cases k
    · show ¬ v ∣ 1; exact Nat.Prime.not_dvd_one hv
    · exact hvu'
    · show ¬ v ∣ u * r; rw [mul_comm]; exact hvru
  · have : Nat.factorial 3 * ∏ k, (f k).natDegree = 6 * ((cyclotomic (p * q * r) ℤ).natDegree *
        (cyclotomic (p * q) ℤ).natDegree * (psi (p * q)).natDegree) := by
      rw [Fin.prod_univ_three]; rfl
    rw [this, natDegree_cyclotomic, natDegree_cyclotomic, hψdeg]
    calc 6 * ((p * q * r).totient * (p * q).totient * (p + q - 1))
        = 6 * (p * q * r).totient * (p * q).totient * (p + q - 1) := by ring
      _ < v := hbig

/-- **Parents, threshold `24 φ(pqr) φ(pq) (p - 1)`** (four factors). For primes
`p < q < r < u` and a prime `v ≠ u` with `r < v`: if `Φ_{pqruv}` is flat and
`24 φ(pqr) φ(pq) (p - 1) < v`, then `Φ_{pqru}` has height at most `2`. -/
theorem parent_height_lone_four (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hu : u.Prime)
    (hv : v.Prime) (hpq : p < q) (hqr : q < r) (hru : r < u) (hrv : r < v) (hvu : v ≠ u)
    (hbig : 24 * (p * q * r).totient * (p * q).totient * (p - 1) < v)
    (hflat : ∀ k, |(cyclotomic (p * q * r * u * v) ℤ).coeff k| ≤ 1) (i : ℕ) :
    |(cyclotomic (p * q * r * u) ℤ).coeff i| ≤ 2 := by
  obtain ⟨hqp, hrpq, hupqr, hvN, hvu', hvru, hvqru⟩ :=
    not_dvd_facts hp hq hr hu hv hpq hqr hru hrv hvu
  have hpq2 := two_le_mul_of_prime hp hq
  have hm2 : 2 ≤ p * q * r := le_trans hpq2 (Nat.le_mul_of_pos_right _ hr.pos)
  let f : Fin 4 → ℤ[X] :=
    ![cyclotomic (p * q * r) ℤ, cyclotomic (p * q) ℤ, cyclotomic p ℤ, X - 1]
  let d : Fin 4 → ℕ := ![1, u, u * r, u * r * q]
  have hprod : ∏ k, expand ℤ (d k) (f k) = expand ℤ 1 (cyclotomic (p * q * r) ℤ) *
      expand ℤ u (cyclotomic (p * q) ℤ) * expand ℤ (u * r) (cyclotomic p ℤ) *
      expand ℤ (u * r * q) (X - 1) := by
    rw [Fin.prod_univ_four]; rfl
  have hψ : psi (p * q * r * u) = ∏ k, expand ℤ (d k) (f k) := by
    rw [hprod, psi_mul_prime (by omega) hu hupqr, psi_mul_prime (by omega) hr hrpq,
      psi_mul_prime hp.pos hq hqp, psi_prime hp, map_mul, map_mul, expand_expand, map_mul,
      expand_expand, expand_expand, expand_one]
    ring
  have hX : (X - 1 : ℤ[X]).natDegree = 1 := by
    rw [show (X - 1 : ℤ[X]) = X - C 1 by simp, natDegree_X_sub_C]
  refine parent_height_prod (Nat.mul_pos (by omega) hu.pos) hv hvN f d hψ ?_ ?_ ?_ ?_ hflat i
  · intro k; fin_cases k
    · show 1 ≤ (cyclotomic (p * q * r) ℤ).natDegree
      rw [natDegree_cyclotomic]; exact Nat.totient_pos.2 (by omega)
    · show 1 ≤ (cyclotomic (p * q) ℤ).natDegree
      rw [natDegree_cyclotomic]; exact Nat.totient_pos.2 (by omega)
    · show 1 ≤ (cyclotomic p ℤ).natDegree
      rw [natDegree_cyclotomic]; exact Nat.totient_pos.2 hp.pos
    · show 1 ≤ (X - 1 : ℤ[X]).natDegree
      rw [hX]
  · intro k; fin_cases k
    · exact cyclotomic_ends hm2
    · exact cyclotomic_ends hpq2
    · exact cyclotomic_ends hp.two_le
    · show |(X - 1 : ℤ[X]).coeff 0| = 1 ∧ |(X - 1 : ℤ[X]).leadingCoeff| = 1
      rw [show (X - 1 : ℤ[X]) = X - C 1 by simp, leadingCoeff_X_sub_C]
      simp
  · intro k; fin_cases k
    · show ¬ v ∣ 1; exact Nat.Prime.not_dvd_one hv
    · exact hvu'
    · show ¬ v ∣ u * r; rw [mul_comm]; exact hvru
    · show ¬ v ∣ u * r * q; rw [show u * r * q = q * r * u by ring]; exact hvqru
  · have : Nat.factorial 4 * ∏ k, (f k).natDegree = 24 * ((cyclotomic (p * q * r) ℤ).natDegree *
        (cyclotomic (p * q) ℤ).natDegree * (cyclotomic p ℤ).natDegree *
        (X - 1 : ℤ[X]).natDegree) := by
      rw [Fin.prod_univ_four]; rfl
    rw [this, natDegree_cyclotomic, natDegree_cyclotomic, natDegree_cyclotomic, hX,
      Nat.totient_prime hp]
    calc 24 * ((p * q * r).totient * (p * q).totient * (p - 1) * 1)
        = 24 * (p * q * r).totient * (p * q).totient * (p - 1) := by ring
      _ < v := hbig

end Five

/-- The parent threshold `T(m)` of the plan holds: one of `2 D E`, `6 D g (p + q - 1)`,
`24 D g (p - 1)` is below `s`, with `m = pqr`, `D = φ(m)`, `E = m - D`, `g = φ(pq)`. -/
def ParentBig (p q r s : ℕ) : Prop :=
  2 * (p * q * r).totient * (p * q * r - (p * q * r).totient) < s ∨
    6 * (p * q * r).totient * (p * q).totient * (p + q - 1) < s ∨
    24 * (p * q * r).totient * (p * q).totient * (p - 1) < s

/-- **Flat five-prime polynomials have low parents, sharper threshold.** For primes
`p < q < r < s < t` with `ParentBig p q r s` (one of `2DE`, `6Dg(p + q - 1)`,
`24Dg(p - 1)` below `s`): if `Φ_pqrst` is flat, then `Φ_pqrs` and `Φ_pqrt` have height at most
`2`. -/
theorem quinary_parents_lone {p q r s t : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (ht : t.Prime) (hpq : p < q) (hqr : q < r) (hrs : r < s) (hst : s < t)
    (hbig : ParentBig p q r s)
    (hflat : ∀ k, |(cyclotomic (p * q * r * s * t) ℤ).coeff k| ≤ 1) :
    (∀ i, |(cyclotomic (p * q * r * s) ℤ).coeff i| ≤ 2) ∧
      (∀ i, |(cyclotomic (p * q * r * t) ℤ).coeff i| ≤ 2) := by
  have hflat' : ∀ k, |(cyclotomic (p * q * r * t * s) ℤ).coeff k| ≤ 1 := by
    rw [mul_right_comm (p * q * r) t s]
    exact hflat
  have hm2 : 2 ≤ p * q * r :=
    le_trans (two_le_mul_of_prime hp hq) (Nat.le_mul_of_pos_right _ hr.pos)
  obtain ⟨-, -, hspqr, htN, hts, -, -⟩ :=
    not_dvd_facts hp hq hr hs ht hpq hqr hrs (by omega) hst.ne'
  obtain ⟨-, -, htpqr, hsN, hst', -, -⟩ :=
    not_dvd_facts hp hq hr ht hs hpq hqr (by omega) hrs hst.ne
  rcases hbig with h | h | h
  · exact ⟨parent_height_lone_two hm2 hs hspqr ht htN hts (by omega) hflat,
      parent_height_lone_two hm2 ht htpqr hs hsN hst' h hflat'⟩
  · exact ⟨parent_height_lone_three hp hq hr hs ht hpq hqr hrs (by omega) hst.ne' (by omega)
      hflat, parent_height_lone_three hp hq hr ht hs hpq hqr (by omega) hrs hst.ne h hflat'⟩
  · exact ⟨parent_height_lone_four hp hq hr hs ht hpq hqr hrs (by omega) hst.ne' (by omega)
      hflat, parent_height_lone_four hp hq hr ht hs hpq hqr (by omega) hrs hst.ne h hflat'⟩

end Quinary
