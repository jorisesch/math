import Math.NumberTheory.Cyclotomic.HigherBound.TernaryMass
import Math.NumberTheory.Cyclotomic.QuaternaryBound.SevenThirty.Bound

/-!
# Five and six primes

Main results: `quinary_bound` and `senary_bound`. For primes p < q < r < s < t < u,
* 135·|a| ≤ 7·p⁷·q³·r for every coefficient a of Φ_pqrst,
* 18225·|a| ≤ 49·p¹⁵·q⁷·r³·s for every coefficient a of Φ_pqrstu.

The argument is Bzdęga's chain (2012) with the halving step (`half_step`) and the four-prime
constant 7/30 (`quaternary_bound_seven_thirty`, which uses three finite checks run by
`native_decide`). Write Ψ_n = (X^n − 1)/Φ_n and S for the mass (sum of absolute values of the
coefficients). For a prime ℓ ∤ n,

  Φ_{nℓ}·(1 − X^n) = Φ_n(X^ℓ)·(−Ψ_n),   Ψ_{nℓ} = Φ_n·Ψ_n(X^ℓ)   (`cyclotomic_step`),

so the halving step gives 2·A(nℓ) ≤ A(n)·S(Ψ_n), and S(Ψ_{nℓ}) ≤ S(Φ_n)·S(Ψ_n). With S(Ψ_p) = 2,
S(Φ_p) = p, S(Φ_pq) ≤ pq/2 (Lam–Leung) and S(Φ_pqr) ≤ (4/9)·p²qr (`ternary_mass`):

  S(Ψ_pqr) ≤ p²q,   S(Ψ_pqrs) ≤ (4/9)·p⁴q²r,
  A(pqrst) ≤ ½·(7/30)·p³q·(4/9)·p⁴q²r = (7/135)·p⁷q³r,
  S(Φ_pqrs) ≤ pqrs·(7/30)·p³q,   A(pqrstu) ≤ ½·(7/135)·p⁷q³r·(7/30)·p⁴q²rs·(4/9)·p⁴q²r
                                            = (49/18225)·p¹⁵q⁷r³s.
-/

open Polynomial Finset QuaternaryBound

namespace HigherBound

lemma not_dvd_prime {ℓ a : ℕ} (hℓ : ℓ.Prime) (ha : a.Prime) (h : a < ℓ) : ¬ ℓ ∣ a := fun hd => by
  have := (Nat.prime_dvd_prime_iff_eq hℓ ha).1 hd; omega

lemma not_dvd_mul {ℓ a b : ℕ} (hℓ : ℓ.Prime) (ha : ¬ ℓ ∣ a) (hb : ¬ ℓ ∣ b) : ¬ ℓ ∣ a * b :=
  fun h => (hℓ.dvd_mul.1 h).elim ha hb

/-- Lam–Leung: S(Φ_pq) ≤ pq/2. -/
lemma mass_binary {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    2 * mass (cyclotomic (p * q) ℤ) ≤ p * q := by
  obtain ⟨a, b, a', b', ha, hb, hab⟩ := exists_lam_leung hp hq hpq
  have hU : Nonneg (geomP p a * geomP q b) := (nonneg_geomP _ _).mul (nonneg_geomP _ _)
  have hV : Nonneg (X * (geomP p a' * geomP q b')) := by
    have := (nonneg_X_pow 1).mul ((nonneg_geomP p a').mul (nonneg_geomP q b'))
    simpa using this
  have h := mass_le_sub hU hV
  rw [← lam_leung hp hq hpq ha hb hab] at h
  simp only [eval_mul, eval_geomP, eval_X, one_mul] at h
  have hc := lam_leung_count hp hq ha hb hab
  push_cast at hc
  linarith

/-- S(Φ_p) = p. -/
lemma mass_prime {p : ℕ} (hp : p.Prime) : mass (cyclotomic p ℤ) = p := by
  have e : cyclotomic p ℤ = geomP 1 p := by
    have := expand_cyclotomic_prime hp 1
    simpa using this
  rw [e, mass_of_nonneg (nonneg_geomP 1 p), eval_geomP]

/-- For primes p < q < r < s there is W = −Ψ_pqrs with Φ_pqrs·W = 1 − X^pqrs and
9·S(W) ≤ 4·p⁴q²r. -/
theorem psi_four {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : p < q) (hqr : q < r) (hrs : r < s) :
    ∃ W : ℤ[X], cyclotomic (p * q * r * s) ℤ * W = 1 - X ^ (p * q * r * s) ∧
      9 * mass W ≤ 4 * p ^ 4 * q ^ 2 * r := by
  have := Fact.mk hp
  -- W1 = −Ψ_p = 1 − X
  have h1 : cyclotomic p ℤ * (1 - X) = 1 - X ^ p := by
    linear_combination (-1 : ℤ[X]) * cyclotomic_prime_mul_X_sub_one ℤ p
  have m1 : mass ((1 : ℤ[X]) - X) ≤ 2 := by simpa using mass_one_sub_X_pow 1
  -- W2 = −Ψ_pq
  have nq : ¬ q ∣ p := not_dvd_prime hq hp hpq
  have nr : ¬ r ∣ p * q := not_dvd_mul hr (not_dvd_prime hr hp (by omega)) (not_dvd_prime hr hq hqr)
  have ns : ¬ s ∣ p * q * r := not_dvd_mul hs (not_dvd_mul hs (not_dvd_prime hs hp (by omega))
    (not_dvd_prime hs hq (by omega))) (not_dvd_prime hs hr hrs)
  have h2 := (cyclotomic_step hq nq h1).2
  set W2 := cyclotomic p ℤ * expand ℤ q (1 - X)
  have m2 : mass W2 ≤ 2 * p := by
    refine (mass_mul_le _ _).trans ?_
    rw [mass_prime hp, mass_expand hq.pos]
    have := mass_nonneg ((1 : ℤ[X]) - X)
    have hp0 : (0 : ℤ) ≤ p := by positivity
    nlinarith
  -- W3 = −Ψ_pqr
  have h3 := (cyclotomic_step hr nr h2).2
  set W3 := cyclotomic (p * q) ℤ * expand ℤ r W2
  have m3 : mass W3 ≤ p ^ 2 * q := by
    refine (mass_mul_le _ _).trans ?_
    rw [mass_expand hr.pos]
    have hb := mass_binary hp hq (by omega)
    have := mass_nonneg (cyclotomic (p * q) ℤ)
    have := mass_nonneg W2
    have hp0 : (0 : ℤ) ≤ p := by positivity
    have hq0 : (0 : ℤ) ≤ q := by positivity
    nlinarith
  -- W4 = −Ψ_pqrs
  have h4 := (cyclotomic_step hs ns h3).2
  refine ⟨cyclotomic (p * q * r) ℤ * expand ℤ s W3, h4, ?_⟩
  refine (mul_le_mul_of_nonneg_left (mass_mul_le _ _) (by norm_num)).trans ?_
  rw [mass_expand hs.pos]
  have ht := ternary_mass hp hq hr hpq hqr
  have := mass_nonneg (cyclotomic (p * q * r) ℤ)
  have := mass_nonneg W3
  have hp0 : (0 : ℤ) ≤ p := by positivity
  have hq0 : (0 : ℤ) ≤ q := by positivity
  have hr0 : (0 : ℤ) ≤ r := by positivity
  calc 9 * (mass (cyclotomic (p * q * r) ℤ) * mass W3)
      = (9 * mass (cyclotomic (p * q * r) ℤ)) * mass W3 := by ring
    _ ≤ (4 * p ^ 2 * (q * r)) * (p ^ 2 * q) := by
        apply mul_le_mul ht m3 (by positivity) (by positivity)
    _ = 4 * p ^ 4 * q ^ 2 * r := by ring

lemma natDegree_C_mul_cyclotomic_lt (k : ℤ) {n : ℕ} (hn : 1 < n) :
    (C k * cyclotomic n ℤ).natDegree < n :=
  calc (C k * cyclotomic n ℤ).natDegree ≤ (cyclotomic n ℤ).natDegree := natDegree_C_mul_le _ _
    _ < n := by rw [natDegree_cyclotomic]; exact Nat.totient_lt n hn

/-- **Five primes.** For primes p < q < r < s < t, every coefficient a of Φ_pqrst satisfies
135·|a| ≤ 7·p⁷·q³·r, i.e. A(pqrst) ≤ (7/135)·p⁷q³r. -/
theorem quinary_bound {p q r s t : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (ht : t.Prime) (hpq : p < q) (hqr : q < r) (hrs : r < s) (hst : s < t)
    (n : ℕ) :
    135 * |(cyclotomic (p * q * r * s * t) ℤ).coeff n| ≤ 7 * p ^ 7 * q ^ 3 * r := by
  obtain ⟨W, hW, hmW⟩ := psi_four hp hq hr hs hpq hqr hrs
  set M := p * q * r * s with hM
  have hM1 : 1 < M := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp.two_le hq.two_le) hr.two_le)
      hs.two_le
    rw [hM]; omega
  have nt : ¬ t ∣ M := not_dvd_mul ht (not_dvd_mul ht (not_dvd_mul ht
    (not_dvd_prime ht hp (by omega)) (not_dvd_prime ht hq (by omega)))
    (not_dvd_prime ht hr (by omega))) (not_dvd_prime ht hs hst)
  have hcop : Nat.Coprime t M := (Nat.Prime.coprime_iff_not_dvd ht).2 nt
  have hstep := (cyclotomic_step ht nt hW).1
  have hid : (C 30 * cyclotomic (M * t) ℤ) * (1 - X ^ M)
      = expand ℤ t (C 30 * cyclotomic M ℤ) * W := by
    rw [mul_assoc, hstep, map_mul, expand_C]; ring
  have hC : ∀ j, |(C 30 * cyclotomic M ℤ).coeff j| ≤ (7 * p ^ 3 * q : ℤ) := by
    intro j
    rw [coeff_C_mul, abs_mul]
    simpa using quaternary_bound_seven_thirty hp hq hr hs hpq hqr hrs j
  have key := half_step_mass (by omega) ht.pos hcop (natDegree_C_mul_cyclotomic_lt 30 hM1) hC
    hid n
  rw [coeff_C_mul, abs_mul] at key
  norm_num at key
  have hp0 : (0 : ℤ) ≤ p := by positivity
  have hq0 : (0 : ℤ) ≤ q := by positivity
  have hpq0 : (0 : ℤ) ≤ 7 * p ^ 3 * q := by positivity
  have h9 : 9 * (2 * (30 * |(cyclotomic (M * t) ℤ).coeff n|))
      ≤ 7 * p ^ 3 * q * (4 * p ^ 4 * q ^ 2 * r) := by
    calc 9 * (2 * (30 * |(cyclotomic (M * t) ℤ).coeff n|))
        ≤ 9 * (7 * p ^ 3 * q * mass W) := by linarith
      _ = 7 * p ^ 3 * q * (9 * mass W) := by ring
      _ ≤ 7 * p ^ 3 * q * (4 * p ^ 4 * q ^ 2 * r) := mul_le_mul_of_nonneg_left hmW hpq0
  have : (cyclotomic (p * q * r * s * t) ℤ) = cyclotomic (M * t) ℤ := by rw [hM]
  rw [this]
  nlinarith

/-- **Six primes.** For primes p < q < r < s < t < u, every coefficient a of Φ_pqrstu
satisfies 18225·|a| ≤ 49·p¹⁵·q⁷·r³·s, i.e. A(pqrstu) ≤ (49/18225)·p¹⁵q⁷r³s. -/
theorem senary_bound {p q r s t u : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (ht : t.Prime) (hu : u.Prime) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hst : s < t) (htu : t < u) (n : ℕ) :
    18225 * |(cyclotomic (p * q * r * s * t * u) ℤ).coeff n| ≤
      49 * p ^ 15 * q ^ 7 * r ^ 3 * s := by
  obtain ⟨W, hW, hmW⟩ := psi_four hp hq hr hs hpq hqr hrs
  set M := p * q * r * s with hM
  have hM1 : 1 < M := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp.two_le hq.two_le) hr.two_le)
      hs.two_le
    rw [hM]; omega
  have nt : ¬ t ∣ M := not_dvd_mul ht (not_dvd_mul ht (not_dvd_mul ht
    (not_dvd_prime ht hp (by omega)) (not_dvd_prime ht hq (by omega)))
    (not_dvd_prime ht hr (by omega))) (not_dvd_prime ht hs hst)
  have nu : ¬ u ∣ M * t := not_dvd_mul hu (not_dvd_mul hu (not_dvd_mul hu (not_dvd_mul hu
    (not_dvd_prime hu hp (by omega)) (not_dvd_prime hu hq (by omega)))
    (not_dvd_prime hu hr (by omega))) (not_dvd_prime hu hs (by omega))) (not_dvd_prime hu ht htu)
  have hcop : Nat.Coprime u (M * t) := (Nat.Prime.coprime_iff_not_dvd hu).2 nu
  -- W5 = −Ψ_pqrst
  have h5 := (cyclotomic_step ht nt hW).2
  set W5 := cyclotomic M ℤ * expand ℤ t W
  have hstep := (cyclotomic_step hu nu h5).1
  have hM2 : 1 < M * t := by have := ht.two_le; nlinarith
  have hid : (C 135 * cyclotomic (M * t * u) ℤ) * (1 - X ^ (M * t))
      = expand ℤ u (C 135 * cyclotomic (M * t) ℤ) * W5 := by
    rw [mul_assoc, hstep, map_mul, expand_C]; ring
  have hC : ∀ j, |(C 135 * cyclotomic (M * t) ℤ).coeff j| ≤ (7 * p ^ 7 * q ^ 3 * r : ℤ) := by
    intro j
    rw [coeff_C_mul, abs_mul]
    simpa [hM] using quinary_bound hp hq hr hs ht hpq hqr hrs hst j
  have key := half_step_mass (by omega) hu.pos hcop (natDegree_C_mul_cyclotomic_lt 135 hM2) hC
    hid n
  rw [coeff_C_mul, abs_mul] at key
  norm_num at key
  -- S(Φ_pqrs) ≤ pqrs·(7/30)·p³q
  have hmass4 : 30 * mass (cyclotomic M ℤ) ≤ M * (7 * p ^ 3 * q) := by
    have hdeg : (cyclotomic M ℤ).natDegree + 1 ≤ M := by
      rw [natDegree_cyclotomic]; have := Nat.totient_lt M hM1; omega
    rw [mass_eq, mul_sum]
    have := sum_le_card_nsmul (range ((cyclotomic M ℤ).natDegree + 1))
      (fun i => 30 * |(cyclotomic M ℤ).coeff i|) (7 * p ^ 3 * q)
      (fun i _ => quaternary_bound_seven_thirty hp hq hr hs hpq hqr hrs i)
    rw [card_range, nsmul_eq_mul] at this
    refine this.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hdeg) (by positivity))
  have hm5 : mass W5 ≤ mass (cyclotomic M ℤ) * mass W := by
    refine (mass_mul_le _ _).trans ?_
    rw [mass_expand ht.pos]
  have hmΦ := mass_nonneg (cyclotomic M ℤ)
  have hmW0 := mass_nonneg W
  have hP5 : (0 : ℤ) ≤ 7 * p ^ 7 * q ^ 3 * r := by positivity
  have hP4 : (0 : ℤ) ≤ (M : ℤ) * (7 * p ^ 3 * q) := by positivity
  have hb : 270 * mass W5 ≤ (M : ℤ) * (7 * p ^ 3 * q) * (4 * p ^ 4 * q ^ 2 * r) := by
    calc 270 * mass W5 ≤ (30 * mass (cyclotomic M ℤ)) * (9 * mass W) := by nlinarith
      _ ≤ (M * (7 * p ^ 3 * q)) * (4 * p ^ 4 * q ^ 2 * r) :=
          mul_le_mul hmass4 hmW (by positivity) hP4
  have hfin : 270 * (2 * (135 * |(cyclotomic (M * t * u) ℤ).coeff n|))
      ≤ 7 * p ^ 7 * q ^ 3 * r * ((M : ℤ) * (7 * p ^ 3 * q) * (4 * p ^ 4 * q ^ 2 * r)) := by
    calc 270 * (2 * (135 * |(cyclotomic (M * t * u) ℤ).coeff n|))
        ≤ 270 * (7 * p ^ 7 * q ^ 3 * r * mass W5) := by linarith
      _ = 7 * p ^ 7 * q ^ 3 * r * (270 * mass W5) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hb hP5
  have e : (cyclotomic (p * q * r * s * t * u) ℤ) = cyclotomic (M * t * u) ℤ := by rw [hM]
  rw [e]
  rw [hM] at hfin
  push_cast at hfin
  nlinarith

end HigherBound
