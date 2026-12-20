import Math.NumberTheory.Cyclotomic.QuaternaryBound.SevenThirty.Pair57
import Math.NumberTheory.Cyclotomic.QuaternaryBound.SevenThirty.CheckSmall
import Math.NumberTheory.Cyclotomic.QuaternaryBound.SevenThirty.CheckLarge
import Math.NumberTheory.Cyclotomic.Quaternary.Main35
import Math.NumberTheory.Cyclotomic.TernaryTwoThirds.Main

/-!
# The constant 7/30 for four primes

For primes p < q < r < s every coefficient a of Φ_pqrs satisfies 30·|a| ≤ 7·p³·q, i.e.
A(pqrs) ≤ (7/30)·p³·q. This is the Lean formalization of an OpenAI model's draft argument.

* p = 2: Φ_{2m}(x) = Φ_m(−x) and the ternary bound 3·|a| ≤ 2q give 30·|a| ≤ 20q.
* (p, q) = (3, 5): |a| ≤ 10 (`Quaternary.M35_upper`).
* (p, q) = (5, 7): 2·|a| ≤ 385 from the exact split pairs (`main57`).
* other p < 101: `column_reduction` with the finite inequality `small_good`, checked by
  `native_decide` for each odd prime p < 101 (`checkP_small`).
* p ≥ 101: `column_reduction` with `large_good`, from the box certificate `boxes_ok`.

The three finite checks use `native_decide` (`checkP_small`, `check57_ok`, `boxes_ok`).
-/

open Polynomial

namespace QuaternaryBound

lemma coeff_comp_neg_X (f : ℤ[X]) (n : ℕ) : (f.comp (-X)).coeff n = (-1) ^ n * f.coeff n := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [add_comp, coeff_add, coeff_add, hf, hg, mul_add]
  | monomial k a =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, X_pow_comp, neg_pow, ← mul_assoc,
      show (C a * (-1) ^ k : ℤ[X]) = C (a * (-1) ^ k) by rw [C_mul, C_pow, C_neg, C_1],
      coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    split_ifs with h
    · subst h; ring
    · ring

/-- p = 2. -/
theorem seven_thirty_two {q r s : ℕ} (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (h2q : 2 < q)
    (hqr : q < r) (hrs : r < s) (n : ℕ) :
    30 * |(cyclotomic (2 * q * r * s) ℤ).coeff n| ≤ 7 * 2 ^ 3 * q := by
  have hqo := hq.odd_of_ne_two (by omega)
  have hro := hr.odd_of_ne_two (by omega)
  have hso := hs.odd_of_ne_two (by omega)
  have hodd : Odd (q * r * s) := (hqo.mul hro).mul hso
  have h1 : 1 < q * r * s := by
    have := Nat.mul_le_mul (Nat.mul_le_mul hq.two_le hr.two_le) hs.two_le
    omega
  rw [show 2 * q * r * s = 2 * (q * r * s) by ring, M17.cyclotomic_two_mul_odd _ hodd h1,
    coeff_comp_neg_X, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have := dt_two_thirds hq hr hs hqr hrs n
  have hq0 : (0 : ℤ) ≤ q := by positivity
  push_cast
  linarith

lemma Z_of {p X q : ℕ} (h : 15 * X ≤ 7 * p ^ 2 * q) :
    ((p * X : ℕ) : ℤ) ≤ ((7 * p ^ 3 * q / 15 : ℕ) : ℤ) := by
  have h' : p * X * 15 ≤ 7 * p ^ 3 * q := by
    have := Nat.mul_le_mul_left p h
    calc p * X * 15 = p * (15 * X) := by ring
      _ ≤ p * (7 * p ^ 2 * q) := this
      _ = 7 * p ^ 3 * q := by ring
  exact_mod_cast (Nat.le_div_iff_mul_le (by norm_num)).2 h'

lemma of_Z {p q : ℕ} {c : ℤ} (h : 2 * |c| ≤ ((7 * p ^ 3 * q / 15 : ℕ) : ℤ)) :
    30 * |c| ≤ 7 * p ^ 3 * q := by
  have h1 : 7 * p ^ 3 * q / 15 * 15 ≤ 7 * p ^ 3 * q := Nat.div_mul_le_self _ _
  have h2 : ((7 * p ^ 3 * q / 15 : ℕ) : ℤ) * 15 ≤ 7 * p ^ 3 * q := by exact_mod_cast h1
  linarith

lemma prime_lt_101_mem {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hp101 : p < 101) :
    p ∈ ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
      97] : List ℕ) := by
  interval_cases p <;> first | decide | (exfalso; norm_num at hp)

/-- The case p ≥ 3, (p, q) ≠ (3, 5), when ‖s⁻¹‖ ≤ ‖r⁻¹‖ modulo p. -/
theorem seven_thirty_core {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (hp3 : 3 ≤ p) (hpq : p < q) (hrp : r ≠ p) (hrq : r ≠ q) (hsp : s ≠ p)
    (hsq : s ≠ q) (hsr : s ≠ r) (h35 : ¬ (p = 3 ∧ q = 5))
    (hd : min (dtA p q s q) (p - dtA p q s q) ≤ min (dtA p q r q) (p - dtA p q r q)) (n : ℕ) :
    30 * |(cyclotomic (p * q * r * s) ℤ).coeff n| ≤ 7 * p ^ 3 * q := by
  by_cases h57 : p = 5 ∧ q = 7
  · obtain ⟨rfl, rfl⟩ := h57
    have := main57 check57_ok hr hs hrp hrq hsp hsq hsr hd n
    norm_num
    linarith
  have := Fact.mk hp
  have cpq : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 hpq.ne
  have cqr : Nat.Coprime q r := (Nat.coprime_primes hq hr).2 (Ne.symm hrq)
  have crp : Nat.Coprime r p := (Nat.coprime_primes hr hp).2 hrp
  have cqs : Nat.Coprime q s := (Nat.coprime_primes hq hs).2 (Ne.symm hsq)
  have csp : Nat.Coprime s p := (Nat.coprime_primes hs hp).2 hsp
  have tr : DtTriple p q r := ⟨hp.two_le, hq.two_le, hr.two_le, cpq, cqr, crp⟩
  have ts : DtTriple p q s := ⟨hp.two_le, hq.two_le, hs.two_le, cpq, cqs, csp⟩
  have hwr : dtA p q r q * r ≡ 1 [MOD p] := dtA_inv tr
  have hts : dtA p q s q * s ≡ 1 [MOD p] := dtA_inv ts
  have huq : dtA p q r r * q ≡ 1 [MOD p] := by
    have := dtA_inv tr.swap
    rwa [dtA_swap] at this
  have hw1 := pos_of_mul_modEq_one hp.one_lt hwr
  have ht1 := pos_of_mul_modEq_one hp.one_lt hts
  have hup : dtA p q r r < p := dtA_lt q r _
  have hwp : dtA p q r q < p := dtA_lt q r _
  have htp : dtA p q s q < p := dtA_lt q s _
  have huq' : dtA p q r r * q % p = 1 := by
    have : dtA p q r r * q % p = 1 % p := huq
    rwa [Nat.mod_eq_of_lt hp.one_lt] at this
  have hpo : p % 2 = 1 := Nat.odd_iff.1 (hp.odd_of_ne_two (by omega))
  have hqo : q % 2 = 1 := Nat.odd_iff.1 (hq.odd_of_ne_two (by omega))
  have hB1 : 1 ≤ min (dtA p q r q) (p - dtA p q r q) := by omega
  have hB2 : 2 * min (dtA p q r q) (p - dtA p q r q) ≤ p := by omega
  have hd1 : 1 ≤ min (dtA p q s q) (p - dtA p q s q) := by omega
  apply of_Z
  rcases lt_or_ge p 101 with hp101 | hp101
  · have hchk : STC.checkP p = true :=
      List.all_eq_true.1 checkP_small p (prime_lt_101_mem hp hp3 hp101)
    have hK : STC.k0 p (q % p) ≤ q / p := by
      have hq1 : 1 ≤ q / p := (Nat.one_le_div_iff (by omega)).2 hpq.le
      unfold STC.k0
      split_ifs with h1 h2
      · -- p = 3, q ≡ 2 mod 3, q ≠ 5
        obtain ⟨rfl, hρ⟩ := h1
        have : q ≠ 5 := fun h => h35 ⟨rfl, h⟩
        omega
      · obtain ⟨rfl, hρ⟩ := h2
        have : q ≠ 7 := fun h => h57 ⟨rfl, h⟩
        omega
      · exact hq1
    exact column_reduction hp hq hr hs hpq hrp hrq hsp hsq hsr hp3 hd
      (smallSel p q (dtA p q r r) (min (dtA p q r q) (p - dtA p q r q))
        (min (dtA p q s q) (p - dtA p q s q)))
      (fun b W => smallSel_ok hd hB2 b W) _
      (fun a a' b haa hab hb => Z_of (small_good hchk hpo hqo hup huq' hB1 hB2 hd1 hd hK
        a a' b haa hab hb)) n
  · exact column_reduction hp hq hr hs hpq hrp hrq hsp hsq hsr hp3 hd
      (bestSel p q (min (dtA p q r q) (p - dtA p q r q)) (min (dtA p q s q) (p - dtA p q s q)))
      (fun b W => bestSel_ok hd hB2 b W) _
      (fun a a' b haa hab hb => Z_of (large_good boxes_ok hpo hp101 hpq hup.le hB2 hd
        a a' b haa hab hb)) n

/-- **The constant 7/30 for four primes.** For primes p < q < r < s, every coefficient a of
Φ_pqrs satisfies 30·|a| ≤ 7·p³·q, i.e. A(pqrs) ≤ (7/30)·p³·q. -/
theorem quaternary_bound_seven_thirty {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hs : s.Prime) (hpq : p < q) (hqr : q < r) (hrs : r < s) (n : ℕ) :
    30 * |(cyclotomic (p * q * r * s) ℤ).coeff n| ≤ 7 * p ^ 3 * q := by
  by_cases h2 : p = 2
  · subst h2; exact seven_thirty_two hq hr hs hpq hqr hrs n
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  by_cases h35 : p = 3 ∧ q = 5
  · obtain ⟨rfl, rfl⟩ := h35
    have := Quaternary.M35_upper r s hr hs hqr hrs n
    norm_num
    linarith
  rcases le_total (min (dtA p q s q) (p - dtA p q s q)) (min (dtA p q r q) (p - dtA p q r q))
    with h | h
  · exact seven_thirty_core hp hq hr hs hp3 hpq (by omega) (by omega) (by omega) (by omega)
      (by omega) h35 h n
  · have := seven_thirty_core hp hq hs hr hp3 hpq (by omega) (by omega) (by omega) (by omega)
      (by omega) h35 h n
    rwa [show p * q * s * r = p * q * r * s by ring] at this

end QuaternaryBound
