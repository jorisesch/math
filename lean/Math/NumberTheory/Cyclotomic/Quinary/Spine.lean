import Math.NumberTheory.Cyclotomic.Quinary.ParentLone
import Math.NumberTheory.Cyclotomic.Quinary.PmOne

/-!
# The spine of Elder's five-prime conjecture

Elder's conjecture says that `Φ_pqrst` is never flat for odd primes `p < q < r < s < t`.
This file proves the conjecture for `5 ≤ p` in the two cases where one of the large primes is
large compared with the rest, from four lemmas that are stated here as hypotheses (they are
open). Write `m = pqr`, `D = φ(m)`, `E = m - D` and `g = φ(pq)`.

* **A2** (four primes, height two): for primes `5 ≤ p < q < r` and a prime `s` with
  `pqr < s`, if every coefficient of `Φ_pqrs` has absolute value at most `2`, then
  `s ≡ ±1 (mod pqr)`.
* **A2low** (the small fourth prime, kept apart): for primes `5 ≤ p < q < r < s` with
  `s < pqr`, `Φ_pqrs` has a coefficient of absolute value at least `3`.
* **A4** (two `±1` classes): for primes `5 ≤ p < q < r < s < t` with `s ≡ ±1` and `t ≡ ±1`
  modulo `pqr`, and `t ≢ ±1 (mod pqrs)`, `Φ_pqrst` is not flat.
* **T5** (tower bases): for primes `5 ≤ p < q < r < s < t` with `s ≡ ±1 (mod pqr)`,
  `pqrs < t` and `t ≢ ±1 (mod pqrs)`, `Φ_pqrst` is not flat.

The class `t ≡ ±1 (mod pqrs)` is left out of A4 and T5 because it is proved for every base
(`exists_coeff_two_of_pm_one`, PmOne.lean).

* **Case II** (`case_two`): if `T(m) < s`, where `T(m) < s` means that one of `2DE`,
  `6Dg(p + q - 1)`, `24Dg(p - 1)` is below `s` (`ParentBig`), then A2 and A4 give that
  `Φ_pqrst` is not flat. The parents `Φ_pqrs` and `Φ_pqrt` of a flat `Φ_pqrst` have height at
  most `2` (`quinary_parents_lone`, ParentLone.lean), every threshold is above `pqr`
  (`lt_of_parentBig`), so A2 puts `s` and `t` in the classes `±1 (mod pqr)`.
* **Case I** (`case_one`): if `pqrs < t`, then A2, A2low and T5 give that `Φ_pqrst` is not
  flat. The parent `Φ_pqrs` has height at most `2` by the one-sided identity with `v = t`
  (`parent_height`), with no condition on `s`; A2 or A2low (by the size of `s`) makes `pqrs`
  a tower base. In fact `pqrs - φ(pqrs) < t` is enough for this step (`tower_of_flat`).
* **What is left** (`flat_case_three`): with the four lemmas, a flat `Φ_pqrst` with `5 ≤ p`
  has `s` at most each of the three thresholds and `t < pqrs` (Case III of the plan).

Each hypothesis is a `Prop` (`A2`, `A2low`, `A4`, `T5`), so closing one of them in Lean
removes it from the statements below.

**A2 is false** (`notes/coordinated-proof/a2-counterexample.md`: `(5, 19, 7411, 5595691)` has
height `2` with `s ≡ 1/96 (mod pqr)`). The theorems above stay true as implications but rest on
a false hypothesis. The last section restates the spine with hypotheses that are not refuted:

* **B2** (Case II minus the parent step): `T(m) < s`, `A(pqrs) ≤ 2`, `A(pqrt) ≤ 2` ⇒ not flat.
* **B1** (Case I minus the parent step): `pqrs < t`, `A(pqrs) ≤ 2` ⇒ not flat.
* **A2′** (conjecture): `pqr < s`, `A(pqrs) ≤ 2` ⇒ `s ≡ ±1` or `s w ≡ ±1 (mod pqr)` for some
  `w ≥ 2` with `w ≡ 1 (mod pq)` and `φ(pq) w < r` (`Cls`, `WCls`).
* **A4′**: A4 on the pairs of classes A2′ allows with `s` or `t` in a `w` class.
* **T5′**: T5 for bases with `s` in a `w` class.

`b2_of_split` (A2′ + A4 + A4′ ⇒ B2), `b1_of_split` (A2′ + A2low + T5 + T5′ ⇒ B1),
`case_two_B`, `case_one_B` and `flat_case_three_B` (what is left with B1 and B2).
-/

open Polynomial

namespace Quinary.Spine

/-- `Φ_n` is flat: every coefficient has absolute value at most `1`. -/
def Flat (n : ℕ) : Prop := ∀ k, |(cyclotomic n ℤ).coeff k| ≤ 1

/-- `a ≡ ±1 (mod m)`, written with remainders. -/
def PmOneMod (a m : ℕ) : Prop := a % m = 1 ∨ a % m = m - 1

/-- **Lemma A2** (open): for primes `5 ≤ p < q < r` and a prime `s` with `pqr < s`, a
`Φ_pqrs` of height at most `2` has `s ≡ ±1 (mod pqr)`. -/
def A2 : Prop :=
  ∀ ⦃p q r s : ℕ⦄, p.Prime → q.Prime → r.Prime → s.Prime → 5 ≤ p → p < q → q < r →
    p * q * r < s → (∀ i, |(cyclotomic (p * q * r * s) ℤ).coeff i| ≤ 2) → PmOneMod s (p * q * r)

/-- **Lemma A2, small fourth prime** (open): for primes `5 ≤ p < q < r < s` with `s < pqr`,
`Φ_pqrs` has a coefficient of absolute value at least `3`. Only Case I uses it. -/
def A2low : Prop :=
  ∀ ⦃p q r s : ℕ⦄, p.Prime → q.Prime → r.Prime → s.Prime → 5 ≤ p → p < q → q < r → r < s →
    s < p * q * r → ∃ i, 3 ≤ |(cyclotomic (p * q * r * s) ℤ).coeff i|

/-- **Lemma A4** (open): for primes `5 ≤ p < q < r < s < t` with `s, t ≡ ±1 (mod pqr)`,
`Φ_pqrst` is not flat. The class `t ≡ ±1 (mod pqrs)` is excluded since it is proved. -/
def A4 : Prop :=
  ∀ ⦃p q r s t : ℕ⦄, p.Prime → q.Prime → r.Prime → s.Prime → t.Prime → 5 ≤ p → p < q →
    q < r → r < s → s < t → PmOneMod s (p * q * r) → PmOneMod t (p * q * r) →
    ¬ PmOneMod t (p * q * r * s) → ¬ Flat (p * q * r * s * t)

/-- **Lemma T5** (open): over a tower base (`s ≡ ±1 (mod pqr)`), `Φ_pqrst` is not flat for
`pqrs < t` with `t ≢ ±1 (mod pqrs)`. -/
def T5 : Prop :=
  ∀ ⦃p q r s t : ℕ⦄, p.Prime → q.Prime → r.Prime → s.Prime → t.Prime → 5 ≤ p → p < q →
    q < r → r < s → s < t → PmOneMod s (p * q * r) → p * q * r * s < t →
    ¬ PmOneMod t (p * q * r * s) → ¬ Flat (p * q * r * s * t)

/-- The proved class: `t ≡ ±1 (mod pqrs)` is never flat (PmOne.lean). -/
theorem not_flat_pm_one {p q r s t : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (ht : t.Prime) (hp3 : 3 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (ht1 : PmOneMod t (p * q * r * s)) : ¬ Flat (p * q * r * s * t) := by
  intro hflat
  obtain ⟨N, hN⟩ := exists_coeff_two_of_pm_one hp hq hr hs ht hp3 hpq hqr hrs ht1
  have := hflat N
  omega

/-- `φ(pqr) = (p - 1)(q - 1)(r - 1)` for primes `p < q < r`. -/
lemma totient_three {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q)
    (hqr : q < r) : (p * q * r).totient = (p - 1) * (q - 1) * (r - 1) := by
  have hcop : Nat.Coprime (p * q) r :=
    Nat.Coprime.mul_left ((Nat.coprime_primes hp hr).2 (by omega))
      ((Nat.coprime_primes hq hr).2 (by omega))
  rw [Nat.totient_mul hcop, Nat.totient_mul ((Nat.coprime_primes hp hq).2 hpq.ne),
    Nat.totient_prime hp, Nat.totient_prime hq, Nat.totient_prime hr]

/-- For `5 ≤ p < q < r`, `pqr < 2 φ(pqr)`. -/
lemma lt_two_totient {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hp5 : 5 ≤ p)
    (hpq : p < q) (hqr : q < r) : p * q * r < 2 * (p * q * r).totient := by
  rw [totient_three hp hq hr hpq hqr]
  obtain ⟨a, rfl⟩ : ∃ a, p = a + 4 := ⟨p - 4, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, q = b + 4 := ⟨q - 4, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, r = c + 4 := ⟨r - 4, by omega⟩
  simp only [show a + 4 - 1 = a + 3 by omega, show b + 4 - 1 = b + 3 by omega,
    show c + 4 - 1 = c + 3 by omega]
  nlinarith [Nat.zero_le (a * b), Nat.zero_le (a * c), Nat.zero_le (b * c),
    Nat.zero_le (a * b * c)]

/-- Every parent threshold is above `pqr` when `5 ≤ p`, so Case II never meets `s < pqr`. -/
lemma lt_of_parentBig {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp5 : 5 ≤ p) (hpq : p < q) (hqr : q < r) (hbig : ParentBig p q r s) : p * q * r < s := by
  have h2 := lt_two_totient hp hq hr hp5 hpq hqr
  have hE : 1 ≤ p * q * r - (p * q * r).totient := by
    have h1 : 1 < p * q * r := by
      have := Nat.mul_le_mul (Nat.mul_le_mul hp.two_le hq.two_le) hr.two_le
      omega
    have := Nat.totient_lt (p * q * r) h1; omega
  have hg : 1 ≤ (p * q).totient := Nat.totient_pos.2 (Nat.mul_pos hp.pos hq.pos)
  unfold ParentBig at hbig
  set D := (p * q * r).totient
  rcases hbig with h | h | h
  · have : 2 * D ≤ 2 * D * (p * q * r - D) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  · have h1 : 1 ≤ p + q - 1 := by omega
    have : 2 * D ≤ 6 * D * (p * q).totient * (p + q - 1) := by
      calc 2 * D ≤ 6 * D * 1 * 1 := by omega
        _ ≤ 6 * D * (p * q).totient * (p + q - 1) := by gcongr
    omega
  · have h1 : 1 ≤ p - 1 := by omega
    have : 2 * D ≤ 24 * D * (p * q).totient * (p - 1) := by
      calc 2 * D ≤ 24 * D * 1 * 1 := by omega
        _ ≤ 24 * D * (p * q).totient * (p - 1) := by gcongr
    omega

/-- **Case II.** For primes `5 ≤ p < q < r < s < t` with `T(m) < s`, that is one of `2DE`,
`6Dg(p + q - 1)`, `24Dg(p - 1)` below `s` (`m = pqr`, `D = φ(m)`, `E = m - D`,
`g = φ(pq)`), A2 and A4 imply that `Φ_pqrst` is not flat. Here `pqr < s` holds
automatically, so A2low is not needed. -/
theorem case_two (hA2 : A2) (hA4 : A4) {p q r s t : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hs : s.Prime) (ht : t.Prime) (hp5 : 5 ≤ p) (hpq : p < q) (hqr : q < r)
    (hrs : r < s) (hst : s < t) (hbig : ParentBig p q r s) :
    ¬ Flat (p * q * r * s * t) := by
  intro hflat
  obtain ⟨hs2, ht2⟩ := quinary_parents_lone hp hq hr hs ht hpq hqr hrs hst hbig hflat
  have hms := lt_of_parentBig hp hq hr hp5 hpq hqr hbig
  have hs1 := hA2 hp hq hr hs hp5 hpq hqr hms hs2
  have ht1 := hA2 hp hq hr ht hp5 hpq hqr (lt_trans hms hst) ht2
  by_cases hpm : PmOneMod t (p * q * r * s)
  · exact not_flat_pm_one hp hq hr hs ht (by omega) hpq hqr hrs hpm hflat
  · exact hA4 hp hq hr hs ht hp5 hpq hqr hrs hst hs1 ht1 hpm hflat

/-- `t ∤ pqrs` for a prime `t` above `s`. -/
lemma not_dvd_four {p q r s t : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (ht : t.Prime) (hpq : p < q) (hqr : q < r) (hrs : r < s) (hst : s < t) :
    ¬ t ∣ p * q * r * s := by
  intro h
  rcases (Nat.Prime.dvd_mul ht).1 h with h | h
  · exact not_dvd_of_prime_gt hp hq hr ht (by omega) (by omega) (by omega) h
  · exact absurd (Nat.le_of_dvd hs.pos h) (by omega)

/-- A flat `Φ_pqrst` with `pqrs - φ(pqrs) < t` sits over a tower base: A2 (for `pqr < s`)
and A2low (for `s < pqr`) give `s ≡ ±1 (mod pqr)`. -/
theorem tower_of_flat (hA2 : A2) (hA2low : A2low) {p q r s t : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime) (hp5 : 5 ≤ p) (hpq : p < q)
    (hqr : q < r) (hrs : r < s) (hst : s < t)
    (hbig : p * q * r * s < t + (p * q * r * s).totient)
    (hflat : Flat (p * q * r * s * t)) : PmOneMod s (p * q * r) := by
  have hM : 2 ≤ p * q * r * s :=
    calc 2 ≤ p := hp.two_le
      _ ≤ p * q := Nat.le_mul_of_pos_right p hq.pos
      _ ≤ p * q * r := Nat.le_mul_of_pos_right _ hr.pos
      _ ≤ p * q * r * s := Nat.le_mul_of_pos_right _ hs.pos
  have h2 : ∀ i, |(cyclotomic (p * q * r * s) ℤ).coeff i| ≤ 2 := fun i =>
    parent_height hM ht (not_dvd_four hp hq hr hs ht hpq hqr hrs hst) hbig hflat i
  rcases lt_trichotomy s (p * q * r) with hlt | heq | hgt
  · obtain ⟨i, hi⟩ := hA2low hp hq hr hs hp5 hpq hqr hrs hlt
    have := h2 i
    omega
  · exact absurd heq (fun h => not_dvd_of_prime_gt hp hq hr hs (by omega) (by omega) hrs
      (h ▸ dvd_rfl))
  · exact hA2 hp hq hr hs hp5 hpq hqr hgt h2

/-- **Case I.** For primes `5 ≤ p < q < r < s < t` with `pqrs < t`, A2 and T5 imply that
`Φ_pqrst` is not flat. No condition on `s`. -/
theorem case_one (hA2 : A2) (hA2low : A2low) (hT5 : T5) {p q r s t : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hs : s.Prime) (ht : t.Prime) (hp5 : 5 ≤ p) (hpq : p < q) (hqr : q < r)
    (hrs : r < s) (hst : s < t) (hbig : p * q * r * s < t) :
    ¬ Flat (p * q * r * s * t) := by
  intro hflat
  have hs1 := tower_of_flat hA2 hA2low hp hq hr hs ht hp5 hpq hqr hrs hst (by omega) hflat
  by_cases hpm : PmOneMod t (p * q * r * s)
  · exact not_flat_pm_one hp hq hr hs ht (by omega) hpq hqr hrs hpm hflat
  · exact hT5 hp hq hr hs ht hp5 hpq hqr hrs hst hs1 hbig hpm hflat

/-- **What the spine leaves.** With A2, A2low, A4 and T5, a flat `Φ_pqrst` with `5 ≤ p` has
`t < pqrs` and `s` at most each of `2DE`, `6Dg(p + q - 1)`, `24Dg(p - 1)` (`m = pqr`,
`D = φ(m)`, `E = m - D`, `g = φ(pq)`): this is Case III of the plan. -/
theorem flat_case_three (hA2 : A2) (hA2low : A2low) (hA4 : A4) (hT5 : T5) {p q r s t : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime) (hp5 : 5 ≤ p)
    (hpq : p < q) (hqr : q < r) (hrs : r < s) (hst : s < t)
    (hflat : Flat (p * q * r * s * t)) :
    ¬ ParentBig p q r s ∧ t < p * q * r * s := by
  refine ⟨fun h => case_two hA2 hA4 hp hq hr hs ht hp5 hpq hqr hrs hst h hflat, ?_⟩
  by_contra h
  have hne : t ≠ p * q * r * s := by
    rintro rfl
    exact not_dvd_four hp hq hr hs ht hpq hqr hrs hst dvd_rfl
  exact case_one hA2 hA2low hT5 hp hq hr hs ht hp5 hpq hqr hrs hst (by omega) hflat

/-! ## Thresholds on the largest prime

The parent `Φ_pqrs` is obtained from `Φ_pqrst` by the lone-monomial identity with `v = t`, so
its height bound needs a threshold on `t` only, with no condition on `s`. This shrinks
Case III. -/

/-- A flat `Φ_pqrst` has `A(pqrs) ≤ 2` as soon as one of `2DE`, `6Dg(p + q - 1)`,
`24Dg(p - 1)` is below `t`. No condition on `s`. -/
theorem parent_of_big_t {p q r s t : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (ht : t.Prime) (hpq : p < q) (hqr : q < r) (hrs : r < s) (hst : s < t)
    (hbig : ParentBig p q r t) (hflat : Flat (p * q * r * s * t)) (i : ℕ) :
    |(cyclotomic (p * q * r * s) ℤ).coeff i| ≤ 2 := by
  have hm2 : 2 ≤ p * q * r :=
    le_trans (two_le_mul_of_prime hp hq) (Nat.le_mul_of_pos_right _ hr.pos)
  obtain ⟨-, -, hspqr, htN, hts, -, -⟩ :=
    not_dvd_facts hp hq hr hs ht hpq hqr hrs (by omega) hst.ne'
  rcases hbig with h | h | h
  · exact parent_height_lone_two hm2 hs hspqr ht htN hts h hflat i
  · exact parent_height_lone_three hp hq hr hs ht hpq hqr hrs (by omega) hst.ne' h hflat i
  · exact parent_height_lone_four hp hq hr hs ht hpq hqr hrs (by omega) hst.ne' h hflat i

/-- With A2 and A2low, a four-prime `Φ_pqrs` of height at most `2` has `s ≡ ±1 (mod pqr)`. -/
theorem pm_one_of_height_two (hA2 : A2) (hA2low : A2low) {p q r s : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (hp5 : 5 ≤ p) (hpq : p < q) (hqr : q < r)
    (hrs : r < s) (h2 : ∀ i, |(cyclotomic (p * q * r * s) ℤ).coeff i| ≤ 2) :
    PmOneMod s (p * q * r) := by
  rcases lt_trichotomy s (p * q * r) with hlt | heq | hgt
  · obtain ⟨i, hi⟩ := hA2low hp hq hr hs hp5 hpq hqr hrs hlt
    have := h2 i
    omega
  · exact absurd heq (fun h => not_dvd_of_prime_gt hp hq hr hs (by omega) (by omega) hrs
      (h ▸ dvd_rfl))
  · exact hA2 hp hq hr hs hp5 hpq hqr hgt h2

/-- **Tower from the largest prime.** With A2 and A2low, a flat `Φ_pqrst` with one of the
thresholds below `t` has `s ≡ ±1 (mod pqr)`. -/
theorem tower_of_big_t (hA2 : A2) (hA2low : A2low) {p q r s t : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime) (hp5 : 5 ≤ p) (hpq : p < q)
    (hqr : q < r) (hrs : r < s) (hst : s < t) (hbig : ParentBig p q r t)
    (hflat : Flat (p * q * r * s * t)) : PmOneMod s (p * q * r) :=
  pm_one_of_height_two hA2 hA2low hp hq hr hs hp5 hpq hqr hrs
    (parent_of_big_t hp hq hr hs ht hpq hqr hrs hst hbig hflat)

/-- **What the spine leaves, sharper.** With A2, A2low, A4 and T5, a flat `Φ_pqrst` with
`5 ≤ p` has `t < pqrs`, no threshold below `s`, and either no threshold below `t` (both large
primes at most `T(m)`), or `s ≡ ±1` and `t ≢ ±1 (mod pqr)`. -/
theorem flat_case_three' (hA2 : A2) (hA2low : A2low) (hA4 : A4) (hT5 : T5) {p q r s t : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime) (hp5 : 5 ≤ p)
    (hpq : p < q) (hqr : q < r) (hrs : r < s) (hst : s < t)
    (hflat : Flat (p * q * r * s * t)) :
    ¬ ParentBig p q r s ∧ t < p * q * r * s ∧
      (¬ ParentBig p q r t ∨ (PmOneMod s (p * q * r) ∧ ¬ PmOneMod t (p * q * r))) := by
  obtain ⟨h1, h2⟩ := flat_case_three hA2 hA2low hA4 hT5 hp hq hr hs ht hp5 hpq hqr hrs hst hflat
  refine ⟨h1, h2, ?_⟩
  by_cases hbt : ParentBig p q r t
  · right
    have hs1 := tower_of_big_t hA2 hA2low hp hq hr hs ht hp5 hpq hqr hrs hst hbt hflat
    refine ⟨hs1, fun ht1 => ?_⟩
    by_cases hpm : PmOneMod t (p * q * r * s)
    · exact not_flat_pm_one hp hq hr hs ht (by omega) hpq hqr hrs hpm hflat
    · exact hA4 hp hq hr hs ht hp5 hpq hqr hrs hst hs1 ht1 hpm hflat
  · exact Or.inl hbt

/-! ## The spine after the A2 counterexample -/

/-- `s` lies in a class `±w⁻¹ (mod pqr)` with `2 ≤ w`, `w ≡ 1 (mod pq)` and `φ(pq) w < r`. -/
def WCls (p q r s : ℕ) : Prop :=
  ∃ w, 2 ≤ w ∧ w % (p * q) = 1 ∧ (p * q).totient * w < r ∧ PmOneMod (s * w) (p * q * r)

/-- The classes A2′ allows: `±1` or a `w` class. -/
def Cls (p q r s : ℕ) : Prop := PmOneMod s (p * q * r) ∨ WCls p q r s

/-- **Lemma A2′** (conjecture): a `Φ_pqrs` of height at most `2` with `pqr < s` has `s` in one of
the classes `±1`, `±w⁻¹ (mod pqr)`. -/
def A2' : Prop :=
  ∀ ⦃p q r s : ℕ⦄, p.Prime → q.Prime → r.Prime → s.Prime → 5 ≤ p → p < q → q < r →
    p * q * r < s → (∀ i, |(cyclotomic (p * q * r * s) ℤ).coeff i| ≤ 2) → Cls p q r s

/-- **Lemma A4′** (open): A4 on the pairs of classes of A2′ with `s` or `t` in a `w` class. -/
def A4' : Prop :=
  ∀ ⦃p q r s t : ℕ⦄, p.Prime → q.Prime → r.Prime → s.Prime → t.Prime → 5 ≤ p → p < q →
    q < r → r < s → s < t → Cls p q r s → Cls p q r t → (WCls p q r s ∨ WCls p q r t) →
    ¬ PmOneMod t (p * q * r * s) → ¬ Flat (p * q * r * s * t)

/-- **Lemma T5′** (open): T5 for a base with `s` in a `w` class. -/
def T5' : Prop :=
  ∀ ⦃p q r s t : ℕ⦄, p.Prime → q.Prime → r.Prime → s.Prime → t.Prime → 5 ≤ p → p < q →
    q < r → r < s → s < t → WCls p q r s → p * q * r * s < t →
    ¬ PmOneMod t (p * q * r * s) → ¬ Flat (p * q * r * s * t)

/-- **B2** (Case II minus the parent step, open). -/
def B2 : Prop :=
  ∀ ⦃p q r s t : ℕ⦄, p.Prime → q.Prime → r.Prime → s.Prime → t.Prime → 5 ≤ p → p < q →
    q < r → r < s → s < t → ParentBig p q r s →
    (∀ i, |(cyclotomic (p * q * r * s) ℤ).coeff i| ≤ 2) →
    (∀ i, |(cyclotomic (p * q * r * t) ℤ).coeff i| ≤ 2) → ¬ Flat (p * q * r * s * t)

/-- **B1** (Case I minus the parent step, open). -/
def B1 : Prop :=
  ∀ ⦃p q r s t : ℕ⦄, p.Prime → q.Prime → r.Prime → s.Prime → t.Prime → 5 ≤ p → p < q →
    q < r → r < s → s < t → p * q * r * s < t →
    (∀ i, |(cyclotomic (p * q * r * s) ℤ).coeff i| ≤ 2) → ¬ Flat (p * q * r * s * t)

/-- A2′, A4 and A4′ give B2. -/
theorem b2_of_split (hA2' : A2') (hA4 : A4) (hA4' : A4') : B2 := by
  intro p q r s t hp hq hr hs ht hp5 hpq hqr hrs hst hbig hs2 ht2 hflat
  have hms := lt_of_parentBig hp hq hr hp5 hpq hqr hbig
  have hs1 := hA2' hp hq hr hs hp5 hpq hqr hms hs2
  have ht1 := hA2' hp hq hr ht hp5 hpq hqr (lt_trans hms hst) ht2
  by_cases hpm : PmOneMod t (p * q * r * s)
  · exact not_flat_pm_one hp hq hr hs ht (by omega) hpq hqr hrs hpm hflat
  rcases hs1 with hs1 | hs1
  · rcases ht1 with ht1 | ht1
    · exact hA4 hp hq hr hs ht hp5 hpq hqr hrs hst hs1 ht1 hpm hflat
    · exact hA4' hp hq hr hs ht hp5 hpq hqr hrs hst (Or.inl hs1) (Or.inr ht1) (Or.inr ht1) hpm
        hflat
  · exact hA4' hp hq hr hs ht hp5 hpq hqr hrs hst (Or.inr hs1) ht1 (Or.inl hs1) hpm hflat

/-- A2′, A2low, T5 and T5′ give B1. -/
theorem b1_of_split (hA2' : A2') (hA2low : A2low) (hT5 : T5) (hT5' : T5') : B1 := by
  intro p q r s t hp hq hr hs ht hp5 hpq hqr hrs hst hbig h2 hflat
  by_cases hpm : PmOneMod t (p * q * r * s)
  · exact not_flat_pm_one hp hq hr hs ht (by omega) hpq hqr hrs hpm hflat
  rcases lt_trichotomy s (p * q * r) with hlt | heq | hgt
  · obtain ⟨i, hi⟩ := hA2low hp hq hr hs hp5 hpq hqr hrs hlt
    have := h2 i
    omega
  · exact absurd heq (fun h => not_dvd_of_prime_gt hp hq hr hs (by omega) (by omega) hrs
      (h ▸ dvd_rfl))
  · rcases hA2' hp hq hr hs hp5 hpq hqr hgt h2 with hs1 | hs1
    · exact hT5 hp hq hr hs ht hp5 hpq hqr hrs hst hs1 hbig hpm hflat
    · exact hT5' hp hq hr hs ht hp5 hpq hqr hrs hst hs1 hbig hpm hflat

/-- **Case II from B2.** -/
theorem case_two_B (hB2 : B2) {p q r s t : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (ht : t.Prime) (hp5 : 5 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hst : s < t) (hbig : ParentBig p q r s) : ¬ Flat (p * q * r * s * t) := by
  intro hflat
  obtain ⟨hs2, ht2⟩ := quinary_parents_lone hp hq hr hs ht hpq hqr hrs hst hbig hflat
  exact hB2 hp hq hr hs ht hp5 hpq hqr hrs hst hbig hs2 ht2 hflat

/-- **Case I from B1.** -/
theorem case_one_B (hB1 : B1) {p q r s t : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (ht : t.Prime) (hp5 : 5 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hst : s < t) (hbig : p * q * r * s < t) : ¬ Flat (p * q * r * s * t) := by
  intro hflat
  have hM : 2 ≤ p * q * r * s :=
    calc 2 ≤ p := hp.two_le
      _ ≤ p * q := Nat.le_mul_of_pos_right p hq.pos
      _ ≤ p * q * r := Nat.le_mul_of_pos_right _ hr.pos
      _ ≤ p * q * r * s := Nat.le_mul_of_pos_right _ hs.pos
  have h2 : ∀ i, |(cyclotomic (p * q * r * s) ℤ).coeff i| ≤ 2 := fun i =>
    parent_height hM ht (not_dvd_four hp hq hr hs ht hpq hqr hrs hst) (by omega) hflat i
  exact hB1 hp hq hr hs ht hp5 hpq hqr hrs hst hbig h2 hflat

/-- **What the spine leaves, with B1 and B2.** A flat `Φ_pqrst` with `5 ≤ p` has no threshold
below `s`, `t < pqrs`, and if a threshold is below `t` then `A(pqrs) ≤ 2`. -/
theorem flat_case_three_B (hB1 : B1) (hB2 : B2) {p q r s t : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hs : s.Prime) (ht : t.Prime) (hp5 : 5 ≤ p) (hpq : p < q) (hqr : q < r)
    (hrs : r < s) (hst : s < t) (hflat : Flat (p * q * r * s * t)) :
    ¬ ParentBig p q r s ∧ t < p * q * r * s ∧
      (¬ ParentBig p q r t ∨ ∀ i, |(cyclotomic (p * q * r * s) ℤ).coeff i| ≤ 2) := by
  refine ⟨fun h => case_two_B hB2 hp hq hr hs ht hp5 hpq hqr hrs hst h hflat, ?_, ?_⟩
  · by_contra h
    have hne : t ≠ p * q * r * s := by
      rintro rfl
      exact not_dvd_four hp hq hr hs ht hpq hqr hrs hst dvd_rfl
    exact case_one_B hB1 hp hq hr hs ht hp5 hpq hqr hrs hst (by omega) hflat
  · by_cases hbt : ParentBig p q r t
    · exact Or.inr (parent_of_big_t hp hq hr hs ht hpq hqr hrs hst hbt hflat)
    · exact Or.inl hbt

end Quinary.Spine
