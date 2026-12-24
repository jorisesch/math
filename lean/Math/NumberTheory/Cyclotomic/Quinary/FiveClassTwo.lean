import Math.NumberTheory.Cyclotomic.Quinary.Low

/-!
# Five primes, `t ≡ ±2 (mod pqrs)`

Let `3 ≤ p < q < r < s < t` be primes and `m = pqrs`. Below `r` the base polynomials are
those of `pq`: `a_m(j) = a_pq(j)` and `ψ_m(n) = ψ_pq(n mod pq)` (`am_lt_r`, `psi_m_lt_r`).
The residue-class formula then turns a coefficient of `Φ_{mt}` into a step-two convolution
of `Φ_pq` with `ψ_pq`:

* `t ≡ 2 (mod m)`, `2k ≤ y < r`:
  `a_{mt}(t k + y - 2k) = - Σ_{j ≤ k} a_pq(j) ψ_pq(y - 2j)` (`coeff_plus`);
* `t ≡ -2 (mod m)`, `k, c < r`:
  `a_{mt}(t k + c) = - Σ_{j ≤ k, 2(k-j) ≤ c} a_pq(j) ψ_pq(c - 2(k-j))` (`coeff_minus`; the
  terms with `2(k - j) > c` land just below `m`, above `deg ψ_m`).

Write `q = 2 p a + ρ` with `ρ = q mod 2p` (odd). If `q ≢ 1 (mod p)` then `ρ ≠ 1`, and:

| class | `ρ` | `k` | offset | coefficient | needs |
|---|---|---|---|---|---|
| `+2` | `ρ > p` | `p(a+1)` | `ρ - p` | `2` | `q + p < r` |
| `+2` | `ρ < p` | `q` | `p - ρ` | `2` | `2q + p - ρ < r` |
| `-2` | `p < ρ < 2p - 1` | `p(a+1)` | `2p(a+1) - 2` | `-2` | `q + p < r` |
| `-2` | `ρ = 2p - 1` | `p(a+1)` | `q` | `-2` | `q + p < r` |
| `-2` | `ρ < p` | `q` | `q + ρ - 2` | `-2` | `q + p < r` |

So `Φ_pqrst` is not flat for `t ≡ ±2 (mod pqrs)` whenever `q ≢ 1 (mod p)` and `2q + p < r`,
with no condition on `s` (`exists_coeff_two`).
-/

set_option linter.unreachableTactic false
set_option linter.unusedTactic false

open Polynomial Finset

namespace Quinary
namespace FiveClassTwo

variable {p q r s : ℕ}

/-- `a_{pqrs}(j) = a_pq(j)` for `j < r`. -/
lemma am_lt_r (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (hpq : p < q)
    (hqr : q < r) (hrs : r < s) (hdiv : ¬ s ∣ p * q * r) {j : ℕ} (hj : j < r) :
    (cyclotomic (p * q * r * s) ℤ).coeff j = (cyclotomic (p * q) ℤ).coeff j := by
  have hM := two_le_mul3 hp hq hr
  have h := class_formula hM hs hdiv 0 j (by omega)
  rw [mul_zero, zero_add] at h
  rw [h, sum_range_one, cyclotomic_coeff_zero ℤ hM, Nat.sub_self, mul_zero, zero_add,
    Nat.mod_eq_of_lt (lt_of_lt_of_le hj (Nat.le_mul_of_pos_left r (Nat.mul_pos hp.pos hq.pos))),
    psi_pqr_lt_r hp hq hr hpq hqr hj]
  ring

/-- `ψ_{pqrs}(n) = ψ_pq(n mod pq)` for `n < r`. -/
lemma psi_m_lt_r (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (hpq : p < q)
    (hqr : q < r) (hrs : r < s) (hdiv : ¬ s ∣ p * q * r) {n : ℕ} (hn : n < r) :
    (psi (p * q * r * s)).coeff n = (psi (p * q)).coeff (n % (p * q)) := by
  rw [psi_pqrs_lt_s hp hq hr hs hdiv (by omega), apqr_lt_r hp hq hr hpq hqr hn, neg_neg]

/-- `2r < φ(pqrs)`. -/
lemma totient_gt (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (hp3 : 3 ≤ p)
    (hpq : p < q) (hqr : q < r) (hrs : r < s) :
    2 * r < (p * q * r * s).totient := by
  have c1 : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 (by omega)
  have c2 : Nat.Coprime (p * q) r :=
    Nat.Coprime.mul_left ((Nat.coprime_primes hp hr).2 (by omega))
      ((Nat.coprime_primes hq hr).2 (by omega))
  have c3 : Nat.Coprime (p * q * r) s :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left ((Nat.coprime_primes hp hs).2 (by omega))
      ((Nat.coprime_primes hq hs).2 (by omega))) ((Nat.coprime_primes hr hs).2 (by omega))
  rw [Nat.totient_mul c3, Nat.totient_mul c2, Nat.totient_mul c1, Nat.totient_prime hp,
    Nat.totient_prime hq, Nat.totient_prime hr, Nat.totient_prime hs]
  have h1 : 2 ≤ p - 1 := by omega
  have h2 : 1 ≤ q - 1 := by omega
  have h3 : 1 ≤ r - 1 := by omega
  have h4 : r + 1 ≤ s - 1 := by
    have := hs.two_le
    rcases hs.eq_two_or_odd with h | h
    · omega
    · rcases hr.eq_two_or_odd with h' | h'
      · omega
      · omega
  have : 2 * 1 * 1 ≤ (p - 1) * (q - 1) * (r - 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
  nlinarith

/-- `t` does not divide `pqrs` when `s < t`. -/
lemma not_dvd {t : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (ht : t.Prime) (hpq : p < q) (hqr : q < r) (hrs : r < s) (hst : s < t) :
    ¬ t ∣ p * q * r * s := by
  intro h
  rcases (Nat.Prime.dvd_mul ht).1 h with h | h
  · rcases (Nat.Prime.dvd_mul ht).1 h with h | h
    · rcases (Nat.Prime.dvd_mul ht).1 h with h | h
      · have := Nat.le_of_dvd hp.pos h; omega
      · have := Nat.le_of_dvd hq.pos h; omega
    · have := Nat.le_of_dvd hr.pos h; omega
  · have := Nat.le_of_dvd hs.pos h; omega

/-- **The class of `2`.** -/
theorem coeff_plus {t : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (ht : t.Prime) (hpq : p < q) (hqr : q < r) (hrs : r < s) (hst : s < t)
    (hdiv : ¬ s ∣ p * q * r) (h2 : t % (p * q * r * s) = 2) {k y : ℕ} (h2k : 2 * k ≤ y)
    (hy : y < r) :
    (cyclotomic (p * q * r * s * t) ℤ).coeff (t * k + (y - 2 * k))
      = - ∑ j ∈ range (k + 1),
          (cyclotomic (p * q) ℤ).coeff j * (psi (p * q)).coeff ((y - 2 * j) % (p * q)) := by
  have hM : 2 ≤ p * q * r * s :=
    le_trans (two_le_mul3 hp hq hr) (Nat.le_mul_of_pos_right _ hs.pos)
  have hrm : r < p * q * r * s := by
    have h1 : r ≤ p * q * r := Nat.le_mul_of_pos_left r (Nat.mul_pos hp.pos hq.pos)
    have h2 : p * q * r < p * q * r * s :=
      lt_mul_of_one_lt_right (by have := two_le_mul3 hp hq hr; omega) hs.one_lt
    omega
  rw [class_formula hM ht (not_dvd hp hq hr hs ht hpq hqr hrs hst) k (y - 2 * k) (by omega)]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  have hjk : j ≤ k := by simpa [Nat.lt_succ_iff] using hj
  have hmod : (t * (k - j) + (y - 2 * k)) % (p * q * r * s) = y - 2 * j := by
    have h1 : t * (k - j) + (y - 2 * k) ≡ 2 * (k - j) + (y - 2 * k) [MOD p * q * r * s] := by
      refine Nat.ModEq.add_right _ (Nat.ModEq.mul_right _ ?_)
      rw [Nat.ModEq, h2, Nat.mod_eq_of_lt (by omega)]
    rw [h1, show 2 * (k - j) + (y - 2 * k) = y - 2 * j by omega]
    exact Nat.mod_eq_of_lt (by omega)
  rw [hmod, am_lt_r hp hq hr hs hpq hqr hrs hdiv (by omega),
    psi_m_lt_r hp hq hr hs hpq hqr hrs hdiv (by omega)]

/-- **The class of `-2`.** -/
theorem coeff_minus {t : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (ht : t.Prime) (hp3 : 3 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s) (hst : s < t)
    (hdiv : ¬ s ∣ p * q * r) (h2 : t % (p * q * r * s) = p * q * r * s - 2) {k c : ℕ}
    (hk : k < r) (hc : c < r) :
    (cyclotomic (p * q * r * s * t) ℤ).coeff (t * k + c)
      = - ∑ j ∈ range (k + 1), (cyclotomic (p * q) ℤ).coeff j *
          (if 2 * (k - j) ≤ c then (psi (p * q)).coeff ((c - 2 * (k - j)) % (p * q)) else 0) := by
  have hφ := totient_gt hp hq hr hs hp3 hpq hqr hrs
  set m := p * q * r * s with hm
  have hφm : m.totient ≤ m := Nat.totient_le m
  have hM : 2 * r < m := lt_of_lt_of_le hφ hφm
  have hm2 : 2 ≤ m := by omega
  rw [class_formula hm2 ht (not_dvd hp hq hr hs ht hpq hqr hrs hst) k c (by omega)]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  have hjk : j ≤ k := by simpa [Nat.lt_succ_iff] using hj
  rw [am_lt_r hp hq hr hs hpq hqr hrs hdiv (by omega)]
  congr 1
  have ht2 : (t + 2) % m = 0 := by
    rw [Nat.add_mod, h2, Nat.mod_eq_of_lt (show 2 < m by omega), Nat.sub_add_cancel (by omega),
      Nat.mod_self]
  obtain ⟨Q, hQ⟩ : m ∣ t + 2 := Nat.dvd_of_mod_eq_zero ht2
  split_ifs with hle
  · have : t * (k - j) + c = m * (Q * (k - j)) + (c - 2 * (k - j)) := by
      have : (t + 2) * (k - j) = m * Q * (k - j) := by rw [hQ]
      rw [← mul_assoc, ← this, add_mul]
      omega
    rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega),
      psi_m_lt_r hp hq hr hs hpq hqr hrs hdiv (by omega)]
  · have hD : 1 ≤ k - j := by omega
    have hQ1 : 1 ≤ Q := by
      rcases Nat.eq_zero_or_pos Q with h0 | h0
      · rw [h0, mul_zero] at hQ; omega
      · exact h0
    have hQD : 1 ≤ Q * (k - j) := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
    have hmQD : m ≤ m * (Q * (k - j)) := Nat.le_mul_of_pos_right _ hQD
    have : t * (k - j) + c = m * (Q * (k - j) - 1) + (m - (2 * (k - j) - c)) := by
      have e1 : (t + 2) * (k - j) = m * (Q * (k - j)) := by rw [hQ, mul_assoc]
      have e2 : m * (Q * (k - j) - 1) = m * (Q * (k - j)) - m := by
        rw [Nat.mul_sub, mul_one]
      rw [e2, ← e1]
      rw [← e1] at hmQD
      rw [add_mul] at hmQD ⊢
      omega
    rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    apply coeff_eq_zero_of_natDegree_lt
    have := psi_natDegree (show 0 < m by omega)
    omega

/-! ### Witnesses -/

/-- `j mod p = j - B` for a multiple `B` of `p` with `B ≤ j < B + p`. -/
lemma mod_eq_sub {p j B : ℕ} (hB : B % p = 0) (h1 : B ≤ j) (h2 : j < B + p) :
    j % p = j - B := by
  obtain ⟨c, rfl⟩ := Nat.dvd_of_mod_eq_zero hB
  rw [show j = p * c + (j - p * c) by omega, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  omega

/-- The common setting: `q = 2 p a + ρ`. -/
lemma setting (hq : q.Prime) (hp3 : 3 ≤ p) (hpq : p < q) :
    2 * (p * (q / (2 * p))) + q % (2 * p) = q ∧ q % (2 * p) < 2 * p ∧ q % (2 * p) % 2 = 1 := by
  have h := Nat.div_add_mod q (2 * p)
  have hlt : q % (2 * p) < 2 * p := Nat.mod_lt _ (by omega)
  have hodd : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with h2 | h2
    · omega
    · exact h2
  have : 2 * p * (q / (2 * p)) = 2 * (p * (q / (2 * p))) := by ring
  exact ⟨by omega, hlt, by omega⟩

lemma pmul_mod (p a : ℕ) : (p * a) % p = 0 := Nat.mul_mod_right p a

lemma two_pmul_mod (p a : ℕ) : (2 * (p * a)) % p = 0 := by
  rw [mul_left_comm]; exact Nat.mul_mod_right p _

lemma pmul_add_mod (p a : ℕ) : (p * a + p) % p = 0 := by
  rw [show p * a + p = p * (a + 1) by ring]; exact Nat.mul_mod_right p _

/-- `a_pq(q) = 1` when `q mod p ∉ {0, 1}`. -/
lemma apq_q (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (h0 : q % p ≠ 0) (h1 : q % p ≠ 1) :
    (cyclotomic (p * q) ℤ).coeff q = 1 := by
  rw [apq_lt_two_q hp hq (by omega) le_rfl (by omega), e, e, Nat.sub_self, Nat.zero_mod,
    if_neg h0, if_neg h1, if_pos rfl, if_neg (by omega)]
  norm_num

/-- **`t ≡ 2`, `ρ > p`.** -/
theorem plus_upper {t : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (ht : t.Prime) (hp3 : 3 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s) (hst : s < t)
    (hdiv : ¬ s ∣ p * q * r) (h2 : t % (p * q * r * s) = 2)
    (hρ : p < q % (2 * p)) (hr' : q + p < r) :
    (cyclotomic (p * q * r * s * t) ℤ).coeff
      (t * (p * (q / (2 * p)) + p) + (q % (2 * p) - p)) = 2 := by
  obtain ⟨hqa, hρ2, hρodd⟩ := setting (p := p) hq hp3 hpq
  have hpodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  have hpq3 : 3 * q ≤ p * q := Nat.mul_le_mul_right q hp3
  have hA := pmul_mod p (q / (2 * p))
  have hAp := pmul_add_mod p (q / (2 * p))
  generalize q / (2 * p) = a at *
  generalize q % (2 * p) = ρ at *
  have key := coeff_plus hp hq hr hs ht hpq hqr hrs hst hdiv h2 (k := p * a + p) (y := q + p)
    (by omega) hr'
  rw [show q + p - 2 * (p * a + p) = ρ - p by omega] at key
  rw [key]
  have hterm : ∀ j ∈ range (p * a + p + 1), (cyclotomic (p * q) ℤ).coeff j
      * (psi (p * q)).coeff ((q + p - 2 * j) % (p * q))
      = (if j = 1 then -1 else 0) + (if j = p * a + p then -1 else 0) := by
    intro j hj
    have hjk : j ≤ p * a + p := by simpa [Nat.lt_succ_iff] using hj
    rw [apq_lt_q hp hq (by omega) (by omega), e,
      Nat.mod_eq_of_lt (show q + p - 2 * j < p * q by omega), psi_pq_coeff hp hq (by omega)]
    by_cases hsmall : 2 * j < p
    · rw [Nat.mod_eq_of_lt (by omega)]
      split_ifs <;> first | omega | contradiction
    by_cases hmid : 2 * j ≤ q
    · split_ifs <;> first | omega | contradiction
    by_cases hk : j = p * a + p
    · rw [hk, hAp]
      split_ifs <;> first | omega | contradiction
    · rw [mod_eq_sub hA (by omega) (by omega)]
      split_ifs <;> first | omega | contradiction
  rw [sum_congr rfl hterm, sum_add_distrib, sum_ite_eq', sum_ite_eq',
    if_pos (mem_range.2 (by omega)), if_pos (mem_range.2 (by omega))]
  norm_num

/-- **`t ≡ 2`, `ρ < p`.** -/
theorem plus_lower {t : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (ht : t.Prime) (hp3 : 3 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s) (hst : s < t)
    (hdiv : ¬ s ∣ p * q * r) (h2 : t % (p * q * r * s) = 2)
    (hρ : q % (2 * p) < p) (hρ1 : q % (2 * p) ≠ 1) (hr' : 2 * q + p < r) :
    (cyclotomic (p * q * r * s * t) ℤ).coeff (t * q + (p - q % (2 * p))) = 2 := by
  obtain ⟨hqa, hρ2, hρodd⟩ := setting (p := p) hq hp3 hpq
  have hpodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  have hpq3 : 3 * q ≤ p * q := Nat.mul_le_mul_right q hp3
  have hA := pmul_mod p (q / (2 * p))
  have hA2 := two_pmul_mod p (q / (2 * p))
  have hAp := pmul_add_mod p (q / (2 * p))
  have hpa : 0 < q / (2 * p) → p ≤ p * (q / (2 * p)) := fun h => Nat.le_mul_of_pos_right p h
  generalize q / (2 * p) = a at *
  generalize q % (2 * p) = ρ at *
  have ha : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · rw [h, mul_zero] at hqa; omega
    · exact h
  have hpa' := hpa ha
  have hqp : q % p = ρ := by
    rw [← hqa, show 2 * (p * a) = p * (2 * a) by ring, Nat.mul_add_mod, Nat.mod_eq_of_lt hρ]
  have key := coeff_plus hp hq hr hs ht hpq hqr hrs hst hdiv h2 (k := q) (y := 2 * q + p - ρ)
    (by omega) (by omega)
  rw [show 2 * q + p - ρ - 2 * q = p - ρ by omega] at key
  rw [key]
  have hterm : ∀ j ∈ range (q + 1), (cyclotomic (p * q) ℤ).coeff j
      * (psi (p * q)).coeff ((2 * q + p - ρ - 2 * j) % (p * q))
      = (if j = p * a + 1 then -1 else 0) + (if j = q then -1 else 0) := by
    intro j hj
    have hjk : j ≤ q := by simpa [Nat.lt_succ_iff] using hj
    rw [Nat.mod_eq_of_lt (show 2 * q + p - ρ - 2 * j < p * q by omega),
      psi_pq_coeff hp hq (by omega)]
    by_cases hjq : j = q
    · rw [hjq, apq_q hp hq hpq (by omega) (by omega)]
      split_ifs <;> first | omega | contradiction
    rw [apq_lt_q hp hq (by omega) (by omega), e]
    by_cases h1 : j ≤ p * a
    · split_ifs <;> first | omega | contradiction
    by_cases h2 : j < p * a + p
    · rw [mod_eq_sub hA (by omega) (by omega)]
      split_ifs <;> first | omega | contradiction
    by_cases h3 : j < 2 * (p * a)
    · split_ifs <;> first | omega | contradiction
    · rw [mod_eq_sub hA2 (by omega) (by omega)]
      split_ifs <;> first | omega | contradiction
  rw [sum_congr rfl hterm, sum_add_distrib, sum_ite_eq', sum_ite_eq',
    if_pos (mem_range.2 (by omega)), if_pos (mem_range.2 (by omega))]
  norm_num

/-- **`t ≡ -2`, `p < ρ < 2p - 1`.** -/
theorem minus_upper {t : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (ht : t.Prime) (hp3 : 3 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s) (hst : s < t)
    (hdiv : ¬ s ∣ p * q * r) (h2 : t % (p * q * r * s) = p * q * r * s - 2)
    (hρ : p < q % (2 * p)) (hρ' : q % (2 * p) + 1 < 2 * p) (hr' : q + p < r) :
    (cyclotomic (p * q * r * s * t) ℤ).coeff
      (t * (p * (q / (2 * p)) + p) + (2 * (p * (q / (2 * p))) + 2 * p - 2)) = -2 := by
  obtain ⟨hqa, hρ2, hρodd⟩ := setting (p := p) hq hp3 hpq
  have hpodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  have hpq3 : 3 * q ≤ p * q := Nat.mul_le_mul_right q hp3
  have hA := pmul_mod p (q / (2 * p))
  have hA2 := two_pmul_mod p (q / (2 * p))
  have hAp := pmul_add_mod p (q / (2 * p))
  have hpa : 0 < q / (2 * p) → p ≤ p * (q / (2 * p)) := fun h => Nat.le_mul_of_pos_right p h
  generalize q / (2 * p) = a at *
  generalize q % (2 * p) = ρ at *
  rw [coeff_minus hp hq hr hs ht hp3 hpq hqr hrs hst hdiv h2 (by omega) (by omega)]
  have hterm : ∀ j ∈ range (p * a + p + 1), (cyclotomic (p * q) ℤ).coeff j *
      (if 2 * (p * a + p - j) ≤ 2 * (p * a) + 2 * p - 2 then (psi (p * q)).coeff
        ((2 * (p * a) + 2 * p - 2 - 2 * (p * a + p - j)) % (p * q)) else 0)
      = (if j = 1 then 1 else 0) + (if j = p * a + p then 1 else 0) := by
    intro j hj
    have hjk : j ≤ p * a + p := by simpa [Nat.lt_succ_iff] using hj
    rw [apq_lt_q hp hq (by omega) (by omega), e]
    by_cases hc : 2 * (p * a + p - j) ≤ 2 * (p * a) + 2 * p - 2
    swap
    · rw [if_neg hc, mul_zero]
      split_ifs <;> first | omega | contradiction
    rw [if_pos hc, Nat.mod_eq_of_lt (show 2 * (p * a) + 2 * p - 2 - 2 * (p * a + p - j) < p * q by omega), psi_pq_coeff hp hq (by omega)]
    by_cases h1 : 2 * j < p + 2
    · rw [Nat.mod_eq_of_lt (show j < p by omega)]
      split_ifs <;> first | omega | contradiction
    by_cases h2 : 2 * j < q + 2
    · split_ifs <;> first | omega | contradiction
    by_cases hk : j = p * a + p
    · rw [hk, hAp]
      split_ifs <;> first | omega | contradiction
    · rw [mod_eq_sub hA (by omega) (by omega)]
      split_ifs <;> first | omega | contradiction
  rw [sum_congr rfl hterm, sum_add_distrib, sum_ite_eq', sum_ite_eq',
    if_pos (mem_range.2 (by omega)), if_pos (mem_range.2 (by omega))]
  norm_num

/-- **`t ≡ -2`, `ρ = 2p - 1`.** -/
theorem minus_top {t : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (ht : t.Prime) (hp3 : 3 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s) (hst : s < t)
    (hdiv : ¬ s ∣ p * q * r) (h2 : t % (p * q * r * s) = p * q * r * s - 2)
    (hρ : q % (2 * p) + 1 = 2 * p) :
    (cyclotomic (p * q * r * s * t) ℤ).coeff (t * (p * (q / (2 * p)) + p) + q) = -2 := by
  obtain ⟨hqa, hρ2, hρodd⟩ := setting (p := p) hq hp3 hpq
  have hpodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  have hpq3 : 3 * q ≤ p * q := Nat.mul_le_mul_right q hp3
  have hA := pmul_mod p (q / (2 * p))
  have hA2 := two_pmul_mod p (q / (2 * p))
  have hAp := pmul_add_mod p (q / (2 * p))
  have hpa : 0 < q / (2 * p) → p ≤ p * (q / (2 * p)) := fun h => Nat.le_mul_of_pos_right p h
  generalize q / (2 * p) = a at *
  generalize q % (2 * p) = ρ at *
  rw [coeff_minus hp hq hr hs ht hp3 hpq hqr hrs hst hdiv h2 (by omega) hqr]
  have hterm : ∀ j ∈ range (p * a + p + 1), (cyclotomic (p * q) ℤ).coeff j *
      (if 2 * (p * a + p - j) ≤ q then (psi (p * q)).coeff
        ((q - 2 * (p * a + p - j)) % (p * q)) else 0)
      = (if j = 1 then 1 else 0) + (if j = p * a + p then 1 else 0) := by
    intro j hj
    have hjk : j ≤ p * a + p := by simpa [Nat.lt_succ_iff] using hj
    rw [apq_lt_q hp hq (by omega) (by omega), e]
    by_cases hc : 2 * (p * a + p - j) ≤ q
    swap
    · rw [if_neg hc, mul_zero]
      split_ifs <;> first | omega | contradiction
    rw [if_pos hc, Nat.mod_eq_of_lt (show q - 2 * (p * a + p - j) < p * q by omega), psi_pq_coeff hp hq (by omega)]
    by_cases h1 : 2 * j < p + 1
    · rw [Nat.mod_eq_of_lt (show j < p by omega)]
      split_ifs <;> first | omega | contradiction
    by_cases hk : j = p * a + p
    · rw [hk, hAp]
      split_ifs <;> first | omega | contradiction
    · split_ifs <;> first | omega | contradiction
  rw [sum_congr rfl hterm, sum_add_distrib, sum_ite_eq', sum_ite_eq',
    if_pos (mem_range.2 (by omega)), if_pos (mem_range.2 (by omega))]
  norm_num

/-- **`t ≡ -2`, `ρ < p`.** -/
theorem minus_lower {t : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (ht : t.Prime) (hp3 : 3 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s) (hst : s < t)
    (hdiv : ¬ s ∣ p * q * r) (h2 : t % (p * q * r * s) = p * q * r * s - 2)
    (hρ : q % (2 * p) < p) (hρ1 : q % (2 * p) ≠ 1) (hr' : q + p < r) :
    (cyclotomic (p * q * r * s * t) ℤ).coeff (t * q + (q + q % (2 * p) - 2)) = -2 := by
  obtain ⟨hqa, hρ2, hρodd⟩ := setting (p := p) hq hp3 hpq
  have hpodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  have hpq3 : 3 * q ≤ p * q := Nat.mul_le_mul_right q hp3
  have hA := pmul_mod p (q / (2 * p))
  have hA2 := two_pmul_mod p (q / (2 * p))
  have hAp := pmul_add_mod p (q / (2 * p))
  have hpa : 0 < q / (2 * p) → p ≤ p * (q / (2 * p)) := fun h => Nat.le_mul_of_pos_right p h
  generalize q / (2 * p) = a at *
  generalize q % (2 * p) = ρ at *
  have ha : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · rw [h, mul_zero] at hqa; omega
    · exact h
  have hpa' := hpa ha
  have hqp : q % p = ρ := by
    rw [← hqa, show 2 * (p * a) = p * (2 * a) by ring, Nat.mul_add_mod, Nat.mod_eq_of_lt hρ]
  rw [coeff_minus hp hq hr hs ht hp3 hpq hqr hrs hst hdiv h2 hqr (by omega)]
  have hterm : ∀ j ∈ range (q + 1), (cyclotomic (p * q) ℤ).coeff j *
      (if 2 * (q - j) ≤ q + ρ - 2 then (psi (p * q)).coeff
        ((q + ρ - 2 - 2 * (q - j)) % (p * q)) else 0)
      = (if j = p * a + 1 then 1 else 0) + (if j = q then 1 else 0) := by
    intro j hj
    have hjk : j ≤ q := by simpa [Nat.lt_succ_iff] using hj
    by_cases hjq : j = q
    · rw [hjq, apq_q hp hq hpq (by omega) (by omega), if_pos (by omega),
        Nat.mod_eq_of_lt (by omega), psi_pq_coeff hp hq (by omega)]
      split_ifs <;> first | omega | contradiction
    rw [apq_lt_q hp hq (by omega) (by omega), e]
    by_cases hc : 2 * (q - j) ≤ q + ρ - 2
    swap
    · rw [if_neg hc, mul_zero]
      split_ifs <;> first | omega | contradiction
    rw [if_pos hc, Nat.mod_eq_of_lt (show q + ρ - 2 - 2 * (q - j) < p * q by omega), psi_pq_coeff hp hq (by omega)]
    by_cases h1 : j < p * a + p
    · rw [mod_eq_sub hA (by omega) (by omega)]
      split_ifs <;> first | omega | contradiction
    by_cases h2 : j < 2 * (p * a)
    · split_ifs <;> first | omega | contradiction
    · rw [mod_eq_sub hA2 (by omega) (by omega)]
      split_ifs <;> first | omega | contradiction
  rw [sum_congr rfl hterm, sum_add_distrib, sum_ite_eq', sum_ite_eq',
    if_pos (mem_range.2 (by omega)), if_pos (mem_range.2 (by omega))]
  norm_num

/-- **Main theorem.** Let `3 ≤ p < q < r < s < t` be primes with `q ≢ 1 (mod p)`,
`2q + p < r` and `t ≡ ±2 (mod pqrs)`. Then `Φ_pqrst` has a coefficient of absolute value `2`.
No condition on `s`. -/
theorem exists_coeff_two {t : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (ht : t.Prime) (hp3 : 3 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s) (hst : s < t)
    (hq1 : q % p ≠ 1) (hr' : 2 * q + p < r)
    (ht2 : t % (p * q * r * s) = 2 ∨ t % (p * q * r * s) = p * q * r * s - 2) :
    ∃ N, |(cyclotomic (p * q * r * s * t) ℤ).coeff N| = 2 := by
  have hdiv : ¬ s ∣ p * q * r := by
    intro h
    rcases (Nat.Prime.dvd_mul hs).1 h with h | h
    · rcases (Nat.Prime.dvd_mul hs).1 h with h | h
      · have := Nat.le_of_dvd hp.pos h; omega
      · have := Nat.le_of_dvd hq.pos h; omega
    · have := Nat.le_of_dvd hr.pos h; omega
  obtain ⟨hqa, hρ2, hρodd⟩ := setting (p := p) hq hp3 hpq
  have hρp : q % (2 * p) ≠ p := by
    intro h
    have hdvd : p ∣ q := ⟨2 * (q / (2 * p)) + 1, by rw [h] at hqa; linarith⟩
    have := (Nat.prime_dvd_prime_iff_eq hp hq).1 hdvd
    omega
  have hρ1 : q % (2 * p) ≠ 1 := by
    intro h
    apply hq1
    rw [← hqa, h, show 2 * (p * (q / (2 * p))) = p * (2 * (q / (2 * p))) by ring,
      Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  rcases ht2 with h2 | h2
  · by_cases hlt : q % (2 * p) < p
    · exact ⟨_, by
        rw [plus_lower hp hq hr hs ht hp3 hpq hqr hrs hst hdiv h2 hlt hρ1 hr']; norm_num⟩
    · exact ⟨_, by
        rw [plus_upper hp hq hr hs ht hp3 hpq hqr hrs hst hdiv h2 (by omega) (by omega)]
        norm_num⟩
  · by_cases hlt : q % (2 * p) < p
    · exact ⟨_, by
        rw [minus_lower hp hq hr hs ht hp3 hpq hqr hrs hst hdiv h2 hlt hρ1 (by omega)]
        norm_num⟩
    by_cases htop : q % (2 * p) + 1 = 2 * p
    · exact ⟨_, by rw [minus_top hp hq hr hs ht hp3 hpq hqr hrs hst hdiv h2 htop]; norm_num⟩
    · exact ⟨_, by
        rw [minus_upper hp hq hr hs ht hp3 hpq hqr hrs hst hdiv h2 (by omega) (by omega)
          (by omega)]
        norm_num⟩

/-- The same, stated as "not flat". -/
theorem not_flat {t : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (ht : t.Prime) (hp3 : 3 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s) (hst : s < t)
    (hq1 : q % p ≠ 1) (hr' : 2 * q + p < r)
    (ht2 : t % (p * q * r * s) = 2 ∨ t % (p * q * r * s) = p * q * r * s - 2) :
    ¬ ∀ n, |(cyclotomic (p * q * r * s * t) ℤ).coeff n| ≤ 1 := by
  intro hflat
  obtain ⟨N, hN⟩ := exists_coeff_two hp hq hr hs ht hp3 hpq hqr hrs hst hq1 hr' ht2
  have := hflat N
  omega

end FiveClassTwo
end Quinary
