import Math.NumberTheory.Cyclotomic.Quinary.InverseOther

/-!
# Small inverse multipliers in the open case of Broadhurst's classification

For primes `p < q < r` with `q ≢ ±1 (mod p)` and a step `2 ≤ d ≤ p - 2` with `d p < 2 q`: if
`d r ≡ ±1 (mod pq)`, then `Φ_pqr` is not flat (`not_flat_inv_small`).

Here `r ≡ ±d⁻¹ (mod p)` with `d ≢ ±1 (mod p)`, so neither `q` nor `r` is `±1 (mod p)`. These
triples lie in the open case of Broadhurst's classification of flat `Φ_pqr` (the case left open
in Elder's Conjecture 1, OEIS A117223), where no `Φ_pqr` is expected to be flat. Published results
on `z r ≡ ±1 (mod pq)` treat one multiplier `z ≤ 9` at a time; here every `d ≤ p - 2` is covered
at once, under `d p < 2 q`.

Proof. The inverse sampling of `Quinary.InvSample` (`coeff_inv_one`, `coeff_inv_neg`) holds for
every base `M`. With `M = pq` the sampled sum along the line `y = k + d z < d q` reads `ψ_pq` only
below `q`, where it is `-1` on `[0, p)` and `0` after (`psi_pq_lt_q`). So the coefficient of
`Φ_pqr` at `r k + z` (or at `r k + deg ψ_pq - z`) is, up to sign, the short window
`Wn p q d k (p - z)` of `Φ_pq` read downwards in steps of `d` (`sample_pq`,
`not_flat_of_window`). Row II of the five-prime proof (`InvVar.exists_window_other`, Sections 3–4
of `notes/quinary-inverses/variable.tex`) gives a window `±2`.
-/

open Polynomial Finset

namespace TernaryFlat

open Quinary Quinary.InvSample Quinary.InvVar

variable {p q : ℕ}

/-- `ψ_pq` below `q`: `-1` on `[0, p)`, then `0`. -/
lemma psi_pq_lt_q (hp : p.Prime) (hq : q.Prime) (hpq : p < q) {u : ℕ} (hu : u < q) :
    (psi (p * q)).coeff u = if u < p then -1 else 0 := by
  rw [psi_pq_coeff hp hq hpq.ne, if_neg (by omega)]
  split_ifs <;> simp

/-- `deg ψ_pq = p + q - 1`. -/
lemma psi_pq_natDegree (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    (psi (p * q)).natDegree = p + q - 1 := by
  have h1 := psi_natDegree (Nat.mul_pos hp.pos hq.pos)
  have hg : (p * q).totient = (p - 1) * (q - 1) := by
    rw [Nat.totient_mul ((Nat.coprime_primes hp hq).2 hpq.ne), Nat.totient_prime hp,
      Nat.totient_prime hq]
  have h2 := hp.two_le
  have h3 := hq.two_le
  have : (p - 1) * (q - 1) + (p + q - 1) = p * q := by
    zify [show 1 ≤ p by omega, show 1 ≤ q by omega, show 1 ≤ p + q by omega]; ring
  omega

/-- The sampled sum for `M = pq` and `y = k + d z < d q`: minus the short window
`Wn p q d k (p - z)`. -/
lemma sample_pq (hp : p.Prime) (hq : q.Prime) (hpq : p < q) {d k z : ℕ} (hd : 0 < d)
    (hy : k + d * z < d * q) :
    ∑ i ∈ range (k + 1), (cyclotomic (p * q) ℤ).coeff i *
        (if d ∣ (k + d * z - i) then (psi (p * q)).coeff ((k + d * z - i) / d) else 0)
      = - Wn p q d k (p - z) := by
  unfold Wn
  rw [sum_line hd, sum_Ico_eq_sum_range]
  have hyd : (k + d * z) / d = k / d + z := by
    rw [mul_comm, Nat.add_mul_div_right _ _ hd]
  have hkq : k / d + z < q := by
    have h' : k + d * z < q * d := by rw [mul_comm q d]; exact hy
    have := (Nat.div_lt_iff_lt_mul hd).2 h'
    rw [hyd] at this; exact this
  have hjd : ∀ j, j < k / d + 1 ↔ d * j ≤ k := by
    intro j
    rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le hd, mul_comm]
  rw [hyd]
  generalize k / d = K at hkq hjd
  rw [show K + z + 1 - z = K + 1 by omega,
    sum_range_ext (by omega : K + 1 ≤ p + K + 1),
    sum_range_ext (by omega : p - z ≤ p + K + 1), ← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  have hjd := hjd j
  by_cases h1 : j < K + 1
  · have h1' := hjd.1 h1
    rw [if_pos h1, psi_pq_lt_q hp hq hpq (by omega : z + j < q), if_pos h1',
      show k + d * z - d * (z + j) = k - d * j by rw [mul_add]; omega]
    by_cases h2 : z + j < p
    · rw [if_pos h2, if_pos (by omega)]; ring
    · rw [if_neg h2, if_neg (by omega)]; simp
  · have h1' : ¬ d * j ≤ k := fun h => h1 (hjd.2 h)
    rw [if_neg h1]
    split_ifs <;> simp

/-- **From a short window of size two to non-flatness.** For primes `p < q < r`, a step
`2 ≤ d ≤ p - 2` with `d (p + q - 1) + 1 < pq` and `d r ≡ ±1 (mod pq)`: a window
`|Wn p q d k (p - z)| ≥ 2` with `z < p` and `k + d z < d q` is, up to sign, the coefficient of
`Φ_pqr` at `r k + z` (`d r ≡ 1`) or at `r k + (p + q - 1 - z)` (`d r ≡ -1`). -/
theorem not_flat_of_window {r d k z : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (hd2 : 2 ≤ d) (hdp : d + 2 ≤ p)
    (hE : d * (p + q - 1) + 1 < p * q)
    (hdr : (d * r) % (p * q) = 1 ∨ (d * r) % (p * q) = p * q - 1)
    (hzp : z < p) (hy : k + d * z < d * q) (hW : 2 ≤ |Wn p q d k (p - z)|) :
    ¬ ∀ x, |(cyclotomic (p * q * r) ℤ).coeff x| ≤ 1 := by
  intro hflat
  have hp2 := hp.two_le
  have hM : 2 ≤ p * q := le_trans hp.two_le (Nat.le_mul_of_pos_right _ hq.pos)
  have hsum := sample_pq hp hq hpq (k := k) (z := z) (by omega) hy
  have hdeg := psi_pq_natDegree hp hq hpq
  have hdiv : ¬ r ∣ p * q := by
    intro h
    rcases (Nat.Prime.dvd_mul hr).1 h with h | h
    · have := Nat.le_of_dvd hp.pos h; omega
    · have := Nat.le_of_dvd hq.pos h; omega
  have hrM : p * q - 1 ≤ d * r := by
    rcases hdr with h | h
    · by_contra hlt
      push Not at hlt
      rw [Nat.mod_eq_of_lt (by omega)] at h
      have := Nat.mul_le_mul hd2 hr.two_le
      omega
    · rw [← h]; exact Nat.mod_le _ _
  have hrE : p + q - 1 < r := by
    by_contra h0
    push Not at h0
    have := Nat.mul_le_mul_left d h0
    omega
  have hdq : d * q ≤ p * q := Nat.mul_le_mul_right q (by omega)
  have hdqE : d * q ≤ d * (p + q - 1) := Nat.mul_le_mul_left d (by omega)
  rcases hdr with h1 | h1
  · have hc := coeff_inv_one hM hr hdiv h1 (by rw [hdeg]; omega) k z (by omega) (by omega)
    have := hflat (r * k + z)
    rw [hc, abs_neg, hsum, abs_neg] at this
    linarith
  · have hc := coeff_inv_neg hM hr hdiv h1 (by rw [hdeg]; omega) k z (by rw [hdeg]; omega)
      (by rw [hdeg]; omega) (by omega) (by rw [hdeg]; omega)
    have := hflat (r * k + ((psi (p * q)).natDegree - z))
    rw [hc, hsum, abs_neg] at this
    linarith

/-- **Small inverse multipliers, `q ≢ ±1 (mod p)`.** For primes `p < q < r` with
`q ≢ ±1 (mod p)` and a step `2 ≤ d ≤ p - 2` with `d p < 2 q`: if `d r ≡ ±1 (mod pq)`, then
`Φ_pqr` is not flat. -/
theorem not_flat_inv_small {r d : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (hd2 : 2 ≤ d) (hdp : d + 2 ≤ p) (hq1 : q % p ≠ 1)
    (hqm : q % p ≠ p - 1) (hdq : d * p < 2 * q)
    (hdr : (d * r) % (p * q) = 1 ∨ (d * r) % (p * q) = p * q - 1) :
    ¬ ∀ x, |(cyclotomic (p * q * r) ℤ).coeff x| ≤ 1 := by
  obtain ⟨k, z, hz, hy, -, hw⟩ := exists_window_other (R := 2 * q + 2) hp hq hpq hd2 hdp hq1 hqm
    hdq (Or.inl (by omega))
  have hE : d * (p + q - 1) + 1 < p * q := by
    have h1 : d * (q - 1) ≤ (p - 2) * (q - 1) := Nat.mul_le_mul_right _ (by omega)
    have h2 : d * (p + q - 1) = d * p + d * (q - 1) := by
      rw [← mul_add]; congr 1; omega
    have h3 : (p - 2) * (q - 1) + 2 * q + p = p * q + 2 := by
      zify [show 2 ≤ p by omega, show 1 ≤ q by omega]; ring
    omega
  refine not_flat_of_window hp hq hr hpq hqr hd2 hdp hE hdr hz hy ?_
  rcases hw with h | h <;> rw [h] <;> norm_num

end TernaryFlat
