import Math.NumberTheory.Cyclotomic.Quinary.Low
import Math.NumberTheory.Cyclotomic.Quinary.Prefix

/-!
# Kaplan's flat families `r ≡ ±1 (mod pq)`

For primes `p < q` and a prime `r ≡ ±1 (mod pq)`, every coefficient of `Φ_pqr` lies in
`{-1, 0, 1}` (Kaplan, *Flat cyclotomic polynomials of order three*, J. Number Theory 127
(2007), Theorem 2; the first branch of Broadhurst's classification): `flat_of_mod_one` and
`flat_of_mod_neg_one`.

Proof. By the class formula (`Quinary.class_formula`) a coefficient of `Φ_pqr` is a class sum
`Σ_{j ≤ k} a_pq(j) ψ_pq((e + k - j) mod pq)`, with `e = c` for `r ≡ 1` and, after the
anti-palindromic flip of `ψ_pq` (`psi_coeff_mod_symm`), `e = D - c` mod `pq` for `r ≡ -1`. A
class sum depends on `e` mod `pq`, and for `0 < e ≤ pq` the vanishing periodic convolution
turns it into minus a short sum `T(N, e) = Σ_{n < e} ψ_pq(n) a_pq(N - n)` (`classSum_eq`). Since `ψ_pq` is `-1` on `[0, p)`
and `+1` on `[q, q + p)`, this is minus one window of `a_pq` plus another (`T_eq`). Windows are
differences of prefix sums `G`, which lie in `{0, 1}` (`G_mem`), and a full window of length `p`
is the coefficient of `Φ_pq Φ_p = Φ_p(X^q)` (`win_p`), so it is `1` exactly at the multiples of
`q` below `pq`. A short case split on `c` finishes (`T_bound`).
-/

open Polynomial Finset

namespace TernaryFlat

open Quinary

variable {p q : ℕ}

/-- The coefficients of `Φ_pq`. -/
noncomputable abbrev a (p q e : ℕ) : ℤ := (cyclotomic (p * q) ℤ).coeff e

/-- Prefix sums of `Φ_pq`. -/
noncomputable def G (p q n : ℕ) : ℤ := ∑ e ∈ range (n + 1), a p q e

/-- A window of `L` consecutive coefficients of `Φ_pq` ending at `N` (cut at `0`). -/
noncomputable def win (p q N L : ℕ) : ℤ :=
  ∑ i ∈ range L, if i ≤ N then a p q (N - i) else 0

lemma a_eq_zero (hp : p.Prime) (hq : q.Prime) {e : ℕ} (he : p * q ≤ e) : a p q e = 0 := by
  apply coeff_eq_zero_of_natDegree_lt
  rw [natDegree_cyclotomic]
  exact lt_of_lt_of_le (Nat.totient_lt _ (by nlinarith [hp.two_le, hq.two_le])) he

lemma G_succ (n : ℕ) : G p q (n + 1) = G p q n + a p q (n + 1) := by
  simp only [G]; rw [sum_range_succ]

lemma G_mem (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (n : ℕ) :
    G p q n = 0 ∨ G p q n = 1 := by
  have hpos : 0 < p * q := Nat.mul_pos hp.pos hq.pos
  have low : ∀ m, m < p * q → G p q m = 0 ∨ G p q m = 1 := by
    intro m hm
    rw [G, Window.prefix_B hp hq hpq m hm, Window.Bv]
    split_ifs <;> simp
  have high : ∀ j, G p q (p * q - 1 + j) = G p q (p * q - 1) := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [show p * q - 1 + (j + 1) = (p * q - 1 + j) + 1 by omega, G_succ, ih,
        a_eq_zero hp hq (by omega), add_zero]
  by_cases hn : n < p * q
  · exact low n hn
  · have := high (n - (p * q - 1))
    rw [show p * q - 1 + (n - (p * q - 1)) = n by omega] at this
    rw [this]; exact low _ (by omega)

lemma win_succ (N L : ℕ) :
    win p q N (L + 1) = win p q N L + if L ≤ N then a p q (N - L) else 0 := by
  simp only [win]; rw [sum_range_succ]

lemma win_eq (N L : ℕ) :
    win p q N L = G p q N - (if L ≤ N then G p q (N - L) else 0) := by
  induction L with
  | zero =>
    simp only [win, range_zero, sum_empty, Nat.zero_le, if_true, Nat.sub_zero, sub_self]
  | succ L ih =>
    rw [win_succ, ih]
    by_cases h1 : L + 1 ≤ N
    · rw [if_pos (by omega), if_pos h1, if_pos (by omega),
        show N - L = (N - (L + 1)) + 1 by omega, G_succ]
      ring
    · by_cases h2 : L = N
      · subst h2
        rw [if_pos le_rfl, if_neg h1, if_pos le_rfl, Nat.sub_self]
        simp [G]
      · rw [if_neg (by omega), if_neg h1, if_neg (by omega)]
        ring

/-- The window of length `p` is a coefficient of `Φ_p(X^q) = Φ_pq Φ_p`. -/
lemma win_p (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (N : ℕ) :
    win p q N p = if q ∣ N ∧ N / q < p then 1 else 0 := by
  have := Fact.mk hp
  have := Fact.mk hq
  have hdiv : ¬ q ∣ p := fun h => hpq ((Nat.prime_dvd_prime_iff_eq hq hp).1 h).symm
  have hE := cyclotomic_expand_eq_cyclotomic_mul hq hdiv ℤ
  have hc := congrArg (fun P : ℤ[X] => P.coeff N) hE
  rw [coeff_expand hq.pos, cyclotomic_prime ℤ p, mul_sum] at hc
  simp only [finsetSum_coeff, coeff_mul_X_pow', coeff_X_pow] at hc
  rw [win]
  simp only [a]
  rw [← hc]
  by_cases h : q ∣ N <;> simp [h]

lemma win_p_mem (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (N : ℕ) :
    win p q N p = 0 ∨ win p q N p = 1 := by
  rw [win_p hp hq hpq]; split_ifs <;> simp

/-- The short sum of the class formula. -/
noncomputable def T (p q N c : ℕ) : ℤ :=
  ∑ n ∈ range c, (psi (p * q)).coeff n * a p q (N - n)

/-- `T` as minus one window plus another. -/
lemma T_eq (hp : p.Prime) (hq : q.Prime) (hlt : p < q) (N : ℕ) :
    ∀ c, c ≤ N + 1 →
      T p q N c = - win p q N (min c p) + win p q (N - q) (min c (q + p) - q) := by
  intro c
  induction c with
  | zero => intro _; simp [T, win]
  | succ c ih =>
    intro hc
    have ih := ih (by omega)
    rw [T, sum_range_succ, ← T, ih, psi_pq_coeff hp hq hlt.ne]
    have hcN : c ≤ N := by omega
    by_cases h1 : c < p
    · rw [show min (c + 1) p = min c p + 1 by omega, win_succ, show min c p = c by omega,
        show min (c + 1) (q + p) - q = min c (q + p) - q by omega]
      split_ifs <;> first | (exfalso; omega) | ring1
    · by_cases h3 : c < q + p
      · by_cases h2 : c < q
        · rw [show min (c + 1) p = min c p by omega,
            show min (c + 1) (q + p) - q = min c (q + p) - q by omega]
          split_ifs <;> first | (exfalso; omega) | ring1
        · rw [show min (c + 1) p = min c p by omega,
            show min (c + 1) (q + p) - q = (min c (q + p) - q) + 1 by omega, win_succ,
            show min c (q + p) - q = c - q by omega, show N - q - (c - q) = N - c by omega]
          split_ifs <;> first | (exfalso; omega) | ring1
      · rw [show min (c + 1) p = min c p by omega,
          show min (c + 1) (q + p) - q = min c (q + p) - q by omega]
        split_ifs <;> first | (exfalso; omega) | ring1

lemma T_bound (hp : p.Prime) (hq : q.Prime) (hlt : p < q) {N c : ℕ} (hc0 : 0 < c)
    (hcN : c ≤ N) : |T p q N c| ≤ 1 := by
  have hpq := hlt.ne
  rw [T_eq hp hq hlt N c (by omega)]
  have GN := G_mem hp hq hpq
  by_cases h1 : c ≤ p
  · rw [show min c p = c by omega, show min c (q + p) - q = 0 by omega, win_eq, win_eq,
      if_pos hcN]
    simp only [Nat.zero_le, if_true, Nat.sub_zero, sub_self, add_zero]
    rcases GN N with h | h <;> rcases GN (N - c) with h' | h' <;> rw [h, h'] <;> norm_num
  · rw [show min c p = p by omega]
    rcases win_p_mem hp hq hpq N with hw | hw
    · rw [hw]
      by_cases h2 : c ≤ q
      · rw [show min c (q + p) - q = 0 by omega]; simp [win]
      · by_cases h3 : c < q + p
        · rw [show min c (q + p) - q = c - q by omega, win_eq, if_pos (by omega),
            show N - q - (c - q) = N - c by omega]
          rcases GN (N - q) with h | h <;> rcases GN (N - c) with h' | h' <;> rw [h, h'] <;>
            norm_num
        · rw [show min c (q + p) - q = p by omega]
          rcases win_p_mem hp hq hpq (N - q) with h | h <;> rw [h] <;> norm_num
    · rw [hw]
      by_cases h2 : c ≤ q
      · rw [show min c (q + p) - q = 0 by omega]; simp [win]
      · -- `N` is a multiple of `q` below `pq`, and `N ≥ c > q`
        have hw' := hw
        rw [win_p hp hq hpq] at hw'
        have hN : q ∣ N ∧ N / q < p := by
          by_contra h; rw [if_neg h] at hw'; exact zero_ne_one hw'
        obtain ⟨⟨j, hj⟩, hjp⟩ := hN
        have hj1 : 1 ≤ j := by
          rcases Nat.eq_zero_or_pos j with h | h
          · subst h; omega
          · exact h
        have hNq : win p q (N - q) p = 1 := by
          rw [win_p hp hq hpq, if_pos]
          refine ⟨⟨j - 1, by rw [hj, Nat.mul_sub, mul_one]⟩, ?_⟩
          rw [hj, Nat.mul_div_cancel_left _ hq.pos] at hjp
          rw [hj, show q * j - q = q * (j - 1) by rw [Nat.mul_sub, mul_one],
            Nat.mul_div_cancel_left _ hq.pos]
          omega
        have hG1 : G p q (N - q) = 1 := by
          rw [win_eq] at hNq
          rcases GN (N - q) with h | h
          · split_ifs at hNq with hh
            · rcases GN (N - q - p) with h' | h' <;> rw [h, h'] at hNq <;> norm_num at hNq
            · rw [h] at hNq; norm_num at hNq
          · exact h
        by_cases h3 : c < q + p
        · rw [show min c (q + p) - q = c - q by omega, win_eq, if_pos (by omega),
            show N - q - (c - q) = N - c by omega, hG1]
          rcases GN (N - c) with h' | h' <;> rw [h'] <;> norm_num
        · rw [show min c (q + p) - q = p by omega]
          rcases win_p_mem hp hq hpq (N - q) with h | h <;> rw [h] <;> norm_num

/-- The class sum of the class formula, for `0 < e ≤ M`, is minus a short sum. -/
lemma classSum_eq {M : ℕ} (hM : 2 ≤ M) (k e : ℕ) (he0 : 0 < e) (heM : e ≤ M) :
    ∑ j ∈ range (k + 1), (cyclotomic M ℤ).coeff j * (psi M).coeff ((e + (k - j)) % M)
      = - ∑ n ∈ range e, (psi M).coeff n * (cyclotomic M ℤ).coeff (k + e - n) := by
  have hZ := periodic_convolution hM (N := k + e) (by omega)
  rw [← sum_range_add_sum_Ico _ (show e ≤ k + e + 1 by omega), sum_Ico_eq_sum_range,
    show k + e + 1 - e = k + 1 by omega] at hZ
  have hfirst : ∑ i ∈ range e, (cyclotomic M ℤ).coeff (k + e - i) * (psi M).coeff (i % M)
      = ∑ n ∈ range e, (psi M).coeff n * (cyclotomic M ℤ).coeff (k + e - n) := by
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [Nat.mod_eq_of_lt (by omega), mul_comm]
  have hsecond : ∑ i ∈ range (k + 1),
        (cyclotomic M ℤ).coeff (k + e - (e + i)) * (psi M).coeff ((e + i) % M)
      = ∑ j ∈ range (k + 1), (cyclotomic M ℤ).coeff j * (psi M).coeff ((e + (k - j)) % M) := by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    rw [show k + 1 - 1 - j = k - j by omega, show k + e - (e + (k - j)) = j by omega]
  rw [hfirst, hsecond] at hZ
  linarith

/-- Every class sum of `Φ_pq` lies in `[-1, 1]`. -/
lemma classSum_bound (hp : p.Prime) (hq : q.Prime) (hlt : p < q) (k e : ℕ) :
    |∑ j ∈ range (k + 1), a p q j * (psi (p * q)).coeff ((e + (k - j)) % (p * q))| ≤ 1 := by
  have hM : 2 ≤ p * q := by nlinarith [hp.two_le, hq.two_le]
  set e' := if e % (p * q) = 0 then p * q else e % (p * q) with he'
  have he'0 : 0 < e' := by rw [he']; split_ifs <;> omega
  have he'M : e' ≤ p * q := by
    rw [he']; split_ifs
    · exact le_rfl
    · exact (Nat.mod_lt _ (by omega)).le
  have hmod : e' % (p * q) = e % (p * q) := by
    rw [he']; split_ifs with h
    · rw [Nat.mod_self, h]
    · exact Nat.mod_mod _ _
  have hsame : ∑ j ∈ range (k + 1), a p q j * (psi (p * q)).coeff ((e + (k - j)) % (p * q))
      = ∑ j ∈ range (k + 1), a p q j * (psi (p * q)).coeff ((e' + (k - j)) % (p * q)) := by
    refine sum_congr rfl fun j _ => ?_
    rw [Nat.add_mod e, ← hmod, ← Nat.add_mod]
  rw [hsame]
  simp only [a]
  rw [classSum_eq hM k e' he'0 he'M, abs_neg]
  exact T_bound hp hq hlt (N := k + e') he'0 (Nat.le_add_left _ _)

/-- **Kaplan (2007).** For primes `p < q` and a prime `r ≡ 1 (mod pq)`, `Φ_pqr` is flat. -/
theorem flat_of_mod_one (hp : p.Prime) (hq : q.Prime) {r : ℕ} (hr : r.Prime) (hlt : p < q)
    (h1 : r % (p * q) = 1) (n : ℕ) : |(cyclotomic (p * q * r) ℤ).coeff n| ≤ 1 := by
  have hM : 2 ≤ p * q := by nlinarith [hp.two_le, hq.two_le]
  have hdiv : ¬ r ∣ p * q := by
    intro h
    rcases (Nat.le_of_dvd (by omega) h).lt_or_eq with hl | he
    · rw [Nat.mod_eq_of_lt hl] at h1; exact hr.one_lt.ne' h1
    · rw [he, Nat.mod_self] at h1; omega
  set k := n / r
  set c := n % r
  have hn : n = r * k + c := (Nat.div_add_mod n r).symm
  rw [hn, class_formula hM hr hdiv k c (Nat.mod_lt _ hr.pos), abs_neg]
  have hshift : ∀ j ∈ range (k + 1),
      (cyclotomic (p * q) ℤ).coeff j * (psi (p * q)).coeff ((r * (k - j) + c) % (p * q))
        = a p q j * (psi (p * q)).coeff ((c + (k - j)) % (p * q)) := by
    intro j _
    have hrm : r ≡ 1 [MOD p * q] := by
      rw [Nat.ModEq, h1, Nat.mod_eq_of_lt (by omega)]
    have := (hrm.mul_right (k - j)).add_right c
    rw [one_mul, Nat.ModEq] at this
    rw [this, add_comm (k - j)]
  rw [sum_congr rfl hshift]
  exact classSum_bound hp hq hlt k c

/-- **Kaplan (2007).** For primes `p < q` and a prime `r ≡ -1 (mod pq)`, `Φ_pqr` is flat. -/
theorem flat_of_mod_neg_one (hp : p.Prime) (hq : q.Prime) {r : ℕ} (hr : r.Prime) (hlt : p < q)
    (h1 : r % (p * q) = p * q - 1) (n : ℕ) : |(cyclotomic (p * q * r) ℤ).coeff n| ≤ 1 := by
  have hM : 2 ≤ p * q := by nlinarith [hp.two_le, hq.two_le]
  have hdiv : ¬ r ∣ p * q := by
    intro h
    have hle : r ≤ p * q := Nat.le_of_dvd (by omega) h
    rcases hle.lt_or_eq with hl | he
    · rw [Nat.mod_eq_of_lt hl] at h1
      -- `r = pq - 1` divides `pq`: impossible as `pq - 1 ≥ 2` and `gcd(pq - 1, pq) = 1`
      have : r ∣ p * q - r := Nat.dvd_sub h dvd_rfl
      rw [show p * q - r = 1 by omega] at this
      exact hr.one_lt.ne' (Nat.dvd_one.1 this)
    · rw [he, Nat.mod_self] at h1; omega
  set D := (psi (p * q)).natDegree
  set k := n / r
  set c := n % r
  have hn : n = r * k + c := (Nat.div_add_mod n r).symm
  have hcr : c < r := Nat.mod_lt _ hr.pos
  rw [hn, class_formula hM hr hdiv k c hcr, abs_neg]
  set e := D + (p * q - c % (p * q))
  have hflip : ∀ j ∈ range (k + 1),
      (cyclotomic (p * q) ℤ).coeff j * (psi (p * q)).coeff ((r * (k - j) + c) % (p * q))
        = - (a p q j * (psi (p * q)).coeff ((e + (k - j)) % (p * q))) := by
    intro j _
    rw [psi_coeff_mod_symm hM (x := r * (k - j) + c) (y := e + (k - j))]
    · simp only [a]; ring
    · have hr1 : (r + 1) % (p * q) = 0 := by
        rw [Nat.add_mod, h1, Nat.one_mod_eq_one.2 (by omega), Nat.sub_add_cancel (by omega),
          Nat.mod_self]
      obtain ⟨Q, hQ⟩ := Nat.dvd_of_mod_eq_zero hr1
      have hc := Nat.div_add_mod c (p * q)
      have hcm := Nat.mod_lt c (show 0 < p * q by omega)
      have hDM : D < p * q := psi_natDegree_lt (by omega)
      have : r * (k - j) + c + (e + (k - j))
          = D + (p * q) * (Q * (k - j) + c / (p * q) + 1) := by
        have : r * (k - j) + (k - j) = (r + 1) * (k - j) := by ring
        rw [hQ] at this
        simp only [e]
        nlinarith [Nat.sub_add_cancel hcm.le]
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hDM]
  rw [sum_congr rfl hflip, sum_neg_distrib, abs_neg]
  exact classSum_bound hp hq hlt k e

end TernaryFlat
