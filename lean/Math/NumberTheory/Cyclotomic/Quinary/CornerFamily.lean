import Math.NumberTheory.Cyclotomic.Quinary.Corner
import Math.NumberTheory.Cyclotomic.Quinary.Witness

/-!
# A non-flat five-prime family with all five primes free

**Theorem** (`CornerFamily.not_flat`). Let `p < q < r < s < t` be primes with `q > 2p`,
`ρ = q mod p ≤ p - 2`, `r ≡ 1 (mod pq)`, `s ≡ ±1` and `t ≡ ±1 (mod pqr)`, and assume the
spacing hypothesis of `Corner.lean` for `m = pqr`. Then `Φ_pqrst` is not flat.

Witness: `k = p r + ρ` and `i₀ = q - p - ρ + 1`. With `m = pqr`:

* `a_m(pr + x) = [x < p] - [x = q - p]` for `1 ≤ x < q` (`apqr_pr`, uses `r ≡ 1 (mod pq)`),
  so `a_m(k) = 1`;
* `ψ_m(i₀) = 1`, since `ψ_m = -Φ_pq` below `r` and `i₀ ≡ 1 (mod p)`;
* the short sum `∑_{n < i₀} ψ_m(n) a_m(k + i₀ - n)` is `-2` (`short_sum`): only `n = 1` and
  `n = q - p - ρ` contribute.

For `s ≡ 1 (mod m)` the short sum is `[X^{sk + i₀}]Φ_ms`; for `s ≡ -1` its negative is
`[X^{sk + E - i₀}]Φ_ms` with `ψ_m(E - i₀) = -1`. In all four sign cases the corner
corollary gives `|U + V - W| = 3`.

The family was found by a model of OpenAI (posted at Café Galois, for `s, t ≡ 1`); the
witnesses for the other three sign cases and the formalization are ours.
-/

open Polynomial Finset

namespace Quinary

namespace CornerFamily

open Corner

/-- `f(y) = [p ∣ y]`. -/
def f (p y : ℕ) : ℤ := if y % p = 0 then 1 else 0

lemma e_succ {p : ℕ} (hp : 2 ≤ p) (y : ℕ) : e p (y + 1) = f p (y + 1) - f p y := by
  have h := Nat.add_mod y 1 p
  rw [Nat.one_mod_eq_one.2 (by omega)] at h
  have hr := Nat.mod_lt y (show 0 < p by omega)
  unfold e f
  rcases (show y % p + 1 < p ∨ y % p + 1 = p by omega) with h1 | h1
  · rw [Nat.mod_eq_of_lt h1] at h
    rw [h]; split_ifs <;> first | omega | contradiction
  · rw [h1, Nat.mod_self] at h
    rw [h]; split_ifs <;> first | omega | contradiction

/-- Telescoping: `∑_{n<L} e(a + 1 + n) = f(a + L) - f(a)`. -/
lemma sum_e {p : ℕ} (hp : 2 ≤ p) (a L : ℕ) :
    ∑ n ∈ range L, e p (a + 1 + n) = f p (a + L) - f p a := by
  have := Finset.sum_range_sub (fun n => f p (a + n)) L
  simp only [add_zero] at this
  rw [← this]
  refine sum_congr rfl fun n _ => ?_
  rw [show a + 1 + n = a + n + 1 by ring, e_succ hp, show a + (n + 1) = a + n + 1 by ring]

lemma e_lt {p d : ℕ} (hd : d < p) :
    e p d = (if d = 0 then 1 else 0) - (if d = 1 then 1 else 0) := by
  unfold e
  rw [Nat.mod_eq_of_lt hd]

/-- Standing hypotheses on `p, q, r`. -/
structure Fam (p q r : ℕ) : Prop where
  hp : p.Prime
  hq : q.Prime
  hr : r.Prime
  pq : p < q
  qr : q < r
  two_p : 2 * p < q
  rho : q % p + 2 ≤ p
  r1 : r % (p * q) = 1

namespace Fam

variable {p q r : ℕ} (F : Fam p q r)
include F

lemma pq_ne : p ≠ q := F.pq.ne

lemma rho_pos : 1 ≤ q % p := by
  by_contra h
  have h0 : q % p = 0 := by omega
  have := (Nat.prime_dvd_prime_iff_eq F.hp F.hq).1 (Nat.dvd_of_mod_eq_zero h0)
  exact F.pq_ne this

lemma q_split : q / p * p + q % p = q := by
  rw [mul_comm]; exact Nat.div_add_mod q p

lemma two_le_div : 2 ≤ q / p :=
  (Nat.le_div_iff_mul_le F.hp.pos).2 (by have := F.two_p; omega)

lemma r_not_dvd : ¬ r ∣ p * q := by
  intro h
  rcases (Nat.Prime.dvd_mul F.hr).1 h with h | h
  · exact absurd (Nat.le_of_dvd F.hp.pos h) (by have h1 := F.pq; have h2 := F.qr; omega)
  · exact absurd (Nat.le_of_dvd F.hq.pos h) (by have := F.qr; omega)

lemma pq_le : q ≤ p * q := Nat.le_mul_of_pos_left q F.hp.pos

/-- `Φ_pq(y)` for `y < 2q`. -/
lemma apq (y : ℕ) (hy : y < 2 * q) :
    (cyclotomic (p * q) ℤ).coeff y = e p y + (if q ≤ y then e p (y - q) else 0) := by
  by_cases h : q ≤ y
  · rw [apq_lt_two_q F.hp F.hq F.pq_ne h hy, if_pos h]
  · rw [apq_lt_q F.hp F.hq F.pq_ne (by omega), if_neg h, add_zero]

/-- **Ternary coefficients just above `pr`.** For `1 ≤ x < q`,
`a_pqr(pr + x) = [x < p] - [x = q - p]`. -/
lemma apqr_pr {x : ℕ} (hx1 : 1 ≤ x) (hxq : x < q) :
    (cyclotomic (p * q * r) ℤ).coeff (r * p + x)
      = (if x < p then 1 else 0) - (if x = q - p then 1 else 0) := by
  have hp2 := F.hp.two_le
  have h2p := F.two_p
  have hqr := F.qr
  have hpq := F.pq_le
  rw [coeff_mod_one (two_le_mul2 F.hp F.hq) F.hr F.r_not_dvd F.r1 p x (by omega) (by omega)
    (by omega)]
  have hψ : ∀ n, n < x → (psi (p * q)).coeff n = -(if n < p then 1 else 0) := by
    intro n hn
    rw [psi_pq_coeff F.hp F.hq F.pq_ne, if_neg (by omega)]
    ring
  by_cases hxp : x < p
  · rw [if_pos hxp, if_neg (by omega)]
    have h : ∀ n ∈ range x, (psi (p * q)).coeff n * (cyclotomic (p * q) ℤ).coeff (p + x - n)
        = if n = x - 1 then 1 else 0 := by
      intro n hn
      rw [mem_range] at hn
      rw [hψ n hn, if_pos (by omega), F.apq _ (by omega), if_neg (by omega), add_zero,
        show p + x - n = 1 * p + (x - n) by omega, e_mul_add (by omega)]
      split_ifs <;> omega
    rw [sum_congr rfl h, sum_ite_eq' (range x) (x - 1), if_pos (mem_range.2 (by omega))]
    ring
  · push_neg at hxp
    rw [if_neg (by omega), ← sum_range_add_sum_Ico _ hxp]
    have hzero : ∑ n ∈ Ico p x,
        (psi (p * q)).coeff n * (cyclotomic (p * q) ℤ).coeff (p + x - n) = 0 := by
      refine sum_eq_zero fun n hn => ?_
      rw [mem_Ico] at hn
      rw [hψ n hn.2, if_neg (by omega)]
      ring
    rw [hzero, add_zero]
    have h1 : ∑ n ∈ range p, (psi (p * q)).coeff n * (cyclotomic (p * q) ℤ).coeff (p + x - n)
        = - (∑ n ∈ range p, e p (p + x - n)
            + ∑ n ∈ range p, (if q ≤ p + x - n then e p (p + x - n - q) else 0)) := by
      rw [← sum_add_distrib, ← sum_neg_distrib]
      refine sum_congr rfl fun n hn => ?_
      rw [mem_range] at hn
      rw [hψ n (by omega), if_pos hn, F.apq _ (by omega)]
      ring
    have h2 : ∑ n ∈ range p, e p (p + x - n) = 0 := by
      rw [← sum_range_reflect]
      have : ∑ j ∈ range p, e p (p + x - (p - 1 - j)) = ∑ j ∈ range p, e p (x + 1 + j) := by
        refine sum_congr rfl fun j hj => ?_
        rw [mem_range] at hj
        rw [show p + x - (p - 1 - j) = x + 1 + j by omega]
      rw [this, sum_e hp2, f, f, Nat.add_mod_right]
      ring
    rw [h1, h2, zero_add]
    by_cases hcross : q ≤ x + p
    · set w := x + p - q with hw
      have h3 : ∀ n ∈ range p, (if q ≤ p + x - n then e p (p + x - n - q) else 0)
          = (if n = w then 1 else 0) - (if n + 1 = w then 1 else 0) := by
        intro n hn
        rw [mem_range] at hn
        by_cases hle : q ≤ p + x - n
        · rw [if_pos hle, e_lt (by omega)]
          split_ifs <;> omega
        · rw [if_neg hle]
          split_ifs <;> omega
      rw [sum_congr rfl h3, sum_sub_distrib, sum_ite_eq' (range p) w,
        if_pos (mem_range.2 (by omega))]
      by_cases hw0 : w = 0
      · have h4 : ∑ n ∈ range p, (if n + 1 = w then (1 : ℤ) else 0) = 0 :=
          sum_eq_zero fun n _ => if_neg (by omega)
        rw [h4, if_pos (by omega)]
        ring
      · have h4 : ∑ n ∈ range p, (if n + 1 = w then (1 : ℤ) else 0)
            = ∑ n ∈ range p, (if n = w - 1 then (1 : ℤ) else 0) :=
          sum_congr rfl fun n _ => by
            by_cases h : n = w - 1
            · rw [if_pos (by omega), if_pos h]
            · rw [if_neg (by omega), if_neg h]
        rw [h4, sum_ite_eq' (range p) (w - 1), if_pos (mem_range.2 (by omega)), if_neg (by omega)]
        ring
    · have h3 : ∑ n ∈ range p, (if q ≤ p + x - n then e p (p + x - n - q) else 0) = 0 :=
        sum_eq_zero fun n hn => if_neg (by rw [mem_range] at hn; omega)
      rw [h3, if_neg (by omega)]
      ring

/-- `a_m(pr + ρ) = 1`. -/
lemma ak : (cyclotomic (p * q * r) ℤ).coeff (r * p + q % p) = 1 := by
  have hρ := F.rho_pos
  have h2p := F.two_p
  have hρp := F.rho
  rw [F.apqr_pr hρ (by omega), if_pos (by omega), if_neg (by omega)]
  ring

/-- `ψ_m(n) = -e(n)` below `q`. -/
lemma psi_m {n : ℕ} (hn : n < q) : (psi (p * q * r)).coeff n = - e p n := by
  rw [psi_pqr_lt_r F.hp F.hq F.hr F.pq F.qr (by have := F.qr; omega),
    apq_lt_q F.hp F.hq F.pq_ne hn]

lemma i0_eq : q - p - q % p + 1 = (q / p - 1) * p + 1 := by
  have h1 := F.q_split
  have h2 := F.two_le_div
  rw [Nat.sub_mul, one_mul]
  have : p ≤ q / p * p := Nat.le_mul_of_pos_left p (by omega)
  omega

/-- `ψ_m(i₀) = 1`. -/
lemma psi_i0 : (psi (p * q * r)).coeff (q - p - q % p + 1) = 1 := by
  have h2p := F.two_p
  have hρ := F.rho_pos
  have hp2 := F.hp.two_le
  have hlt : q - p - q % p + 1 < q := by omega
  rw [F.psi_m hlt, F.i0_eq, e_mul_add F.hp.one_lt]
  simp

/-- **The short sum.** `∑_{n < i₀} ψ_m(n) a_m(k + i₀ - n) = -2`. -/
lemma short_sum :
    ∑ n ∈ range (q - p - q % p + 1), (psi (p * q * r)).coeff n
      * (cyclotomic (p * q * r) ℤ).coeff (r * p + q % p + (q - p - q % p + 1) - n) = -2 := by
  have hp2 := F.hp.two_le
  have h2p := F.two_p
  have hρ := F.rho
  have hρ1 := F.rho_pos
  have hsplit := F.q_split
  have hdiv := F.two_le_div
  set i₀ := q - p - q % p + 1 with hi₀
  set a := q - 2 * p + 2 with ha
  have hterm : ∀ n ∈ range i₀, (psi (p * q * r)).coeff n
      * (cyclotomic (p * q * r) ℤ).coeff (r * p + q % p + i₀ - n)
      = - ((if a ≤ n then e p n else 0) - (if n = 1 then e p n else 0)) := by
    intro n hn
    rw [mem_range] at hn
    rw [F.psi_m (by omega), show r * p + q % p + i₀ - n = r * p + (q - p + 1 - n) by omega,
      F.apqr_pr (by omega) (by omega)]
    by_cases h1 : n = 1
    · subst h1
      rw [if_neg (show ¬ (q - p + 1 - 1 < p) by omega),
        if_pos (show q - p + 1 - 1 = q - p by omega), if_neg (show ¬ (a ≤ 1) by omega),
        if_pos rfl]
      ring
    · rw [if_neg (show ¬ (q - p + 1 - n = q - p) by omega), if_neg h1]
      by_cases h2 : a ≤ n
      · rw [if_pos (show q - p + 1 - n < p by omega), if_pos h2]
        ring
      · rw [if_neg (show ¬ (q - p + 1 - n < p) by omega), if_neg h2]
        ring
  rw [sum_congr rfl hterm, sum_neg_distrib, sum_sub_distrib, sum_ite_eq' (range i₀) 1,
    if_pos (mem_range.2 (by omega))]
  rw [← sum_range_add_sum_Ico _ (show a ≤ i₀ by omega)]
  have hlow : ∑ n ∈ range a, (if a ≤ n then e p n else 0) = 0 :=
    sum_eq_zero fun n hn => if_neg (by rw [mem_range] at hn; omega)
  have hhigh : ∑ n ∈ Ico a i₀, (if a ≤ n then e p n else 0) = ∑ n ∈ Ico a i₀, e p n :=
    sum_congr rfl fun n hn => if_pos (mem_Ico.1 hn).1
  rw [hlow, zero_add, hhigh, sum_Ico_eq_sum_range]
  have hsum : ∑ k ∈ range (i₀ - a), e p (a + k) = ∑ k ∈ range (i₀ - a), e p (q - 2 * p + 1 + 1 + k) :=
    sum_congr rfl fun k _ => by rw [show a + k = q - 2 * p + 1 + 1 + k by omega]
  rw [hsum, sum_e hp2]
  have hf1 : f p (q - 2 * p + 1 + (i₀ - a)) = 1 := by
    rw [f, if_pos]
    rw [show q - 2 * p + 1 + (i₀ - a) = (q / p - 1) * p by
      rw [Nat.sub_mul, one_mul]
      have : p ≤ q / p * p := Nat.le_mul_of_pos_left p (by omega)
      omega]
    exact Nat.mul_mod_left _ _
  have hf0 : f p (q - 2 * p + 1) = 0 := by
    rw [f, if_neg]
    rw [show q - 2 * p + 1 = p * (q / p - 2) + (q % p + 1) by
      rw [Nat.mul_sub, mul_comm p (q / p)]
      have : 2 * p ≤ q / p * p := by nlinarith
      omega, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    omega
  have he1 : e p 1 = -1 := by
    rw [e_lt F.hp.one_lt]; simp
  rw [hf1, hf0, he1]
  ring

lemma m_ge : 2 ≤ p * q * r := two_le_mul3 F.hp F.hq F.hr

/-- For a prime `x > r` with `x ≡ ±1 (mod pqr)`: a position `i ≤ E` and a sign `ε` with
`ψ_m(i) = ε` and `[X^{xk + i}]Φ_{mx} = -2ε`, where `k = pr + ρ`. -/
lemma witness {x : ℕ} (hx : x.Prime) (hrx : r < x)
    (hx1 : x % (p * q * r) = 1 ∨ x % (p * q * r) = p * q * r - 1) :
    ∃ i : ℕ, ∃ ε : ℤ, i + (p * q * r).totient ≤ p * q * r ∧ (ε = 1 ∨ ε = -1) ∧
      (psi (p * q * r)).coeff i = ε ∧
      (cyclotomic (p * q * r * x) ℤ).coeff (x * (r * p + q % p) + i) = -2 * ε := by
  have hm := F.m_ge
  have h2p := F.two_p
  have hqr := F.qr
  have hxdiv : ¬ x ∣ p * q * r :=
    not_dvd_of_prime_gt F.hp F.hq F.hr hx (by omega) (by omega) hrx
  have hψ0 : (psi (p * q * r)).coeff (q - p - q % p + 1) ≠ 0 := by rw [F.psi_i0]; norm_num
  have hi0 := le_natDegree_of_ne_zero hψ0
  have hdeg := psi_natDegree (n := p * q * r) (by omega)
  rcases hx1 with h1 | h1
  · refine ⟨q - p - q % p + 1, 1, by omega, Or.inl rfl, F.psi_i0, ?_⟩
    have hrm : r ≤ p * q * r := Nat.le_mul_of_pos_left r (Nat.mul_pos F.hp.pos F.hq.pos)
    rw [coeff_mod_one hm hx hxdiv h1 _ _ (by omega) (by omega) (by omega), F.short_sum]
    ring
  · refine ⟨(psi (p * q * r)).natDegree - (q - p - q % p + 1), -1, by omega, Or.inr rfl, ?_, ?_⟩
    · rw [psi_coeff_symm hm hi0, F.psi_i0]
    · rw [coeff_mod_neg_one hm hx hxdiv h1 _ _ (by omega) hi0, F.short_sum]
      ring

/-- If `s ≡ ±1 (mod pqr)` is a prime above `r` then `s > φ(pqr)`. -/
lemma totient_lt {x : ℕ} (hx : x.Prime) (hrx : r < x)
    (hx1 : x % (p * q * r) = 1 ∨ x % (p * q * r) = p * q * r - 1) :
    (p * q * r).totient < x := by
  have hm := F.m_ge
  have hlt : (p * q * r).totient < p * q * r := Nat.totient_lt _ (by omega)
  by_contra hle
  push_neg at hle
  have hxm : x < p * q * r := lt_of_le_of_lt hle hlt
  rw [Nat.mod_eq_of_lt hxm] at hx1
  rcases hx1 with h | h
  · exact hx.ne_one h
  · -- `x = pqr - 1` is even, so `x = 2`
    have hodd : ∀ y : ℕ, y.Prime → p < y ∨ p = y → y % 2 = 1 := by
      intro y hy hpy
      rcases hy.eq_two_or_odd with h2 | h2
      · exfalso
        have h4 := F.hp.two_le
        have h5 : q % p + 2 ≤ p := F.rho
        have h3 : 3 ≤ p := by
          have h6 := F.rho_pos; omega
        omega
      · exact h2
    have hp := hodd p F.hp (Or.inr rfl)
    have hq := hodd q F.hq (Or.inl F.pq)
    have hr := hodd r F.hr (Or.inl (by have h1 := F.pq; have h2 := F.qr; omega))
    have hm2 : (p * q * r) % 2 = 1 := by
      rw [Nat.mul_mod, Nat.mul_mod p, hp, hq, hr]
    have hr2 := F.hr.two_le
    rcases hx.eq_two_or_odd with h2 | h2
    · omega
    · omega

end Fam

/-- **Five primes, all free.** Let `p < q < r < s < t` be primes with `q > 2p`,
`q mod p ≤ p - 2`, `r ≡ 1 (mod pq)`, `s ≡ ±1` and `t ≡ ±1 (mod pqr)`, and suppose there are
no integers `1 ≤ d ≤ E` and `c` with `|d t - c s| ≤ D`, where `D = φ(pqr)` and
`E = pqr - D`. Then `Φ_pqrst` is not flat. -/
theorem not_flat {p q r s t : ℕ} (F : Fam p q r) (hs : s.Prime) (ht : t.Prime)
    (hrs : r < s) (hst : s < t)
    (hs1 : s % (p * q * r) = 1 ∨ s % (p * q * r) = p * q * r - 1)
    (ht1 : t % (p * q * r) = 1 ∨ t % (p * q * r) = p * q * r - 1)
    (hsp : Spacing (p * q * r).totient (p * q * r - (p * q * r).totient) s t) :
    ¬ ∀ x, |(cyclotomic (p * q * r * s * t) ℤ).coeff x| ≤ 1 := by
  intro hflat
  have hm := F.m_ge
  have h2p := F.two_p
  have hqr := F.qr
  have hsm : ¬ s ∣ p * q * r := not_dvd_of_prime_gt F.hp F.hq F.hr hs (by omega) (by omega) hrs
  have htm : ¬ t ∣ p * q * r :=
    not_dvd_of_prime_gt F.hp F.hq F.hr ht (by omega) (by omega) (by omega)
  obtain ⟨i, ε, hi, hε, hψi, hPi⟩ := F.witness hs hrs hs1
  obtain ⟨j, δ, hj, hδ, hψj, hPj⟩ := F.witness ht (by omega) ht1
  have h := (four_corners_flat hm hs ht hsm htm hst (F.totient_lt hs hrs hs1) hsp hflat
    (r * p + q % p) i j hi hj).2
  rw [hψi, hψj, hPi, hPj, F.ak] at h
  rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl <;> norm_num at h

end CornerFamily

end Quinary
