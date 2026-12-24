import Math.NumberTheory.Cyclotomic.Quinary.Reflect

/-!
# Five primes, `t ≡ ±1 (mod pqrs)`: sums of two shifted rows

For a prime `s ∤ m` the short sums of the base `m s` that end at `s + y₀`, `y₀ < s`, are sums
of two entries of the same row of the base `m` (`short_pair`):
`∑_{n<c} ψ_ms(n) a_ms(s + y₀ - n) = R_{(s + y₀) mod m}(c) + a_m(1) R_{y₀}(c)`, where
`R_x(c) = ∑_{n<c} a_m(n) ψ_m(x - n)`. So a flat `Φ_pqrst` with `t ≡ ±1 (mod pqrs)` bounds
every such pair by `1` (`pair_of_flat`).

For `m = pqr` the column of `p r` is `1` in the rows `r < c ≤ p r`, up to one term
(`spike_pr`): `R_{pr}(c) = 1 - K(k r, c)` for `(k - 1) r < c ≤ k r`. Pairing it with the
column of `p r - w`, `w = h r + v` the distance from `s` to the multiples of `pqr`, gives
`delta_nonneg`: in those rows `W_{jr - v}(d) ≥ W_{(j-1)r - v}(d)`.
-/

open Polynomial Finset

namespace Quinary.Column

open ElderSix SmallFour Transfer Strip

/-! ### Two rows -/

/-- **Sums of two shifted rows.** -/
theorem short_pair {m s : ℕ} (hm : 2 ≤ m) (hs : s.Prime) (hdiv : ¬ s ∣ m) {y0 c : ℕ}
    (hy0s : y0 < s) (hy0m : y0 < m) (hcy : c ≤ y0 + 1) (hcx : c ≤ (s + y0) % m + 1)
    (hcs : c ≤ s) :
    ∑ n ∈ range c, (psi (m * s)).coeff n * (cyclotomic (m * s) ℤ).coeff (s + y0 - n)
      = ∑ n ∈ range c, (cyclotomic m ℤ).coeff n * (psi m).coeff ((s + y0) % m - n)
        + (cyclotomic m ℤ).coeff 1
          * ∑ n ∈ range c, (cyclotomic m ℤ).coeff n * (psi m).coeff (y0 - n) := by
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun n hn => ?_
  rw [mem_range] at hn
  have hcl := class_formula (M := m) hm hs hdiv 1 (y0 - n) (by omega)
  rw [mul_one, show s + (y0 - n) = s + y0 - n by omega] at hcl
  have hmod := Nat.mod_add_div (s + y0) m
  have hlt := Nat.mod_lt (s + y0) (show 0 < m by omega)
  have e1 : (s * (1 - 0) + (y0 - n)) % m = (s + y0) % m - n := by
    rw [Nat.sub_zero, mul_one,
      show s + (y0 - n) = (s + y0) % m - n + m * ((s + y0) / m) by omega,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have e2 : (s * (1 - 1) + (y0 - n)) % m = y0 - n := by
    rw [Nat.sub_self, mul_zero, zero_add, Nat.mod_eq_of_lt (by omega)]
  rw [psi_mul_prime_coeff hm hs hdiv (by omega : n < s), hcl, sum_range_succ, sum_range_one,
    cyclotomic_coeff_zero ℤ hm, e1, e2]
  ring

variable {p q r : ℕ}

/-! ### The array `K` -/

/-- `K(x, c) = 0` when the prefix ends `g` below `x`. -/
lemma K_zero_of_le (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {x c : ℕ}
    (h : c + (p - 1) * (q - 1) ≤ x) : K p q r x c = 0 := by
  rw [K]
  refine sum_eq_zero fun n hn => ?_
  rw [mem_range] at hn
  rw [if_pos (by omega), b_of_gt hp hq hpq (by omega), mul_zero]

/-- `K(x, c)` when the prefix reaches `x`. -/
lemma K_over (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hlt : p < q) (hqr : q < r)
    {x c : ℕ} (hxc : x < c) : K p q r x c = if r ∣ x then b p q (x / r) else 0 := by
  have h1 : ∑ n ∈ Ico (x + 1) c,
      (if n ≤ x then (cyclotomic (p * q * r) ℤ).coeff n * b p q (x - n) else 0) = 0 :=
    sum_eq_zero fun n hn => by
      rw [mem_Ico] at hn
      exact if_neg (by omega)
  have h2 : ∑ n ∈ range (x + 1),
      (if n ≤ x then (cyclotomic (p * q * r) ℤ).coeff n * b p q (x - n) else 0)
        = ∑ n ∈ range (x + 1), (cyclotomic (p * q * r) ℤ).coeff n * b p q (x - n) :=
    sum_congr rfl fun n hn => by
      rw [mem_range] at hn
      exact if_pos (by omega)
  rw [K, ← sum_range_add_sum_Ico _ (show x + 1 ≤ c by omega), h1, add_zero, h2,
    conv3 hp hq hr hlt hqr]

/-- Only `b_0 = 1` and `b_1 = -1` count below `p`. -/
lemma block_range (hp : p.Prime) (hq : q.Prime) (hlt : p < q) {N x d : ℕ}
    (hN2 : 2 ≤ N) (hNp : N ≤ p) :
    ∑ l ∈ range N, b p q l * Wt p q (x - l * r) d = Wt p q x d - Wt p q (x - r) d := by
  rw [sum_eq_add_of_mem 0 1 (mem_range.2 (by omega)) (mem_range.2 (by omega)) (by omega),
    b_small hp hq hlt (by omega), b_small hp hq hlt (by omega), if_pos rfl,
    if_neg (by omega), if_pos rfl, zero_mul, Nat.sub_zero]
  · simp only [one_mul]
    ring
  · intro l hl hne
    rw [mem_range] at hl
    rw [b_small hp hq hlt (by omega), if_neg hne.1, if_neg hne.2, zero_mul]

/-- A block of two terms: for `r ≤ x < p r`, `∑_l b_l W_{x - l r}(d) = W_x(d) - W_{x-r}(d)`. -/
lemma block_two (hp : p.Prime) (hq : q.Prime) (hlt : p < q) (hr : 0 < r) {x d : ℕ}
    (hx1 : r ≤ x) (hx2 : x < p * r) :
    ∑ l ∈ range (x / r + 1), b p q l * Wt p q (x - l * r) d
      = Wt p q x d - Wt p q (x - r) d := by
  have hxp : x / r < p := Nat.div_lt_of_lt_mul (by rwa [mul_comm] at hx2)
  have hx1' : 1 ≤ x / r := (Nat.le_div_iff_mul_le hr).2 (by omega)
  exact block_range hp hq hlt (by omega) (by omega)

/-! ### The column of `p r` -/

/-- **The column of `p r`.** In the rows `(k - 1) r < c ≤ k r`, `2 ≤ k ≤ p`:
`R_{pr}(c) = 1 - K(k r, c)`. -/
theorem spike_pr (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hlt : p < q) (hqr : q < r)
    (hrg : (p - 1) * (q - 1) < r) {k c : ℕ} (hk2 : 2 ≤ k) (hkp : k ≤ p)
    (hc1 : (k - 1) * r < c) (hc2 : c ≤ k * r) :
    ∑ n ∈ range c, (cyclotomic (p * q * r) ℤ).coeff n * (psi (p * q * r)).coeff (p * r - n)
      = 1 - K p q r (k * r) c := by
  have hr0 := hr.pos
  have hkr : k * r ≤ p * r := Nat.mul_le_mul_right r hkp
  have hk1 : (k - 1) * r + r = k * r := by
    rw [← add_one_mul, show k - 1 + 1 = k by omega]
  have hp_le : p ≤ p * r := Nat.le_mul_of_pos_right p hr0
  have hkr1 : r ≤ (k - 1) * r := Nat.le_mul_of_pos_left r (by omega)
  rw [R_centers_all hp hq hr hlt hqr (by omega : c ≤ p * r)]
  -- only the centers `α < p` count
  have hcut : ∑ α ∈ range (p * r + 1),
        (if α * r ≤ p * r then (psi (p * q)).coeff α * K p q r (p * r - α * r) c else 0)
      = ∑ α ∈ range p, - K p q r ((p - α) * r) c := by
    rw [← sum_subset (range_subset_range.2 (by omega : p ≤ p * r + 1))]
    · refine sum_congr rfl fun α hα => ?_
      rw [mem_range] at hα
      rw [if_pos (Nat.mul_le_mul_right r hα.le), psi_pq_coeff hp hq hlt.ne,
        if_neg (by omega), if_pos hα, Nat.sub_mul]
      ring
    · intro α _ hα
      rw [mem_range, not_lt] at hα
      by_cases h : α * r ≤ p * r
      · have hαp : α ≤ p := Nat.le_of_mul_le_mul_right h hr0
        have : α = p := by omega
        subst this
        rw [if_pos h, psi_pq_coeff hp hq hlt.ne, if_neg (by omega), if_neg (by omega)]
        ring
      · rw [if_neg h]
  rw [hcut, sum_eq_add_of_mem (p - 1) (p - k) (mem_range.2 (by omega)) (mem_range.2 (by omega))
    (by omega)]
  · rw [show p - (p - 1) = 1 by omega, show p - (p - k) = k by omega, one_mul,
      K_over hp hq hr hlt hqr (by omega : r < c), if_pos (dvd_refl r), Nat.div_self hr0,
      b_small hp hq hlt (by omega : 1 < p), if_neg (by omega), if_pos rfl]
    ring
  · intro α hα hne
    rw [mem_range] at hα
    rcases Nat.lt_or_ge (p - α) k with hlt' | hge
    · -- `1 < p - α < k`: the prefix reaches the center
      have h1 : (p - α + 1) * r ≤ k * r := Nat.mul_le_mul_right r hlt'
      rw [add_one_mul] at h1
      rw [K_over hp hq hr hlt hqr (by omega), if_pos (Dvd.intro_left _ rfl),
        Nat.mul_div_cancel _ hr0, b_small hp hq hlt (by omega), if_neg (by omega),
        if_neg (by omega), neg_zero]
    · -- `p - α > k`: the prefix stops `g` below
      have h1 : (k + 1) * r ≤ (p - α) * r := Nat.mul_le_mul_right r (by omega)
      rw [add_one_mul] at h1
      rw [K_zero_of_le hp hq hlt.ne (by omega), neg_zero]

/-! ### Five primes: the pair at `p r` -/

variable {s t : ℕ}

lemma two_s_le_deg_psi (B : Base p q r s) : 2 * s ≤ (psi (p * q * r * s)).natDegree := by
  have hm' := B.m'_ge
  have h1 := deg_psi B.hp B.hq B.hr B.pq B.qr
  have h2 : 2 ≤ p * r := le_trans B.hp.two_le (Nat.le_mul_of_pos_right p B.hr.pos)
  rw [psi_mul_prime (by omega) B.hs B.sdiv, natDegree_mul (cyclotomic_ne_zero _ ℤ)
    (by
      intro h
      have := congrArg natDegree h
      rw [natDegree_expand, natDegree_zero] at this
      rcases Nat.mul_eq_zero.1 this with h3 | h3
      · omega
      · have := B.hs.pos; omega),
    natDegree_expand]
  have h3 : 2 * s ≤ (psi (p * q * r)).natDegree * s := Nat.mul_le_mul_right s (by omega)
  omega

/-- **Two rows are flat together.** If `Φ_pqrst` is flat and `t ≡ ±1 (mod pqrs)`, then
`|R_{(s + y₀) mod pqr}(c) + R_{y₀}(c)| ≤ 1`. -/
theorem pair_of_flat (B : Base p q r s) (ht : t.Prime)
    (ht1 : t % (p * q * r * s) = 1 ∨ t % (p * q * r * s) = p * q * r * s - 1)
    (hflat : ∀ N, |(cyclotomic (p * q * r * s * t) ℤ).coeff N| ≤ 1) {y0 c : ℕ}
    (hy0s : y0 < s) (hy0m : y0 < p * q * r) (hc0 : 0 < c) (hcy : c ≤ y0 + 1)
    (hcx : c ≤ (s + y0) % (p * q * r) + 1) (hcs : c ≤ s) :
    |∑ n ∈ range c, (cyclotomic (p * q * r) ℤ).coeff n
          * (psi (p * q * r)).coeff ((s + y0) % (p * q * r) - n)
      + ∑ n ∈ range c, (cyclotomic (p * q * r) ℤ).coeff n * (psi (p * q * r)).coeff (y0 - n)|
      ≤ 1 := by
  by_contra hc
  rw [not_le] at hc
  have hm := B.m'_ge
  have hdeg := two_s_le_deg_psi B
  have ha1 : (cyclotomic (p * q * r) ℤ).coeff 1 = 1 := B.apqr_small (by have := B.p3; omega)
  have h2s : 2 * s ≤ p * q * r * s := Nat.mul_le_mul_right s hm
  have hST : ShortTwo (p * q * r * s) (s + y0) := by
    refine ⟨s + y0 - c, c, hc0, by omega, ?_⟩
    rw [show s + y0 - c + c = s + y0 by omega,
      short_pair hm B.hs B.sdiv hy0s hy0m hcy hcx hcs, ha1, one_mul]
    omega
  obtain ⟨N, hN⟩ := hST.exists_coeff B.m_ge ht (t_ndvd B ht ht1) ht1 (by omega) (by omega)
  have := hflat N
  omega

/-- **The pair at `p r`.** Let `Φ_pqrst` be flat, `t ≡ ±1 (mod pqrs)`, `g < r`, and
`s ≡ ±w (mod pqr)` with `w = h r + v`, `0 < v < r`. For a block `2 ≤ j ≤ p - h` of the column
of `p r - w` and a row `c = j r - v + 1 - d` above `r` in which the column of `p r` is `1`:
`W_{jr - v}(d) ≥ W_{(j-1)r - v}(d)`. -/
theorem delta_nonneg (B : Base p q r s) (ht : t.Prime)
    (ht1 : t % (p * q * r * s) = 1 ∨ t % (p * q * r * s) = p * q * r * s - 1)
    (hflat : ∀ N, |(cyclotomic (p * q * r * s * t) ℤ).coeff N| ≤ 1)
    (hrg : (p - 1) * (q - 1) < r) {h v j d k : ℕ} (hv0 : 0 < v) (hvr : v < r)
    (hps : p * r < s)
    (hs : s % (p * q * r) = h * r + v ∨ s % (p * q * r) = p * q * r - (h * r + v))
    (hj2 : 2 ≤ j) (hjp : j + h ≤ p) (hd1 : 1 ≤ d) (hdg : d ≤ (p - 1) * (q - 1))
    (hk2 : 2 ≤ k) (hkp : k ≤ p) (hc1 : (k - 1) * r < j * r - v + 1 - d)
    (hc2 : j * r - v + 1 - d ≤ k * r) (hK : K p q r (k * r) (j * r - v + 1 - d) = 0) :
    Wt p q ((j - 1) * r - v) d ≤ Wt p q (j * r - v) d := by
  have hp := B.hp
  have hq := B.hq
  have hr := B.hr
  have hlt := B.pq
  have hqr := B.qr
  have hr0 := hr.pos
  have hm := B.m'_ge
  have hp3 := B.p3
  -- sizes
  have hjr : (j - 1) * r + r = j * r := by rw [← add_one_mul, show j - 1 + 1 = j by omega]
  have h1r : r ≤ (j - 1) * r := Nat.le_mul_of_pos_left r (by omega)
  have hkr : r ≤ (k - 1) * r := Nat.le_mul_of_pos_left r (by omega)
  have hjh : (j + h) * r ≤ p * r := Nat.mul_le_mul_right r hjp
  rw [add_mul] at hjh
  have hpr_m : p * r < p * q * r := by
    have h1 : p * 1 < p * q := Nat.mul_lt_mul_of_pos_left B.hq.one_lt hp.pos
    rw [mul_one] at h1
    exact Nat.mul_lt_mul_of_pos_right h1 hr0
  have hw : h * r + v < p * r := by omega
  set c := j * r - v + 1 - d with hc
  -- the two columns
  have hspike := spike_pr hp hq hr hlt hqr hrg hk2 hkp hc1 hc2
  rw [hK, sub_zero] at hspike
  have hrz : ¬ r ∣ p * r - (h * r + v) := by
    intro hdvd
    have h3 : r ∣ p * r - h * r - (p * r - (h * r + v)) :=
      Nat.dvd_sub (Nat.dvd_sub (Dvd.intro_left p rfl) (Dvd.intro_left h rfl)) hdvd
    rw [show p * r - h * r - (p * r - (h * r + v)) = v by omega] at h3
    exact absurd (Nat.le_of_dvd hv0 h3) (by omega)
  have hα : (p - h - j) * r = p * r - h * r - j * r := by rw [Nat.sub_mul, Nat.sub_mul]
  have hblock := R_eq_all hp hq hr hlt hqr hrg (z := p * r - (h * r + v)) (α0 := p - h - j)
    (x := j * r - v) (d := d) hrz (by omega) hd1 hdg (by omega)
  rw [psi_pq_coeff hp hq hlt.ne, if_neg (by omega), if_pos (by omega),
    block_two hp hq hlt hr0 (by omega) (by
      have : j * r ≤ p * r := Nat.mul_le_mul_right r (by omega)
      omega),
    show j * r - v - r = (j - 1) * r - v by omega] at hblock
  -- the pair
  have hsm : s % (p * q * r) < p * q * r := Nat.mod_lt _ (by omega)
  have hsge : s % (p * q * r) ≤ s := Nat.mod_le _ _
  have hdm := Nat.mod_add_div s (p * q * r)
  have hc0 : 0 < c := by omega
  have hcpr : c ≤ p * r := by omega
  have key : ∀ x1 y0 : ℕ, (s + y0) % (p * q * r) = x1 → y0 < s → y0 < p * q * r →
      c ≤ y0 + 1 → c ≤ x1 + 1 →
      |∑ n ∈ range c, (cyclotomic (p * q * r) ℤ).coeff n * (psi (p * q * r)).coeff (x1 - n)
        + ∑ n ∈ range c, (cyclotomic (p * q * r) ℤ).coeff n
            * (psi (p * q * r)).coeff (y0 - n)| ≤ 1 := by
    intro x1 y0 hx1 h1 h2 h3 h4
    have := pair_of_flat B ht ht1 hflat h1 h2 hc0 h3 (by omega) (by omega : c ≤ s)
    rwa [hx1] at this
  rcases hs with hs | hs
  · have hx1 : (s + (p * r - (h * r + v))) % (p * q * r) = p * r := by
      rw [show s + (p * r - (h * r + v)) = p * r + p * q * r * (s / (p * q * r)) by omega,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hpr_m]
    have := key _ _ hx1 (by omega) (by omega) (by omega) (by omega)
    rw [hspike, hblock] at this
    rw [abs_le] at this
    linarith [this.2]
  · have hx1 : (s + p * r) % (p * q * r) = p * r - (h * r + v) := by
      rw [show s + p * r
          = p * r - (h * r + v) + p * q * r * (s / (p * q * r) + 1) by
        rw [mul_add, mul_one]; omega,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have := key _ _ hx1 hps hpr_m (by omega) (by omega)
    rw [hspike, hblock] at this
    rw [abs_le] at this
    linarith [this.1]

end Quinary.Column
