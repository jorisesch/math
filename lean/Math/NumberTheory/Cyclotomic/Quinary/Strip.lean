import Math.NumberTheory.Cyclotomic.Quinary.FortySeven

/-!
# Five primes, `t ≡ ±1 (mod pqrs)`: the fourth prime between `p r` and `(p + 1) r`

For primes `3 ≤ p < q < r < s` with `p r < s < (p + 1) r` and a prime `t ≡ ±1 (mod pqrs)`, the
polynomial `Φ_pqrst` has a coefficient of absolute value at least `2`
(`exists_coeff_two_of_strip`). There is no condition on `q` or on `r`.

* **Duality at degree `s`** (`short_at`). For a prime `s ∤ m`, `s < m` and `0 < c ≤ s`,
  `∑_{n<c} ψ_ms(n) a_ms(s - n) = ∑_{n<c} a_m(n) ψ_m(s - n) - a_m(1)`.
  For `m = pqr`, `a_m(1) = 1`, so with a flat `Φ_pqrst` the sums
  `R(c) = ∑_{n<c} a_pqr(n) ψ_pqr(s - n)` are nonnegative (`exists_coeff_of_at`).
* **The sums `R`** (`R_eq`). For `x = s - c₀ r`, `c₀ < p` and `1 ≤ d ≤ g < r`,
  `R(x + 1 - d) = -(W_x(d) - W_{x-r}(d) + W_{x-pr}(d))`.
* Summing over `d`: `Λ(x) - Λ(x - r) + Λ(x - p r) ≤ 0`. So `Λ(s - k r)` is nondecreasing in
  `1 ≤ k ≤ p`, and `Λ(s - p r) ≤ Λ(s - r) + 1`. One `s - A r` with `1 ≤ A < p` is divisible
  by `p`, and `s - p r` is not; their values of `Λ` differ by more than `1`.

With `FortySeven.of_flat_five` this gives `of_flat_five'`: a flat `Φ_pqrst` with
`t ≡ ±1 (mod pqrs)` has `s > (p + 1) r`, `r ≡ ±1 (mod pq)` and `q ≡ -1 (mod p)`. The theorem
`covered` says the same as a case split with no gap.
-/

open Polynomial Finset

namespace Quinary.Strip

open ElderSix SmallFour Transfer

/-! ### Duality at degree `s` -/

/-- `Φ_{ms}` at degree `s`. -/
lemma coeff_at_prime {m s : ℕ} (hm : 2 ≤ m) (hs : s.Prime) (hdiv : ¬ s ∣ m) (hsm : s < m) :
    (cyclotomic (m * s) ℤ).coeff s = - (psi m).coeff s + (cyclotomic m ℤ).coeff 1 := by
  have h := class_formula (M := m) hm hs hdiv 1 0 hs.pos
  rw [mul_one, add_zero] at h
  rw [h, sum_range_succ, sum_range_one, cyclotomic_coeff_zero ℤ hm,
    show (s * (1 - 0) + 0) % m = s by rw [Nat.sub_zero, mul_one, add_zero, Nat.mod_eq_of_lt hsm],
    show (s * (1 - 1) + 0) % m = 0 by simp, psi_coeff_zero hm]
  ring

/-- **Duality at degree `s`.** -/
theorem short_at {m s : ℕ} (hm : 2 ≤ m) (hs : s.Prime) (hdiv : ¬ s ∣ m) (hsm : s < m) {c : ℕ}
    (hc0 : 0 < c) (hcs : c ≤ s) :
    ∑ n ∈ range c, (psi (m * s)).coeff n * (cyclotomic (m * s) ℤ).coeff (s - n)
      = ∑ n ∈ range c, (cyclotomic m ℤ).coeff n * (psi m).coeff (s - n)
        - (cyclotomic m ℤ).coeff 1 := by
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  rw [sum_range_succ', sum_range_succ']
  have hterm : ∀ n ∈ range c',
      (psi (m * s)).coeff (n + 1) * (cyclotomic (m * s) ℤ).coeff (s - (n + 1))
        = (cyclotomic m ℤ).coeff (n + 1) * (psi m).coeff (s - (n + 1)) := by
    intro n hn
    rw [mem_range] at hn
    rw [psi_mul_prime_coeff hm hs hdiv (by omega : n + 1 < s),
      coeff_lt_prime hm hs hdiv (by omega : s - (n + 1) < s), Nat.mod_eq_of_lt (by omega)]
    ring
  rw [sum_congr rfl hterm, psi_mul_prime_coeff hm hs hdiv hs.pos, Nat.sub_zero,
    coeff_at_prime hm hs hdiv hsm, cyclotomic_coeff_zero ℤ hm]
  ring

variable {p q r s t : ℕ}

/-- **From three primes to five, at degree `s`.** If some
`R(c) = ∑_{n<c} a_pqr(n) ψ_pqr(s - n)` is negative, then `Φ_pqrst` has a coefficient of
absolute value at least `2`. -/
theorem exists_coeff_of_at (B : Base p q r s) (ht : t.Prime)
    (ht1 : t % (p * q * r * s) = 1 ∨ t % (p * q * r * s) = p * q * r * s - 1)
    (hsm : s < p * q * r) {c : ℕ} (hc0 : 0 < c) (hcs : c ≤ s)
    (h : ∑ n ∈ range c, (cyclotomic (p * q * r) ℤ).coeff n * (psi (p * q * r)).coeff (s - n) < 0) :
    ∃ i, 2 ≤ |(cyclotomic (p * q * r * s * t) ℤ).coeff i| := by
  have hdeg := B.s_le_deg_psi
  have ha1 : (cyclotomic (p * q * r) ℤ).coeff 1 = 1 := B.apqr_small (by have := B.p3; omega)
  have hST : ShortTwo (p * q * r * s) s := by
    refine ⟨s - c, c, hc0, by omega, ?_⟩
    rw [show s - c + c = s by omega, short_at B.m'_ge B.hs B.sdiv hsm hc0 hcs, ha1, le_abs']
    left
    linarith
  exact hST.exists_coeff B.m_ge ht (t_ndvd B ht ht1) ht1 B.s_le_m (by omega)

/-! ### Three primes: `ψ_pqr` below `q r` and `Φ_pqr` below `(p + 1) r` -/

/-- `ψ_pqr` below `q r`. -/
lemma psi_pqr_low (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hlt : p < q) (hqr : q < r)
    {y : ℕ} (hy : y < q * r) :
    (psi (p * q * r)).coeff y
      = ∑ α ∈ range p, if α * r ≤ y then - b p q (y - α * r) else 0 := by
  rw [psi_mul_prime (Nat.mul_pos hp.pos hq.pos) hr (r_ndvd hp hq hr hlt hqr),
    mul_comm (cyclotomic (p * q) ℤ), coeff_expand_mul hr.pos _ _ (le_refl y)]
  have h1 : ∀ j ∈ range (y + 1 + p), j ∉ range (y + 1) →
      (if r * j ≤ y then (psi (p * q)).coeff j * (cyclotomic (p * q) ℤ).coeff (y - r * j)
        else 0) = 0 := by
    intro j _ hj
    rw [mem_range] at hj
    have : j ≤ r * j := Nat.le_mul_of_pos_left j hr.pos
    rw [if_neg (by omega)]
  have h2 : ∀ j ∈ range (y + 1 + p), j ∉ range p →
      (if r * j ≤ y then (psi (p * q)).coeff j * (cyclotomic (p * q) ℤ).coeff (y - r * j)
        else 0) = 0 := by
    intro j _ hj
    rw [mem_range] at hj
    by_cases h : r * j ≤ y
    · have hjq : j < q := by
        have h3 : r * j < r * q := by rw [mul_comm r q]; omega
        exact Nat.lt_of_mul_lt_mul_left h3
      rw [if_pos h, psi_pq_coeff hp hq hlt.ne, if_neg (by omega), if_neg (by omega)]
      ring
    · rw [if_neg h]
  rw [sum_subset (range_subset_range.2 (by omega : y + 1 ≤ y + 1 + p)) h1,
    ← sum_subset (range_subset_range.2 (by omega : p ≤ y + 1 + p)) h2]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  rw [mul_comm r j]
  by_cases h : j * r ≤ y
  · rw [if_pos h, if_pos h, psi_pq_coeff hp hq hlt.ne, if_neg (by omega), if_pos hj, b]
    ring
  · rw [if_neg h, if_neg h]

/-- `Φ_pqr` below `(p + 1) r`. -/
lemma apqr_mid (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hlt : p < q) (hqr : q < r)
    {m : ℕ} (hm : m < (p + 1) * r) :
    (cyclotomic (p * q * r) ℤ).coeff m
      = cz p q m - (if r ≤ m then cz p q (m - r) else 0)
        + (if p * r ≤ m then cz p q (m - p * r) else 0) := by
  rw [add_one_mul] at hm
  by_cases hmp : m < p * r
  · rw [apqr_low hp hq hr hlt hqr hmp, if_neg (by omega : ¬ p * r ≤ m), add_zero]
  · obtain ⟨e, rfl⟩ : ∃ e, m = r * p + e := ⟨m - r * p, by rw [mul_comm r p]; omega⟩
    have hrp : r * p = p * r := mul_comm r p
    have hr1 : r ≤ r * p := Nat.le_mul_of_pos_right r hp.pos
    have e1 : r * (p - 1) = r * p - r := Nat.mul_sub_one r p
    rw [FortySeven.apqr_top hp hq hr hlt hqr (by omega : e < r), if_pos (by omega), if_pos (by omega),
      cz, cz, cz, show r * p + e - r = r * (p - 1) + e by omega,
      show r * p + e - p * r = e by omega]
    ring

/-- The tail of `Φ_pq` against `Φ_pqr`, below `(p + 1) r`. -/
lemma tail_mid (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hlt : p < q) (hqr : q < r)
    {z d : ℕ} (hd : 1 ≤ d) (hz : z < (p + 1) * r) :
    ∑ j ∈ Ico d (z + 1), b p q j * (cyclotomic (p * q * r) ℤ).coeff (z - j)
      = Wt p q z d - Wt p q (z - r) d + Wt p q (z - p * r) d := by
  have hrp : r ≤ p * r := Nat.le_mul_of_pos_left r hp.pos
  have h := sum_Ico_shift_guard (fun j => b p q j * cz p q (z - r - j)) hd z r
  have h' := sum_Ico_shift_guard (fun j => b p q j * cz p q (z - p * r - j)) hd z (p * r)
  rw [Wt, Wt, Wt, ← h, ← h', ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_Ico] at hj
  rw [apqr_mid hp hq hr hlt hqr (by omega : z - j < (p + 1) * r)]
  by_cases h1 : j + r ≤ z
  · by_cases h2 : j + p * r ≤ z
    · rw [if_pos h1, if_pos h2, if_pos (by omega : r ≤ z - j),
        if_pos (by omega : p * r ≤ z - j), show z - j - r = z - r - j by omega,
        show z - j - p * r = z - p * r - j by omega]
      ring
    · rw [if_pos h1, if_neg h2, if_pos (by omega : r ≤ z - j),
        if_neg (by omega : ¬ p * r ≤ z - j), show z - j - r = z - r - j by omega]
      ring
  · rw [if_neg h1, if_neg (by omega : ¬ j + p * r ≤ z), if_neg (by omega : ¬ r ≤ z - j),
      if_neg (by omega : ¬ p * r ≤ z - j)]
    ring

/-! ### The sums `K` and `R` -/

/-- A prefix of `Φ_pqr` against `Φ_pq`, read at degree `x`. -/
noncomputable def K (p q r x c : ℕ) : ℤ :=
  ∑ n ∈ range c, if n ≤ x then (cyclotomic (p * q * r) ℤ).coeff n * b p q (x - n) else 0

/-- A prefix that reaches `x` gives the full product `Φ_pqr Φ_pq = Φ_pq(X^r)`. -/
lemma K_full (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hlt : p < q) (hqr : q < r)
    {x c : ℕ} (hxc : x < c) (hrx : ¬ r ∣ x) : K p q r x c = 0 := by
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
    conv3 hp hq hr hlt hqr, if_neg hrx]

/-- A prefix below `x` gives tails. -/
lemma K_tail (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hlt : p < q) (hqr : q < r)
    {x c : ℕ} (hc0 : 0 < c) (hcx : c ≤ x) (hx : x < (p + 1) * r) :
    K p q r x c
      = Wt p q x (x + 1 - c) - Wt p q (x - r) (x + 1 - c) + Wt p q (x - p * r) (x + 1 - c) := by
  have h0 : K p q r x c
      = ∑ n ∈ range c, (cyclotomic (p * q * r) ℤ).coeff n * b p q (x - n) := by
    rw [K]
    exact sum_congr rfl fun n hn => by
      rw [mem_range] at hn
      exact if_pos (by omega)
  rw [h0, ← tail_mid hp hq hr hlt hqr (by omega : 1 ≤ x + 1 - c) hx,
    sum_Ico_eq_sum_range, show x + 1 - (x + 1 - c) = c by omega, ← sum_range_reflect]
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  rw [show x - (c - 1 - k) = x + 1 - c + k by omega,
    show x - (x + 1 - c + k) = c - 1 - k by omega]
  ring

/-- `R(c) = ∑_{n<c} a_pqr(n) ψ_pqr(s - n)` as a sum over the centers `α r`. -/
lemma R_centers (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hlt : p < q) (hqr : q < r)
    {s c : ℕ} (hs1 : p * r ≤ s) (hs2 : s < q * r) (hcs : c ≤ s) :
    ∑ n ∈ range c, (cyclotomic (p * q * r) ℤ).coeff n * (psi (p * q * r)).coeff (s - n)
      = - ∑ α ∈ range p, K p q r (s - α * r) c := by
  have hterm : ∀ n ∈ range c,
      (cyclotomic (p * q * r) ℤ).coeff n * (psi (p * q * r)).coeff (s - n)
        = ∑ α ∈ range p, - (if n ≤ s - α * r
            then (cyclotomic (p * q * r) ℤ).coeff n * b p q (s - α * r - n) else 0) := by
    intro n hn
    rw [mem_range] at hn
    rw [psi_pqr_low hp hq hr hlt hqr (by omega : s - n < q * r), mul_sum]
    refine sum_congr rfl fun α hα => ?_
    rw [mem_range] at hα
    have h1 : (α + 1) * r ≤ p * r := Nat.mul_le_mul_right r hα
    rw [add_one_mul] at h1
    by_cases h : n ≤ s - α * r
    · rw [if_pos h, if_pos (by omega : α * r ≤ s - n),
        show s - n - α * r = s - α * r - n by omega]
      ring
    · rw [if_neg h, if_neg (by omega : ¬ α * r ≤ s - n)]
      ring
  rw [sum_congr rfl hterm, sum_comm, ← sum_neg_distrib]
  refine sum_congr rfl fun α _ => ?_
  rw [K, sum_neg_distrib]

/-- **The sums `R` at the centers.** For `x = s - c₀ r` with `c₀ < p` and `1 ≤ d ≤ g`,
`R(x + 1 - d) = -(W_x(d) - W_{x-r}(d) + W_{x-pr}(d))`. -/
theorem R_eq (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hlt : p < q) (hqr : q < r)
    (hrg : (p - 1) * (q - 1) < r) {s c0 x d : ℕ} (hs1 : p * r < s) (hs2 : s < (p + 1) * r)
    (hrs : ¬ r ∣ s) (hc0 : c0 < p) (hx : x + c0 * r = s) (hd1 : 1 ≤ d)
    (hdg : d ≤ (p - 1) * (q - 1)) :
    ∑ n ∈ range (x + 1 - d),
        (cyclotomic (p * q * r) ℤ).coeff n * (psi (p * q * r)).coeff (s - n)
      = - (Wt p q x d - Wt p q (x - r) d + Wt p q (x - p * r) d) := by
  have hpq1 : (p + 1) * r ≤ q * r := Nat.mul_le_mul_right r (by omega)
  have hs2' := hs2
  rw [add_one_mul] at hs2'
  have hc0r : (c0 + 1) * r ≤ p * r := Nat.mul_le_mul_right r hc0
  rw [add_one_mul] at hc0r
  rw [R_centers hp hq hr hlt hqr hs1.le (by omega) (by omega),
    sum_eq_single_of_mem c0 (mem_range.2 hc0), show s - c0 * r = x by omega,
    K_tail hp hq hr hlt hqr (by omega) (by omega) (by omega),
    show x + 1 - (x + 1 - d) = d by omega]
  intro α hα hne
  rw [mem_range] at hα
  have hαr : (α + 1) * r ≤ p * r := Nat.mul_le_mul_right r hα
  rw [add_one_mul] at hαr
  rcases Nat.lt_or_gt_of_ne hne with hlt' | hgt
  · -- an earlier center: the tails start above `g`
    have h1 : (α + 1) * r ≤ c0 * r := Nat.mul_le_mul_right r hlt'
    rw [add_one_mul] at h1
    rw [K_tail hp hq hr hlt hqr (by omega) (by omega) (by omega),
      Wt_of_gt hp hq hlt.ne (by omega), Wt_of_gt hp hq hlt.ne (by omega),
      Wt_of_gt hp hq hlt.ne (by omega)]
    ring
  · -- a later center: the prefix reaches it
    have h1 : (c0 + 1) * r ≤ α * r := Nat.mul_le_mul_right r hgt
    rw [add_one_mul] at h1
    refine K_full hp hq hr hlt hqr (by omega) (fun hdvd => hrs ?_)
    have h2 : r ∣ s - α * r + α * r := (Nat.dvd_add_right (Dvd.intro_left α rfl)).2 hdvd |>.trans
      (dvd_of_eq (add_comm _ _))
    rwa [show s - α * r + α * r = s by omega] at h2

/-! ### The strip -/

/-- With a flat `Φ_pqrst`: `Λ(x) - Λ(x - r) + Λ(x - p r) ≤ 0` at every `x = s - c₀ r`,
`c₀ < p`. -/
theorem Lam_ineq (B : Base p q r s) (hs1 : p * r < s) (hs2 : s < (p + 1) * r) (ht : t.Prime)
    (ht1 : t % (p * q * r * s) = 1 ∨ t % (p * q * r * s) = p * q * r * s - 1)
    (hflat : ∀ N, |(cyclotomic (p * q * r * s * t) ℤ).coeff N| ≤ 1) {c0 x : ℕ} (hc0 : c0 < p)
    (hx : x + c0 * r = s) :
    Lam p q x - Lam p q (x - r) + Lam p q (x - p * r) ≤ 0 := by
  have hlt := B.pq
  have hqr := B.qr
  have hp3 := B.p3
  have hrH := r_gt_of_flat B ht ht1 hflat
  have hg := g_add p B.hq.pos
  have hrg : (p - 1) * (q - 1) < r := by omega
  have hs2' := hs2
  rw [add_one_mul] at hs2'
  have hc0r : (c0 + 1) * r ≤ p * r := Nat.mul_le_mul_right r hc0
  rw [add_one_mul] at hc0r
  have hrs : ¬ r ∣ s := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq B.hr B.hs).1 h
    have := B.rs
    omega
  have hsm : s < p * q * r := by
    have h1 : (p + 1) * r ≤ p * q * r := Nat.mul_le_mul_right r (by
      have := Nat.mul_le_mul_left p (show 2 ≤ q by omega)
      omega)
    omega
  have key : ∀ d ∈ Ico 1 ((p - 1) * (q - 1) + 1),
      Wt p q x d - Wt p q (x - r) d + Wt p q (x - p * r) d ≤ 0 := by
    intro d hd
    rw [mem_Ico] at hd
    have hR := R_eq B.hp B.hq B.hr hlt hqr hrg hs1 hs2 hrs hc0 hx hd.1 (by omega)
    by_contra hc
    rw [not_le] at hc
    obtain ⟨N, hN⟩ := exists_coeff_of_at B ht ht1 hsm (c := x + 1 - d) (by omega) (by omega)
      (by rw [hR]; linarith)
    have := hflat N
    omega
  have hsum := sum_nonpos key
  rw [sum_add_distrib, sum_sub_distrib, sum_Wt' B.hp B.hq hlt.ne, sum_Wt' B.hp B.hq hlt.ne,
    sum_Wt' B.hp B.hq hlt.ne] at hsum
  exact hsum

/-- **Five primes, `t ≡ ±1 (mod pqrs)`, `p r < s < (p + 1) r`.** For primes
`3 ≤ p < q < r < s` with `p r < s < (p + 1) r` and a prime `t ≡ ±1 (mod pqrs)`, the polynomial
`Φ_pqrst` has a coefficient of absolute value at least `2`. -/
theorem exists_coeff_two_of_strip (B : Base p q r s) (hs1 : p * r < s) (hs2 : s < (p + 1) * r)
    (ht : t.Prime)
    (ht1 : t % (p * q * r * s) = 1 ∨ t % (p * q * r * s) = p * q * r * s - 1) :
    ∃ N, 2 ≤ |(cyclotomic (p * q * r * s * t) ℤ).coeff N| := by
  by_contra hc
  push Not at hc
  have hflat : ∀ N, |(cyclotomic (p * q * r * s * t) ℤ).coeff N| ≤ 1 := fun N => by
    have := hc N; omega
  have : Fact p.Prime := ⟨B.hp⟩
  have hlt := B.pq
  have hqr := B.qr
  have hrs := B.rs
  have hp3 := B.p3
  have hqge := B.q_ge
  have hr0 := B.hr.pos
  have hs2' := hs2
  rw [add_one_mul] at hs2'
  have hI := fun c0 x (h1 : c0 < p) (h2 : x + c0 * r = s) =>
    Lam_ineq B hs1 hs2 ht ht1 hflat h1 h2
  -- the chain `Λ(s - j r) ≤ Λ(s - k r)` for `1 ≤ j ≤ k ≤ p`
  have chain : ∀ j, 1 ≤ j → ∀ k, j ≤ k → k ≤ p →
      Lam p q (s - j * r) ≤ Lam p q (s - k * r) := by
    intro j hj1 k hjk
    induction k, hjk using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ k hjk ih =>
      intro hkp
      have hkr : (k + 1) * r ≤ p * r := Nat.mul_le_mul_right r hkp
      have hkr' := hkr
      rw [add_one_mul] at hkr'
      have h1r : r ≤ k * r := Nat.le_mul_of_pos_left r (by omega)
      have h := hI k (s - k * r) (by omega) (by omega)
      rw [show s - k * r - p * r = 0 by omega, Lam_zero,
        show s - k * r - r = s - (k + 1) * r by rw [add_one_mul]; omega] at h
      linarith [ih (by omega)]
  -- the top inequality
  have top := hI 0 s (by omega) (by omega)
  -- the index `A` with `p ∣ s - A r`
  have hpr : ¬ p ∣ r := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq B.hp B.hr).1 h; omega
  have hps : ¬ p ∣ s := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq B.hp B.hs).1 h; omega
  have hr0' : (r : ZMod p) ≠ 0 := by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hpr
  have hs0' : (s : ZMod p) ≠ 0 := by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hps
  obtain ⟨A, hAp, hA⟩ : ∃ A, A < p ∧ (A : ZMod p) * (r : ZMod p) = (s : ZMod p) := by
    refine ⟨((s : ZMod p) * (r : ZMod p)⁻¹).val, ZMod.val_lt _, ?_⟩
    rw [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hr0', mul_one]
  have hA1 : 1 ≤ A := by
    rcases Nat.eq_zero_or_pos A with rfl | h
    · rw [Nat.cast_zero, zero_mul] at hA
      exact absurd hA.symm hs0'
    · exact h
  have hAr : (A + 1) * r ≤ p * r := Nat.mul_le_mul_right r hAp
  rw [add_one_mul] at hAr
  have hpA : p ∣ s - A * r := by
    refine (ZMod.natCast_eq_zero_iff _ _).1 ?_
    rw [Nat.cast_sub (by omega)]
    push_cast
    rw [hA, sub_self]
  have hpP : ¬ p ∣ s - p * r := by
    intro h
    apply hps
    have h2 := (Nat.dvd_add_right (Dvd.intro r rfl : p ∣ p * r)).2 h
    rwa [show p * r + (s - p * r) = s by omega] at h2
  have c1 := chain A hA1 p hAp.le le_rfl
  have c2 := chain 1 le_rfl A hA1 hAp.le
  rw [one_mul] at c2
  rw [Lam_unit hps (fun h => by
    have := (Nat.prime_dvd_prime_iff_eq B.hq B.hs).1 h; omega)] at top
  have hp3' : (3 : ℤ) ≤ p := by exact_mod_cast hp3
  have hq' : (p : ℤ) + 2 ≤ q := by exact_mod_cast hqge
  have hprod : (8 : ℤ) ≤ ((p : ℤ) - 1) * (q - 1) := by nlinarith
  by_cases hqA : q ∣ s - A * r
  · rw [Lam_pq B.hp B.hq hlt.ne (by omega) hpA hqA] at c1 c2
    by_cases hqP : q ∣ s - p * r
    · rw [Lam_q (by omega) hpP hqP] at c1 top
      nlinarith
    · rw [Lam_unit hpP hqP] at c1 top
      nlinarith
  · rw [Lam_p (by omega) hpA hqA] at c1 c2
    by_cases hqP : q ∣ s - p * r
    · rw [Lam_q (by omega) hpP hqP] at c1 top
      linarith
    · rw [Lam_unit hpP hqP] at c1 top
      linarith

/-- **Five primes, `t ≡ ±1 (mod pqrs)`: what a flat `Φ_pqrst` forces.** Then
`s > (p + 1) r`, `r ≡ ±1 (mod pq)` and `q ≡ -1 (mod p)`. -/
theorem of_flat_five' (B : Base p q r s) (ht : t.Prime)
    (ht1 : t % (p * q * r * s) = 1 ∨ t % (p * q * r * s) = p * q * r * s - 1)
    (hflat : ∀ N, |(cyclotomic (p * q * r * s * t) ℤ).coeff N| ≤ 1) :
    (p + 1) * r < s ∧ (r % (p * q) = 1 ∨ r % (p * q) = p * q - 1) ∧ q % p = p - 1 := by
  obtain ⟨h1, h2, h3⟩ := FortySeven.of_flat_five B ht ht1 hflat
  have hp3 := B.p3
  have hlt := B.pq
  have hqr := B.qr
  have hrs := B.rs
  have hstrip : (p + 1) * r < s := by
    by_contra hc
    have hne : s ≠ (p + 1) * r := by
      intro he
      rcases (Nat.dvd_prime B.hs).1 (Dvd.intro_left (p + 1) he.symm) with h | h
      · have := B.hr.two_le
        omega
      · have : r ≤ p * r := Nat.le_mul_of_pos_left r B.hp.pos
        rw [add_one_mul] at he
        omega
    obtain ⟨N, hN⟩ := exists_coeff_two_of_strip B h1 (by omega) ht ht1
    have := hflat N
    omega
  refine ⟨hstrip, h2, ?_⟩
  rcases h3 with h3 | h3
  · exact h3
  · -- `r ≡ ±1 (mod pq)` gives `r > pq`, so `p r + p q < (p + 1) r`
    exfalso
    have hpqodd : (p * q) % 2 = 1 := by
      rw [Nat.mul_mod, odd_of_prime_ge B.hp hp3, odd_of_prime_ge B.hq (by omega)]
    have hrodd := odd_of_prime_ge B.hr (by omega)
    have hpq0 : 0 < p * q := Nat.mul_pos B.hp.pos B.hq.pos
    have hrn : p * q < r := by
      by_contra hc
      have hrne : r ≠ p * q := by
        intro he
        rcases (Nat.dvd_prime B.hr).1 (Dvd.intro q he.symm) with h | h <;> omega
      rw [Nat.mod_eq_of_lt (by omega)] at h2
      omega
    rw [add_one_mul] at hstrip
    omega

/-- **Coverage of the family `t ≡ ±1 (mod pqrs)`.** For all primes `3 ≤ p < q < r < s` and
every prime `t ≡ ±1 (mod pqrs)`: either `Φ_pqrst` has a coefficient of absolute value at
least `2`, or `s > (p + 1) r`, `r ≡ ±1 (mod pq)` and `q ≡ -1 (mod p)`. There is no other
case. -/
theorem covered (B : Base p q r s) (ht : t.Prime)
    (ht1 : t % (p * q * r * s) = 1 ∨ t % (p * q * r * s) = p * q * r * s - 1) :
    (∃ N, 2 ≤ |(cyclotomic (p * q * r * s * t) ℤ).coeff N|)
      ∨ ((p + 1) * r < s ∧ (r % (p * q) = 1 ∨ r % (p * q) = p * q - 1) ∧ q % p = p - 1) := by
  by_cases h : ∃ N, 2 ≤ |(cyclotomic (p * q * r * s * t) ℤ).coeff N|
  · exact Or.inl h
  · push Not at h
    exact Or.inr (of_flat_five' B ht ht1 (fun N => by have := h N; omega))

end Quinary.Strip
