import Math.NumberTheory.Cyclotomic.Quinary.Tall

/-!
# Five primes, `t ≡ ±1 (mod pqrs)`: the family `pq ∣ r - v`, `h = 0`, below the top slice

Let `s ≡ ±v (mod pqr)` with `0 < v < r` and `N = r - v` a multiple of `pq`: the family that
`Quinary.Column.of_flat_five_tall` leaves with `h = 0`. Let `2 ≤ k < p` with
`(k - 1) N < r - 1` and `r + 1 < k N`. The `k + 1` columns `p r - i v = (p - i) r + i N`,
`0 ≤ i ≤ k`, meet the row `c = k N + 1 - d(1)` as follows: the column of `p r` has the entry
`1` there (`spike_pr`), the column of `p r - k v` has the entry `1` (`col_cross`: its center
`k N` is a multiple of `pq` between `r` and `2r`), and the columns between have `0`. The sum
is `2`, against `multi_of_flat` (`no_cross`).

What is left of the family is `(p - 1) N ≤ r + 1`, or `j N = r ± 1` for some `j ≤ p - 2`
(`of_flat_five_cross`).
-/

open Polynomial Finset

namespace Quinary.Column

open ElderSix SmallFour Transfer Strip

variable {p q r s t : ℕ}

/-- `W_{pq-1}(1) = 0`. -/
lemma W_pred_one (hp : p.Prime) (hq : q.Prime) (hp3 : 3 ≤ p) (hlt : p < q) :
    W p q (p * q - 1) 1 = 0 := by
  have hn := pq_eq hp.pos hq.pos
  have h3q : 3 * q ≤ p * q := Nat.mul_le_mul_right q hp3
  have h := W_reflect hp hq hlt.ne (z := 1) (d := (p - 1) * (q - 1)) (by omega) (by omega)
    (by omega)
  rw [show (p - 1) * (q - 1) + 1 - (p - 1) * (q - 1) = 1 by omega] at h
  rw [h, W_lt_p hp hq hlt (by omega) (by omega) (by omega), if_neg (by omega)]

/-- **A column whose center is a multiple of `pq` between `r` and `2r`.** The entry in the row
`x + 1 - d(1)` is `1`. -/
lemma col_cross (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hp3 : 3 ≤ p) (hlt : p < q)
    (hqr : q < r) (hrg : (p - 1) * (q - 1) < r)
    (hR : r % (p * q) = 1 ∨ r % (p * q) = p * q - 1) {x α0 y : ℕ} (hx : p * q ∣ x)
    (hx1 : r < x) (hx2 : x < 2 * r) (hα : α0 < p) (hy : y = x + α0 * r) (hry : ¬ r ∣ y) :
    ∑ n ∈ range (x + 1 - dR p q r 1),
        (cyclotomic (p * q * r) ℤ).coeff n * (psi (p * q * r)).coeff (y - n) = 1 := by
  have hr0 := hr.pos
  have hn := pq_eq hp.pos hq.pos
  have h3q : 3 * q ≤ p * q := Nat.mul_le_mul_right q hp3
  have hg1 : 1 ≤ (p - 1) * (q - 1) := by omega
  have hd := dR_range (p := p) (q := q) (r := r) (e := 1) le_rfl hg1
  have h2r : 2 * r ≤ p * r := Nat.mul_le_mul_right r (by omega)
  have h2m : 2 * r ≤ p * q * r := Nat.mul_le_mul_right r (by omega)
  have e1 : (p * q - 1) * r = p * q * r - r := by rw [Nat.sub_mul, one_mul]
  rw [R_eq_all hp hq hr hlt hqr hrg hry (by omega : x + α0 * r = y) hd.1 hd.2 (by omega),
    psi_pq_coeff hp hq hlt.ne, if_neg (by omega), if_pos hα,
    block_two hp hq hlt hr0 hx1.le (by omega),
    Wt_dvd hp hq hlt.ne (by omega) hx hd.1 hd.2,
    show x - r = (p * q - 1) * r - (p * q * r - x) by omega,
    Wt_dR hp hq hlt hR (by omega) (by omega) (Nat.dvd_sub (Dvd.intro _ rfl) hx) (by omega)
      le_rfl hg1,
    W_pred_one hp hq hp3 hlt]
  norm_num

lemma sum_ends_one {k : ℕ} (hk : 1 ≤ k) :
    ∑ j ∈ range (k + 1), (if j = 0 ∨ j = k then (1 : ℤ) else 0) = 2 := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [sum_range_succ, sum_range_succ', if_pos (Or.inl rfl), if_pos (Or.inr rfl),
    sum_eq_zero fun j hj => if_neg (by rw [mem_range] at hj; omega)]
  norm_num

/-- **The row.** In the row `c = k N + 1 - d(1)` the columns `(p - i) r + i N`, `0 ≤ i ≤ k`,
have the entries `1, 0, …, 0, 1`. -/
theorem cross_row (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hp3 : 3 ≤ p) (hlt : p < q)
    (hqr : q < r) (hrg : (p - 1) * (q - 1) < r)
    (hR : r % (p * q) = 1 ∨ r % (p * q) = p * q - 1) {N k : ℕ} (hN : p * q ∣ N)
    (hN0 : 0 < N) (hNr : N < r) (hk2 : 2 ≤ k) (hkp : k < p)
    (hk1 : (k - 1) * N + p * q ≤ r + 1) (hk3 : r + p * q ≤ k * N + 1) :
    ∃ c, 0 < c ∧ c ≤ 2 * r ∧ ∀ i, i ≤ k →
      Qc (p * q * r) c ((p - i) * r + i * N) = if i = 0 ∨ i = k then 1 else 0 := by
  have hr0 := hr.pos
  have hn := pq_eq hp.pos hq.pos
  have h3q : 3 * q ≤ p * q := Nat.mul_le_mul_right q hp3
  have hg1 : 1 ≤ (p - 1) * (q - 1) := by omega
  have hd := dR_range (p := p) (q := q) (r := r) (e := 1) le_rfl hg1
  have hD := pr_le_totient hp hq hr hp3 hlt hqr
  have h2r : 2 * r ≤ p * r := Nat.mul_le_mul_right r (by omega)
  have hprm : 2 * (p * r) ≤ p * q * r := by
    calc 2 * (p * r) ≤ q * (p * r) := Nat.mul_le_mul_right _ hq.two_le
      _ = p * q * r := by ring
  have hkN : (k - 1) * N + N = k * N := by
    rw [← add_one_mul, show k - 1 + 1 = k by omega]
  have hkr : (p - k) * r + k * r = p * r := by rw [← add_mul, show p - k + k = p by omega]
  have hk2r : 2 * r ≤ k * r := Nat.mul_le_mul_right r hk2
  refine ⟨k * N + 1 - dR p q r 1, by omega, by omega, fun i hik => ?_⟩
  have hir : (p - i) * r ≤ p * r := Nat.mul_le_mul_right r (Nat.sub_le p i)
  have hir1 : r ≤ (p - i) * r := Nat.le_mul_of_pos_left r (by omega)
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · -- the column of `p r`
    rw [Nat.sub_zero, zero_mul, add_zero, Qc_eq (by omega) (by omega),
      spike_pr hp hq hr hlt hqr hrg (k := 2) le_rfl (by omega) (by omega) (by omega),
      K_mid hp hq hr hlt hqr hR (k := 2) le_rfl (by omega) (by omega) (by omega),
      if_pos (Or.inl rfl)]
    norm_num
  rcases Nat.lt_or_ge i k with hlt' | hge
  · -- the columns between
    have hiN : i * N ≤ (k - 1) * N := Nat.mul_le_mul_right N (by omega)
    have hiN0 : N ≤ i * N := Nat.le_mul_of_pos_left N hi0
    rw [Qc_eq (by omega) (by omega), R_centers_all hp hq hr hlt hqr (by omega),
      if_neg (by omega)]
    refine sum_eq_zero fun α _ => ?_
    by_cases hα : α * r ≤ (p - i) * r + i * N
    · rw [if_pos hα]
      have hαi : α ≤ p - i := by
        by_contra hc
        have := Nat.mul_le_mul_right r (by omega : p - i + 1 ≤ α)
        rw [add_one_mul] at this
        omega
      rcases Nat.eq_or_lt_of_le hαi with rfl | hlt2
      · rw [show (p - i) * r + i * N - (p - i) * r = i * N by omega,
          K_over hp hq hr hlt hqr (by omega),
          if_neg (fun hdvd => by have := Nat.le_of_dvd (by omega) hdvd; omega), mul_zero]
      · have := Nat.mul_le_mul_right r (by omega : α + 1 ≤ p - i)
        rw [add_one_mul] at this
        rw [K_zero_of_le hp hq hlt.ne (by omega), mul_zero]
    · rw [if_neg hα]
  · -- the column of `p r - k v`
    obtain rfl : i = k := by omega
    have hry : ¬ r ∣ (p - i) * r + i * N := fun hdvd => by
      have h1 : r ∣ i * N := (Nat.dvd_add_right (Dvd.intro_left _ rfl)).1 hdvd
      rcases (Nat.Prime.dvd_mul hr).1 h1 with h2 | h2
      · have := Nat.le_of_dvd hi0 h2
        omega
      · have := Nat.le_of_dvd hN0 h2
        omega
    rw [Qc_eq (by omega) (by omega),
      col_cross hp hq hr hp3 hlt hqr hrg hR (Dvd.dvd.mul_left hN i) (by omega) (by omega)
        (by omega : p - i < p) (add_comm _ _) hry,
      if_pos (Or.inr rfl)]

/-- **The family `pq ∣ r - v`, `h = 0`, at a crossing.** Let `Φ_pqrst` be flat with
`t ≡ ±1 (mod pqrs)`, `r ≡ ±1 (mod pq)` and `p r < s`. Then `s ≢ ±v (mod pqr)` for `0 < v < r`
with `pq ∣ N = r - v` whenever `(k - 1) N + pq ≤ r + 1` and `r + pq ≤ k N + 1` for some
`2 ≤ k < p`. -/
theorem no_cross (B : Base p q r s) (ht : t.Prime)
    (ht1 : t % (p * q * r * s) = 1 ∨ t % (p * q * r * s) = p * q * r * s - 1)
    (hflat : ∀ N, |(cyclotomic (p * q * r * s * t) ℤ).coeff N| ≤ 1)
    (hR : r % (p * q) = 1 ∨ r % (p * q) = p * q - 1) (hps : p * r < s) {v k : ℕ}
    (hv0 : 0 < v) (hvr : v < r) (hN : p * q ∣ r - v) (hk2 : 2 ≤ k) (hkp : k < p)
    (hk1 : (k - 1) * (r - v) + p * q ≤ r + 1) (hk3 : r + p * q ≤ k * (r - v) + 1)
    (hs : s % (p * q * r) = v ∨ s % (p * q * r) = p * q * r - v) : False := by
  have hp := B.hp
  have hq := B.hq
  have hr := B.hr
  have hp3 := B.p3
  have hlt := B.pq
  have hqr := B.qr
  have hr0 := hr.pos
  have hm := B.m'_ge
  have hrH := r_gt_of_flat B ht ht1 hflat
  have hrg : (p - 1) * (q - 1) < r := by
    have := Nat.mul_le_mul_left (p - 1) (Nat.sub_le q 1)
    omega
  have hD := pr_le_totient hp hq hr hp3 hlt hqr
  have hDm : (p * q * r).totient < p * q * r := Nat.totient_lt _ (by omega)
  have h2r : 2 * r ≤ p * r := Nat.mul_le_mul_right r (by omega)
  obtain ⟨N, hNz⟩ : ∃ N, v + N = r := ⟨r - v, by omega⟩
  rw [show r - v = N by omega] at hN hk1 hk3
  obtain ⟨c, hc0, hc2r, hQ⟩ := cross_row hp hq hr hp3 hlt hqr hrg hR hN (by omega) (by omega)
    hk2 hkp hk1 hk3
  have hcm : c ≤ p * q * r := by omega
  have hkN : (k - 1) * N + N = k * N := by
    rw [← add_one_mul, show k - 1 + 1 = k by omega]
  have hkr : (p - k) * r + k * r = p * r := by rw [← add_mul, show p - k + k = p by omega]
  have hk2r : 2 * r ≤ k * r := Nat.mul_le_mul_right r hk2
  have hmodz : ∀ Y i T, i ≤ k → Y = (p - i) * r + i * N + p * q * r * T →
      Qc (p * q * r) c Y = Qc (p * q * r) c ((p - i) * r + i * N) := fun Y i T hik hY => by
    have hir : (p - i) * r ≤ p * r := Nat.mul_le_mul_right r (Nat.sub_le p i)
    have hiN : i * N ≤ k * N := Nat.mul_le_mul_right N hik
    have hpn : 3 * (p * r) ≤ p * q * r := by
      calc 3 * (p * r) ≤ q * (p * r) := Nat.mul_le_mul_right _ (by omega)
        _ = p * q * r := by ring
    rw [Qc_mod hcm Y, hY, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hsum : ∀ y0 : ℕ, (∀ j, j ≤ k → ∃ i T, i ≤ k ∧ (i = 0 ∨ i = k ↔ j = 0 ∨ j = k)
      ∧ s * (k - j) + y0 = (p - i) * r + i * N + p * q * r * T) →
      ∑ j ∈ range (k + 1),
        (cyclotomic (p * q * r) ℤ).coeff j * Qc (p * q * r) c (s * (k - j) + y0) = 2 := by
    intro y0 hy
    rw [← sum_ends_one (k := k) (by omega)]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    obtain ⟨i, T, hik, hiff, hY⟩ := hy j (by omega)
    rw [B.apqr_small (by omega), one_mul, hmodz _ i T hik hY, hQ i hik, if_congr hiff rfl rfl]
  have hsm := Nat.div_add_mod s (p * q * r)
  rcases hs with hs | hs
  · -- `s ≡ v`
    obtain ⟨A, hA⟩ : ∃ A, s = p * q * r * A + v := ⟨s / (p * q * r), by omega⟩
    have key := multi_of_flat B ht ht1 hflat (k := k) (y0 := (p - k) * r + k * N) (c := c)
      (by omega) (lt_of_lt_of_le hkp (Nat.le_mul_of_pos_right p hr0)) (by omega) hc0
      (by omega) (by omega)
    rw [hsum _ (fun j hj => ⟨j, A * (k - j), hj, Iff.rfl, by
      obtain ⟨i, rfl⟩ : ∃ i, k = j + i := ⟨k - j, by omega⟩
      rw [Nat.add_sub_cancel_left, show p - j = p - (j + i) + i by omega, hA, ← hNz]
      ring⟩)] at key
    norm_num at key
  · -- `s ≡ -v`
    obtain ⟨A, hA⟩ : ∃ A, s + v = p * q * r * A := ⟨s / (p * q * r) + 1, by
      rw [mul_add, mul_one]; omega⟩
    have key := multi_of_flat B ht ht1 hflat (k := k) (y0 := p * r) (c := c)
      (by omega) (lt_of_lt_of_le hkp (Nat.le_mul_of_pos_right p hr0)) hps hc0
      (by omega) (by omega)
    rw [hsum _ (fun j hj => ⟨k - j, A * (k - j), by omega, by omega, by
      have e : p * r = (p - (k - j)) * r + (k - j) * r := by
        rw [← add_mul, show p - (k - j) + (k - j) = p by omega]
      calc s * (k - j) + p * r
          = (p - (k - j)) * r + (k - j) * N + (s + v) * (k - j) := by
            rw [e, ← hNz]; ring
        _ = (p - (k - j)) * r + (k - j) * N + p * q * r * (A * (k - j)) := by
            rw [hA]; ring⟩)] at key
    norm_num at key

/-- A multiple `M` of `n` below `r + n - 1`, for `r ≡ ±1 (mod n)`: `M ≤ r + 1`, and
`M = r ± 1` if `M > r + 1 - n`. -/
lemma near_mult {n M : ℕ} (hn : 3 ≤ n) (hR : r % n = 1 ∨ r % n = n - 1) (hM : n ∣ M)
    (h1 : M + 1 < r + n) : M ≤ r + 1 ∧ (r + 1 < M + n → M + 1 = r ∨ M = r + 1) := by
  obtain ⟨b, rfl⟩ := hM
  have hdm := Nat.div_add_mod r n
  rcases hR with h | h
  · rw [h] at hdm
    have h2 : n * b < n * (r / n + 1) := by rw [mul_add, mul_one]; omega
    have h3 := Nat.lt_of_mul_lt_mul_left h2
    have h4 := Nat.mul_le_mul_left n (by omega : b ≤ r / n)
    refine ⟨by omega, fun h5 => ?_⟩
    have h6 : n * (r / n) < n * (b + 1) := by rw [mul_add, mul_one]; omega
    have h7 := Nat.lt_of_mul_lt_mul_left h6
    obtain rfl : b = r / n := by omega
    exact Or.inl hdm
  · rw [h] at hdm
    have h2 : n * b < n * (r / n + 2) := by rw [mul_add]; omega
    have h3 := Nat.lt_of_mul_lt_mul_left h2
    have h4 := Nat.mul_le_mul_left n (by omega : b ≤ r / n + 1)
    rw [mul_add, mul_one] at h4
    refine ⟨by omega, fun h5 => ?_⟩
    have h6 : n * (r / n) < n * b := by omega
    have h7 := Nat.lt_of_mul_lt_mul_left h6
    obtain rfl : b = r / n + 1 := by omega
    rw [mul_add, mul_one]
    exact Or.inr (by omega)

/-- If no `2 ≤ k < p` gives a crossing, then `(p - 1) N ≤ r + 1`, or `j N = r ± 1` for some
`1 ≤ j ≤ p - 2`. -/
lemma cross_arith {n N : ℕ} (hn : 3 ≤ n) (hR : r % n = 1 ∨ r % n = n - 1) (hN : n ∣ N)
    (hNr : N < r) (hp2 : 2 ≤ p)
    (h : ∀ k, 2 ≤ k → k < p → ¬ ((k - 1) * N + n ≤ r + 1 ∧ r + n ≤ k * N + 1)) :
    (p - 1) * N ≤ r + 1
      ∨ ∃ j, 1 ≤ j ∧ j + 2 ≤ p ∧ (j * N + 1 = r ∨ j * N = r + 1) := by
  have key : ∀ k, 1 ≤ k → k < p →
      k * N + 1 < r + n ∨ ∃ j, 1 ≤ j ∧ j < k ∧ (j * N + 1 = r ∨ j * N = r + 1) := by
    intro k hk1
    induction k, hk1 using Nat.le_induction with
    | base => intro _; left; omega
    | succ k hk1 ih =>
      intro hkp
      rcases ih (by omega) with h1 | ⟨j, hj1, hjk, hj⟩
      · by_cases hb : r + n ≤ (k + 1) * N + 1
        · have h2 := h (k + 1) (by omega) hkp
          rw [Nat.add_sub_cancel] at h2
          have h3 : r + 1 < k * N + n := by
            by_contra hc
            exact h2 ⟨by omega, hb⟩
          exact Or.inr ⟨k, hk1, by omega,
            (near_mult hn hR (Dvd.dvd.mul_left hN k) h1).2 h3⟩
        · exact Or.inl (by omega)
      · exact Or.inr ⟨j, hj1, by omega, hj⟩
  rcases key (p - 1) (by omega) (by omega) with h1 | ⟨j, hj1, hjk, hj⟩
  · exact Or.inl (near_mult hn hR (Dvd.dvd.mul_left hN (p - 1)) h1).1
  · exact Or.inr ⟨j, hj1, by omega, hj⟩

/-- **Five primes, `t ≡ ±1 (mod pqrs)`: what a flat `Φ_pqrst` forces.** Then `r ≡ ±1 (mod pq)`,
`q ≡ -1 (mod p)`, and `s ≡ ±(h r + v) (mod pqr)` with `h ≤ p - 2`, `0 < v < r` in one of three
families: `h = 0`, `pq ∣ r - v`, and `(p - 1)(r - v) ≤ r + 1` or `j (r - v) = r ± 1` for some
`1 ≤ j ≤ p - 2`; or `r ≡ -1` and `v = r - 1`; or `r ≡ -1`, `h = 0`, `v < q` and
`v ≡ 1 (mod p)`. -/
theorem of_flat_five_cross (B : Base p q r s) (ht : t.Prime)
    (ht1 : t % (p * q * r * s) = 1 ∨ t % (p * q * r * s) = p * q * r * s - 1)
    (hflat : ∀ N, |(cyclotomic (p * q * r * s * t) ℤ).coeff N| ≤ 1) :
    (r % (p * q) = 1 ∨ r % (p * q) = p * q - 1) ∧ q % p = p - 1
      ∧ ∃ h v, h + 2 ≤ p ∧ 0 < v ∧ v < r
        ∧ (s % (p * q * r) = h * r + v ∨ s % (p * q * r) = p * q * r - (h * r + v))
        ∧ ((h = 0 ∧ p * q ∣ r - v ∧ ((p - 1) * (r - v) ≤ r + 1
              ∨ ∃ j, 1 ≤ j ∧ j + 2 ≤ p ∧ (j * (r - v) + 1 = r ∨ j * (r - v) = r + 1)))
          ∨ (r % (p * q) = p * q - 1 ∧ v = r - 1)
          ∨ (r % (p * q) = p * q - 1 ∧ h = 0 ∧ v < q ∧ v % p = 1)) := by
  obtain ⟨hs1, -, -, -⟩ := of_flat_five_near B ht ht1 hflat
  obtain ⟨hR, hqp, h, v, hh, hv0, hvr, hs, hfam⟩ := of_flat_five_tall B ht ht1 hflat
  have hp3 := B.p3
  have hpr : (p - 1) * r + r = p * r := by rw [← add_one_mul, show p - 1 + 1 = p by omega]
  have h2p : p + (p - 1) ≤ p * q := by
    have := Nat.mul_le_mul_left p B.hq.two_le
    omega
  have hbig : (p + (p - 1)) * r ≤ p * q * r := Nat.mul_le_mul_right r h2p
  rw [add_mul] at hbig
  have hps : p * r < s := by omega
  refine ⟨hR, hqp, h, v, hh, hv0, hvr, hs, ?_⟩
  rcases hfam with ⟨h0, hA⟩ | hB | hC
  · refine Or.inl ⟨h0, hA, ?_⟩
    subst h0
    rw [zero_mul, zero_add] at hs
    exact cross_arith (by omega) hR hA (by omega) (by omega) fun k hk2 hkp hk =>
      no_cross B ht ht1 hflat hR hps hv0 hvr hA hk2 hkp hk.1 hk.2 hs
  · exact Or.inr (Or.inl hB)
  · exact Or.inr (Or.inr hC)

/-- **Coverage of the family `t ≡ ±1 (mod pqrs)`.** For all primes `3 ≤ p < q < r < s` and
every prime `t ≡ ±1 (mod pqrs)`: either `Φ_pqrst` has a coefficient of absolute value at
least `2`, or `r`, `q` and `s` are as in `of_flat_five_cross`. There is no other case. -/
theorem covered_cross (B : Base p q r s) (ht : t.Prime)
    (ht1 : t % (p * q * r * s) = 1 ∨ t % (p * q * r * s) = p * q * r * s - 1) :
    (∃ N, 2 ≤ |(cyclotomic (p * q * r * s * t) ℤ).coeff N|)
      ∨ ((r % (p * q) = 1 ∨ r % (p * q) = p * q - 1) ∧ q % p = p - 1
        ∧ ∃ h v, h + 2 ≤ p ∧ 0 < v ∧ v < r
          ∧ (s % (p * q * r) = h * r + v ∨ s % (p * q * r) = p * q * r - (h * r + v))
          ∧ ((h = 0 ∧ p * q ∣ r - v ∧ ((p - 1) * (r - v) ≤ r + 1
                ∨ ∃ j, 1 ≤ j ∧ j + 2 ≤ p ∧ (j * (r - v) + 1 = r ∨ j * (r - v) = r + 1)))
            ∨ (r % (p * q) = p * q - 1 ∧ v = r - 1)
            ∨ (r % (p * q) = p * q - 1 ∧ h = 0 ∧ v < q ∧ v % p = 1))) := by
  by_cases hflat : ∀ N, |(cyclotomic (p * q * r * s * t) ℤ).coeff N| ≤ 1
  · exact Or.inr (of_flat_five_cross B ht ht1 hflat)
  · push Not at hflat
    obtain ⟨N, hN⟩ := hflat
    exact Or.inl ⟨N, by omega⟩

end Quinary.Column
