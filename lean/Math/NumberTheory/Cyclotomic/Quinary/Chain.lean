import Math.NumberTheory.Cyclotomic.Quinary.Pair

/-!
# Five primes, `t ≡ ±1 (mod pqrs)`: the classes near a multiple of `pqr`

Let `r ≡ ±1 (mod pq)`, `q ≡ -1 (mod p)` and `s ≡ ±(h r + v) (mod pqr)` with `h ≤ p - 2`,
`0 < v < r`: the one cell that `Quinary.Column.covered_near` leaves in the family
`t ≡ ±1 (mod pqrs)`. If `Φ_pqrst` is flat, the pairs of `Quinary.Column.delta_nonneg` give a
chain `W_{r-v} ≤ W_{2r-v} ≤ ⋯ ≤ W_{(p-h)r-v}`, entry by entry. The residues `j r - v` modulo
`pq` are consecutive, and exactly one of them, at some `1 ≤ j₀ ≤ p - h - 1`, is a multiple of
`p`. The chain breaks where it leaves that multiple, unless `pq ∣ r - v`, or the entry that
breaks it lies outside the rows where the pair is available. `classes_of_flat`:
a flat `Φ_pqrst` forces `pq ∣ r - v`, or `r ≡ -1` and `v = r - 1`, or `r ≡ -1`, `h = 0`,
`v < q` and `v ≡ 1 (mod p)`.
-/

open Polynomial Finset

namespace Quinary.Column

open ElderSix SmallFour Transfer Strip

/-! ### Arithmetic -/

lemma div_tri (n x y : ℕ) :
    n * (x / n) + n ≤ n * (y / n) ∨ n * (x / n) = n * (y / n)
      ∨ n * (y / n) + n ≤ n * (x / n) := by
  rcases Nat.lt_trichotomy (x / n) (y / n) with h | h | h
  · left
    have := Nat.mul_le_mul_left n (Nat.succ_le_of_lt h)
    rwa [Nat.mul_succ] at this
  · right; left; rw [h]
  · right; right
    have := Nat.mul_le_mul_left n (Nat.succ_le_of_lt h)
    rwa [Nat.mul_succ] at this

lemma mod_sub_of {n a v ρ y : ℕ} (hva : v ≤ a) (hρ : ρ < n)
    (h : (a + y) % n = (ρ + v + y) % n) : (a - v) % n = ρ := by
  have h1 : a - v + (v + y) ≡ ρ + (v + y) [MOD n] := by
    rw [show a - v + (v + y) = a + y by omega, show ρ + (v + y) = ρ + v + y by omega]
    exact h
  have h2 : (a - v) % n = ρ % n := Nat.ModEq.add_right_cancel' (v + y) h1
  rwa [Nat.mod_eq_of_lt hρ] at h2

/-- The residue of `j r - v` when `r ≡ 1`. -/
lemma res_pos {n r j v ρ : ℕ} (hr1 : r % n = 1) (hvj : v ≤ j * r) (hρ : ρ < n)
    (h : ρ + v % n = j ∨ ρ + v % n = j + n) : (j * r - v) % n = ρ := by
  apply mod_sub_of (y := 0) hvj hρ
  rw [add_zero, add_zero, Nat.mul_mod, hr1, mul_one, Nat.mod_mod, ← Nat.add_mod_mod ρ v n]
  rcases h with h | h
  · rw [h]
  · rw [h, Nat.add_mod_right]

/-- The residue of `j r - v` when `r ≡ -1`. -/
lemma res_neg {n r j v ρ : ℕ} (hn : 0 < n) (hr1 : r % n = n - 1) (hvj : v ≤ j * r)
    (hρ : ρ < n) (h : ρ + v % n + j = n ∨ ρ + v % n + j = 2 * n) : (j * r - v) % n = ρ := by
  apply mod_sub_of (y := j) hvj hρ
  have h0 : (r + 1) % n = 0 := by
    rw [Nat.add_mod, hr1]
    rcases Nat.lt_or_ge 1 n with h1 | h1
    · rw [Nat.mod_eq_of_lt h1, show n - 1 + 1 = n by omega, Nat.mod_self]
    · have : n = 1 := by omega
      subst this
      exact Nat.mod_one _
  rw [show j * r + j = j * (r + 1) by ring, Nat.mul_mod, h0, mul_zero, Nat.zero_mod,
    show ρ + v + j = ρ + j + v by omega, ← Nat.add_mod_mod (ρ + j) v n]
  rcases h with h | h
  · rw [show ρ + j + v % n = n by omega, Nat.mod_self]
  · rw [show ρ + j + v % n = 2 * n by omega, Nat.mul_mod_left]

lemma mul_pred_mod {n k : ℕ} (hk0 : 0 < k) (hkn : k ≤ n) : k * (n - 1) % n = n - k := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  obtain ⟨y, rfl⟩ : ∃ y, n' = y + k' := ⟨n' - k', by omega⟩
  rw [show (k' + 1) * (y + k' + 1 - 1) = y + (y + k' + 1) * k' by
      rw [Nat.add_sub_cancel]; ring,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  omega

lemma not_dvd_succ {p u : ℕ} (h2 : 2 ≤ p) (hpu : p ∣ u) : ¬ p ∣ u + 1 := fun h => by
  have := Nat.le_of_dvd Nat.one_pos ((Nat.dvd_add_right hpu).1 h)
  omega

lemma not_dvd_pred {p u : ℕ} (h2 : 2 ≤ p) (hpu : p ∣ u) (hu : 0 < u) : ¬ p ∣ u - 1 := fun h => by
  have h1 := Nat.dvd_sub hpu h
  rw [show u - (u - 1) = 1 by omega] at h1
  have := Nat.le_of_dvd Nat.one_pos h1
  omega

lemma ne_one_add_mul {p u : ℕ} (h2 : 2 ≤ p) (hpu : p ∣ u) (k : ℕ) : u ≠ 1 + p * k := fun h => by
  rw [h] at hpu
  have := Nat.le_of_dvd Nat.one_pos ((Nat.dvd_add_left (dvd_mul_right p k)).1 hpu)
  omega

lemma dvd_succ_of_mod {p q : ℕ} (h2 : 2 ≤ p) (hqp : q % p = p - 1) : p ∣ q + 1 := by
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod, hqp, Nat.mod_eq_of_lt (by omega : 1 < p), show p - 1 + 1 = p by omega,
    Nat.mod_self]

/-- A multiple of `p` below `q + p` is below `q`, or it is `q + 1`. -/
lemma mult_cases {p q u : ℕ} (h2 : 2 ≤ p) (hqp : q % p = p - 1) (hpu : p ∣ u)
    (hu : u < q + p) : u < q ∨ u = q + 1 := by
  have hq1 := dvd_succ_of_mod h2 hqp
  by_contra hc
  rw [not_or, not_lt] at hc
  rcases Nat.lt_or_ge (q + 1) u with h | h
  · have := Nat.le_of_dvd (by omega) (Nat.dvd_sub hpu hq1)
    omega
  · have h1 : u = q := by omega
    rw [h1] at hpu
    have h3 : p ∣ q + 1 - q := Nat.dvd_sub hq1 hpu
    rw [Nat.add_sub_cancel_left] at h3
    have := Nat.le_of_dvd Nat.one_pos h3
    omega

variable {p q r : ℕ}

/-! ### Values of the binary sums -/

/-- `W_z(d) = -[d = 1]` for `0 < z < p`. -/
lemma W_lt_p (hp : p.Prime) (hq : q.Prime) (hlt : p < q) {z d : ℕ} (hz0 : 0 < z) (hzp : z < p)
    (hd : 1 ≤ d) : W p q z d = if d = 1 then -1 else 0 := by
  rw [W_closed, show z + 1 - p = 0 by omega, show z + 1 - q = 0 by omega, Nat.zero_sub,
    Nat.zero_min, V_zero]
  by_cases h1 : d = 1
  · subst h1
    rw [if_pos rfl, show min (z + 1) 1 = 1 by omega, V_one hp hq]
    ring
  · rw [if_neg h1]
    have hV : V p q (min (z + 1) d) = 0 := by
      have := V_non hp hq hlt.ne (N := min (z + 1) d - 1) (by omega)
        (fun hdvd => by have := Nat.le_of_dvd (by omega) hdvd; omega)
      rwa [show min (z + 1) d - 1 + 1 = min (z + 1) d by omega] at this
    rw [hV]
    ring

/-- `W_u(u) = 1` at a multiple `u` of `p` below `q`. -/
lemma W_mul_self (hp : p.Prime) (hq : q.Prime) (hlt : p < q) {u : ℕ} (hu0 : 0 < u)
    (hpu : p ∣ u) (huq : u < q) : W p q u u = 1 := by
  have h2 := hp.two_le
  have hpu' : p ≤ u := Nat.le_of_dvd hu0 hpu
  have hV0 : V p q u = 0 := by
    have := V_non hp hq hlt.ne (N := u - 1) (by omega) (not_dvd_pred h2 hpu hu0)
    rwa [show u - 1 + 1 = u by omega] at this
  have hV1 : V p q (u + 1 - p) = 1 := by
    obtain ⟨a, rfl⟩ := hpu
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 :=
      ⟨a - 1, by
        have : a ≠ 0 := by rintro rfl; simp at hu0
        omega⟩
    have ha : a' ≤ p * a' := Nat.le_mul_of_pos_left a' hp.pos
    rw [mul_add, mul_one] at huq
    rw [show p * (a' + 1) + 1 - p = 1 + p * a' by rw [mul_add, mul_one]; omega]
    exact V_mul hp hq hlt.ne (by omega)
  rw [W_closed, show min (u + 1) u = u by omega, show min (u + 1 - p) u = u + 1 - p by omega,
    show u + 1 - q = 0 by omega, Nat.zero_sub, Nat.zero_min, V_zero, hV0, hV1]
  ring

/-- `W_{u+1}(u) = 0` at a multiple `u` of `p`, `u + 1 < q`. -/
lemma W_succ_self (hp : p.Prime) (hq : q.Prime) (hlt : p < q) {u : ℕ} (hpu : p ∣ u)
    (huq : u + 1 < q) : W p q (u + 1) u = 0 :=
  W_small_zero hp hq hlt huq (not_dvd_succ hp.two_le hpu) (ne_one_add_mul hp.two_le hpu _)

/-- `W_{u-1}(u) = 0` at a multiple `u` of `p` below `q`. -/
lemma W_pred_self (hp : p.Prime) (hq : q.Prime) (hlt : p < q) {u : ℕ} (hu0 : 0 < u)
    (hpu : p ∣ u) (huq : u < q) : W p q (u - 1) u = 0 :=
  W_small_zero hp hq hlt (by omega) (not_dvd_pred hp.two_le hpu hu0)
    (ne_one_add_mul hp.two_le hpu _)

/-- `W_{q+1}(q+1) = 0` when `p ∣ q + 1`. -/
lemma W_top_self (hp : p.Prime) (hq : q.Prime) (hlt : p < q) (hq1 : p ∣ q + 1) :
    W p q (q + 1) (q + 1) = 0 := by
  have h2 := hp.two_le
  have hVq : V p q (q + 1) = 1 := by
    have := V_mul_add hp hq hlt.ne (a := 0) hq.pos
    rwa [mul_zero, add_zero, add_comm 1 q] at this
  have hV1 : V p q (q + 2 - p) = 1 := by
    obtain ⟨a, ha⟩ := hq1
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 :=
      ⟨a - 1, by
        have : a ≠ 0 := by rintro rfl; simp at ha
        omega⟩
    have ha' : a' ≤ p * a' := Nat.le_mul_of_pos_left a' hp.pos
    rw [mul_add, mul_one] at ha
    rw [show q + 2 - p = 1 + p * a' by omega]
    exact V_mul hp hq hlt.ne (by omega)
  have hV2 : V p q 2 = 0 :=
    V_non hp hq hlt.ne (N := 1) (by omega)
      (fun hdvd => by have := Nat.le_of_dvd Nat.one_pos hdvd; omega)
  rw [W_closed, show min (q + 1 + 1) (q + 1) = q + 1 by omega,
    show min (q + 1 + 1 - p) (q + 1) = q + 2 - p by omega,
    show min (q + 1 + 1 - q) (q + 1) = 2 by omega,
    show q + 1 + 1 - q - p = 0 by omega, Nat.zero_min, V_zero, hVq, hV1, hV2]
  ring

/-- `W_{q+2}(q+1) = -1` when `p ∣ q + 1`, `p ≥ 3`. -/
lemma W_top_succ (hp : p.Prime) (hq : q.Prime) (hlt : p < q) (hp3 : 3 ≤ p)
    (hq1 : p ∣ q + 1) : W p q (q + 2) (q + 1) = -1 := by
  have hVq : V p q (q + 1) = 1 := by
    have := V_mul_add hp hq hlt.ne (a := 0) hq.pos
    rwa [mul_zero, add_zero, add_comm 1 q] at this
  have hpq1 : p ∣ q + 1 - p := Nat.dvd_sub hq1 (dvd_refl p)
  have hV1 : V p q (q + 3 - p) = 0 := by
    have := V_non hp hq hlt.ne (N := q + 1 - p + 1) (by omega)
      (not_dvd_succ (by omega) hpq1)
    rwa [show q + 1 - p + 1 + 1 = q + 3 - p by omega] at this
  have hV3 : V p q 3 = 0 :=
    V_non hp hq hlt.ne (N := 2) (by omega)
      (fun hdvd => by have := Nat.le_of_dvd (by omega) hdvd; omega)
  rw [W_closed, show min (q + 2 + 1) (q + 1) = q + 1 by omega,
    show min (q + 2 + 1 - p) (q + 1) = q + 3 - p by omega,
    show min (q + 2 + 1 - q) (q + 1) = 3 by omega,
    show q + 2 + 1 - q - p = 0 by omega, Nat.zero_min, V_zero, hVq, hV1, hV3]
  ring

/-- `W_p(d) = 0` for `d > p`. -/
lemma W_p_big (hp : p.Prime) (hq : q.Prime) (hlt : p < q) {d : ℕ} (hd : p < d) :
    W p q p d = 0 := by
  have hV : V p q (p + 1) = 1 := by
    have := V_mul hp hq hlt.ne (a := 1) hq.one_lt
    rwa [mul_one, add_comm 1 p] at this
  rw [W_closed, show min (p + 1) d = p + 1 by omega, show min (p + 1 - p) d = 1 by omega,
    show p + 1 - q = 0 by omega, Nat.zero_sub, Nat.zero_min, V_zero, hV, V_one hp hq]
  ring

/-! ### The array `K` at the multiples of `r` -/

lemma mul_res_pos {n k : ℕ} (hr1 : r % n = 1) (hk : k < n) : k * r % n = k := by
  rw [Nat.mul_mod, hr1, mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hk]

lemma mul_res_neg {n k : ℕ} (hr1 : r % n = n - 1) (hk0 : 0 < k) (hk : k < n) :
    k * r % n = n - k := by
  rw [Nat.mul_mod, hr1, Nat.mod_eq_of_lt hk, mul_pred_mod hk0 hk.le]

/-- `K(k r, c) = 0` in the rows `(k - 1) r < c ≤ k r`, for `2 ≤ k ≤ p - 1` and `r ≡ ±1`. -/
lemma K_mid (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hlt : p < q) (hqr : q < r)
    (hR : r % (p * q) = 1 ∨ r % (p * q) = p * q - 1) {k c : ℕ} (hk2 : 2 ≤ k) (hkp : k < p)
    (hc1 : (k - 1) * r < c) (hc2 : c ≤ k * r) : K p q r (k * r) c = 0 := by
  have hr0 := hr.pos
  have hn := pq_eq hp.pos hq.pos
  have hq2 := hq.two_le
  have hpn : p ≤ p * q := Nat.le_mul_of_pos_right p hq.pos
  have hg1 : 1 ≤ (p - 1) * (q - 1) := Nat.mul_pos (by omega) (by omega)
  have hk1 : (k - 1) * r + r = k * r := by rw [← add_one_mul, show k - 1 + 1 = k by omega]
  have hkr : r ≤ (k - 1) * r := Nat.le_mul_of_pos_left r (by omega)
  have hkpr : k * r < p * r := Nat.mul_lt_mul_of_pos_right hkp hr0
  by_cases hcg : c + (p - 1) * (q - 1) ≤ k * r
  · exact K_zero_of_le hp hq hlt.ne hcg
  rw [K_tail' hp hq hr hlt hqr (by omega) hc2, block_two hp hq hlt hr0 (by omega) hkpr,
    show k * r - r = (k - 1) * r by omega]
  rcases hR with hr1 | hr1
  · have e1 := mul_res_pos (r := r) hr1 (by omega : k < p * q)
    have e2 := mul_res_pos (r := r) hr1 (by omega : k - 1 < p * q)
    rw [Wt_eq_W' hp hq hlt.ne (by omega) (fun hd => by
        rw [Nat.mod_eq_zero_of_dvd hd] at e1; omega) (by omega),
      Wt_eq_W' hp hq hlt.ne (by omega) (fun hd => by
        rw [Nat.mod_eq_zero_of_dvd hd] at e2; omega) (by omega), e1, e2,
      W_lt_p hp hq hlt (by omega) hkp (by omega),
      W_lt_p hp hq hlt (by omega) (by omega) (by omega), sub_self]
  · have e1 := mul_res_neg (r := r) hr1 (by omega) (by omega : k < p * q)
    have e2 := mul_res_neg (r := r) hr1 (by omega) (by omega : k - 1 < p * q)
    have f1 := W_reflect hp hq hlt.ne (z := k) (d := (p - 1) * (q - 1) + 1 - (k * r + 1 - c))
      (by omega) (by omega) (by omega)
    have f2 := W_reflect hp hq hlt.ne (z := k - 1)
      (d := (p - 1) * (q - 1) + 1 - (k * r + 1 - c)) (by omega) (by omega) (by omega)
    rw [show (p - 1) * (q - 1) + 1 - ((p - 1) * (q - 1) + 1 - (k * r + 1 - c))
      = k * r + 1 - c by omega] at f1 f2
    rw [Wt_eq_W' hp hq hlt.ne (by omega) (fun hd => by
        rw [Nat.mod_eq_zero_of_dvd hd] at e1; omega) (by omega),
      Wt_eq_W' hp hq hlt.ne (by omega) (fun hd => by
        rw [Nat.mod_eq_zero_of_dvd hd] at e2; omega) (by omega), e1, e2, f1, f2,
      W_lt_p hp hq hlt (by omega) hkp (by omega),
      W_lt_p hp hq hlt (by omega) (by omega) (by omega), sub_self]

/-- `K(p r, c) = 0` in the rows `(p - 1) r < c ≤ p r - p`, for `r ≡ 1`. -/
lemma K_top_pos (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hlt : p < q) (hqr : q < r)
    (hr1 : r % (p * q) = 1) {c : ℕ} (hc1 : (p - 1) * r < c) (hd : p + c < p * r + 1) :
    K p q r (p * r) c = 0 := by
  have hr0 := hr.pos
  have h2 := hp.two_le
  have hn := pq_eq hp.pos hq.pos
  have hq2 := hq.two_le
  have hpn : p < p * q := by
    have := Nat.mul_lt_mul_of_pos_left hq.one_lt hp.pos
    rwa [mul_one] at this
  have hg1 : 1 ≤ (p - 1) * (q - 1) := Nat.mul_pos (by omega) (by omega)
  have hk1 : (p - 1) * r + r = p * r := by rw [← add_one_mul, show p - 1 + 1 = p by omega]
  have hkr : r ≤ (p - 1) * r := Nat.le_mul_of_pos_left r (by omega)
  by_cases hcg : c + (p - 1) * (q - 1) ≤ p * r
  · exact K_zero_of_le hp hq hlt.ne hcg
  have e1 := mul_res_pos (r := r) hr1 hpn
  have e2 := mul_res_pos (r := r) hr1 (by omega : p - 1 < p * q)
  rw [K_tail' hp hq hr hlt hqr (by omega) (by omega), Nat.mul_div_cancel _ hr0,
    sum_range_succ, block_range hp hq hlt h2 le_rfl, Nat.sub_self,
    Wt_of_lt (by omega : 0 < p * r + 1 - c), mul_zero, add_zero,
    show p * r - r = (p - 1) * r by omega,
    Wt_eq_W' hp hq hlt.ne (by omega) (fun hd => by
      rw [Nat.mod_eq_zero_of_dvd hd] at e1; omega) (by omega),
    Wt_eq_W' hp hq hlt.ne (by omega) (fun hd => by
      rw [Nat.mod_eq_zero_of_dvd hd] at e2; omega) (by omega), e1, e2,
    W_p_big hp hq hlt (by omega), W_lt_p hp hq hlt (by omega) (by omega) (by omega),
    if_neg (by omega), sub_self]

/-! ### The chain -/

variable {s t : ℕ}

/-- **The chain.** Let `Φ_pqrst` be flat, `t ≡ ±1 (mod pqrs)`, `r ≡ ±1 (mod pq)`, `g < r`,
`p r < s` and `s ≡ ±(h r + v) (mod pqr)` with `0 < v < r`. Then
`W_{(j-1)r - v}(d) ≤ W_{jr - v}(d)` for `2 ≤ j ≤ p - h` and `1 ≤ d ≤ g`, when the row
`j r - v + 1 - d` lies above `r` and `K(p r, ·)` vanishes there. -/
theorem chain (B : Base p q r s) (ht : t.Prime)
    (ht1 : t % (p * q * r * s) = 1 ∨ t % (p * q * r * s) = p * q * r * s - 1)
    (hflat : ∀ N, |(cyclotomic (p * q * r * s * t) ℤ).coeff N| ≤ 1)
    (hrg : (p - 1) * (q - 1) < r) (hR : r % (p * q) = 1 ∨ r % (p * q) = p * q - 1)
    {h v : ℕ} (hv0 : 0 < v) (hvr : v < r) (hps : p * r < s)
    (hs : s % (p * q * r) = h * r + v ∨ s % (p * q * r) = p * q * r - (h * r + v))
    {j d : ℕ} (hj2 : 2 ≤ j) (hjp : j + h ≤ p) (hd1 : 1 ≤ d) (hdg : d ≤ (p - 1) * (q - 1))
    (hA : j = 2 → d + v ≤ r)
    (hB : j = p → d + v ≤ r → K p q r (p * r) (p * r - v + 1 - d) = 0) :
    Wt p q ((j - 1) * r - v) d ≤ Wt p q (j * r - v) d := by
  have hr0 := B.hr.pos
  have hj1 : (j - 1) * r + r = j * r := by rw [← add_one_mul, show j - 1 + 1 = j by omega]
  have hj1r : r ≤ (j - 1) * r := Nat.le_mul_of_pos_left r (by omega)
  by_cases hc : j * r - v + 1 - d ≤ (j - 1) * r
  · -- the row lies in the block of `(j - 1) r`
    have hj3 : 3 ≤ j := by
      by_contra h3
      have h2 : j = 2 := by omega
      have := hA h2
      subst h2
      omega
    have hj2r : (j - 1 - 1) * r + r = (j - 1) * r := by
      rw [← add_one_mul, show j - 1 - 1 + 1 = j - 1 by omega]
    exact delta_nonneg B ht ht1 hflat hrg hv0 hvr hps hs hj2 hjp hd1 hdg (k := j - 1)
      (by omega) (by omega) (by omega) hc
      (K_mid B.hp B.hq B.hr B.pq B.qr hR (by omega) (by omega) (by omega) hc)
  · rw [not_le] at hc
    have hK : K p q r (j * r) (j * r - v + 1 - d) = 0 := by
      rcases Nat.lt_or_ge j p with hjlt | hjge
      · exact K_mid B.hp B.hq B.hr B.pq B.qr hR hj2 hjlt hc (by omega)
      · have hjp' : j = p := by omega
        subst hjp'
        exact hB rfl (by omega)
    exact delta_nonneg B ht ht1 hflat hrg hv0 hvr hps hs hj2 hjp hd1 hdg (k := j)
      hj2 (by omega) hc (by omega) hK

/-! ### The classes -/

/-- The residue of `v` modulo `pq` lies within `q` of `0` or of `pq`, and exactly one
`j₀ r - v`, `1 ≤ j₀ ≤ p - h - 1`, is a multiple of `p`. -/
lemma chain_setup (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hp3 : 3 ≤ p) (hlt : p < q)
    (hqr : q < r)
    {h v : ℕ} (hv0 : 0 < v) (hvr : v < r)
    (hunit : ∀ i, i ≤ h → ¬ p ∣ v + i * r ∧ ¬ q ∣ v + i * r)
    (hneg : ∀ d, 1 ≤ d → d ≤ (p - 1) * (q - 1) → Wt p q v d ≤ 0) :
    ¬ p ∣ v ∧ (v % (p * q) < q ∨ p * q - q < v % (p * q))
      ∧ ∃ j0, 1 ≤ j0 ∧ j0 + h + 1 ≤ p ∧ p ∣ j0 * r - v := by
  have h2 := hp.two_le
  have hr0 := hr.pos
  have hn := pq_eq hp.pos hq.pos
  have hg2 : 2 * (q - 1) ≤ (p - 1) * (q - 1) := Nat.mul_le_mul_right (q - 1) (by omega)
  have hnpos : 0 < p * q := Nat.mul_pos hp.pos hq.pos
  have hpn : p ∣ p * q := dvd_mul_right p q
  have hqn : q ∣ p * q := dvd_mul_left q p
  have hvm := Nat.div_add_mod v (p * q)
  have hrm := Nat.div_add_mod r (p * q)
  have htri := div_tri (p * q) v r
  have hv0lt := Nat.mod_lt v hnpos
  have hna : p * q * (v / (p * q)) = 0 ∨ p * q ≤ p * q * (v / (p * q)) := by
    rcases Nat.eq_zero_or_pos (v / (p * q)) with h0 | h0
    · left; rw [h0, mul_zero]
    · right; exact Nat.le_mul_of_pos_right _ h0
  have hpr : (p - 1) * r + r = p * r := by rw [← add_one_mul, show p - 1 + 1 = p by omega]
  obtain ⟨hpv, hqv⟩ : ¬ p ∣ v ∧ ¬ q ∣ v := by
    have := hunit 0 (Nat.zero_le h)
    rwa [zero_mul, add_zero] at this
  have hpv0 : ¬ p ∣ v % (p * q) := fun hd => hpv ((Nat.dvd_mod_iff hpn).1 hd)
  have hqv0 : ¬ q ∣ v % (p * q) := fun hd => hqv ((Nat.dvd_mod_iff hqn).1 hd)
  have hnv : ¬ p * q ∣ v := fun hd => hpv (hpn.trans hd)
  have hv0pos : 0 < v % (p * q) :=
    Nat.pos_of_ne_zero fun h0 => hnv (Nat.dvd_of_mod_eq_zero h0)
  have hvj : ∀ j, 1 ≤ j → v < j * r := fun j hj => by
    have : r ≤ j * r := Nat.le_mul_of_pos_left r hj
    omega
  -- the tail vector of `v` has no positive entry, so `v mod pq` is near `0` or `pq`
  have hBC : v % (p * q) < q ∨ p * q - q < v % (p * q) := by
    by_contra hcon
    rw [not_or, not_lt, not_lt] at hcon
    have hq_ne : v % (p * q) ≠ q := fun he => by
      rw [he] at hqv0
      exact hqv0 (dvd_refl q)
    have hq_ne' : v % (p * q) ≠ p * q - q := fun he => by
      rw [he] at hqv0
      exact hqv0 (Nat.dvd_sub hqn (dvd_refl q))
    have hWv : ∀ d, 1 ≤ d → d ≤ (p - 1) * (q - 1) → W p q (v % (p * q)) d ≤ 0 :=
      fun d hd1 hdg => by
        rw [← Wt_eq_W' hp hq hlt.ne hv0 hnv (by omega)]
        exact hneg d hd1 hdg
    rcases gap_or hp hq hlt.ne hv0lt hpv0 hqv0 with hV | hV
    · have h1 := W_large_pos hp hq hlt hv0lt hpv0 hqv0 hV (by omega)
      have hle := Nat.mul_div_le (v % (p * q) - q) p
      have := hWv (1 + p * ((v % (p * q) - q) / p)) (by omega) (by omega)
      rw [h1] at this
      exact absurd this (by norm_num)
    · have hpz : ¬ p ∣ p * q - v % (p * q) := fun hd => hpv0 (by
        have h3 := Nat.dvd_sub hpn hd
        rwa [show p * q - (p * q - v % (p * q)) = v % (p * q) by omega] at h3)
      have hqz : ¬ q ∣ p * q - v % (p * q) := fun hd => hqv0 (by
        have h3 := Nat.dvd_sub hqn hd
        rwa [show p * q - (p * q - v % (p * q)) = v % (p * q) by omega] at h3)
      have h1 := W_large_pos hp hq hlt (by omega : p * q - v % (p * q) < p * q) hpz hqz hV
        (by omega)
      have hle := Nat.mul_div_le (p * q - v % (p * q) - q) p
      have h3 := W_reflect hp hq hlt.ne (z := p * q - v % (p * q))
        (d := 1 + p * ((p * q - v % (p * q) - q) / p)) (by omega) (by omega) (by omega)
      rw [show p * q - (p * q - v % (p * q)) = v % (p * q) by omega, h1] at h3
      have := hWv ((p - 1) * (q - 1) + 1 - (1 + p * ((p * q - v % (p * q) - q) / p)))
        (by omega) (by omega)
      rw [h3] at this
      exact absurd this (by norm_num)
  -- the multiple of `p` among the `j r - v`
  obtain ⟨j0, hj01, hj0h, hpj0⟩ : ∃ j0, 1 ≤ j0 ∧ j0 + h + 1 ≤ p ∧ p ∣ j0 * r - v := by
    have : Fact p.Prime := ⟨hp⟩
    have hpr' : ¬ p ∣ r := fun hd => by
      have := (Nat.prime_dvd_prime_iff_eq hp hr).1 hd
      omega
    have hr' : (r : ZMod p) ≠ 0 := fun h0 => hpr' ((ZMod.natCast_eq_zero_iff _ _).1 h0)
    have hj0p : ((v : ZMod p) * (r : ZMod p)⁻¹).val < p := ZMod.val_lt _
    have hcast : ((((v : ZMod p) * (r : ZMod p)⁻¹).val * r : ℕ) : ZMod p) = ((v : ℕ) : ZMod p) := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hr', mul_one]
    generalize ((v : ZMod p) * (r : ZMod p)⁻¹).val = j0 at hj0p hcast
    have hmod : v ≡ j0 * r [MOD p] := ((ZMod.natCast_eq_natCast_iff _ _ _).1 hcast).symm
    have hj0pos : 1 ≤ j0 := by
      by_contra hc
      have h0 : j0 = 0 := by omega
      rw [h0, zero_mul] at hmod
      exact hpv ((Nat.modEq_zero_iff_dvd).1 hmod)
    have hdvd : p ∣ j0 * r - v := (Nat.modEq_iff_dvd' (hvj j0 hj0pos).le).1 hmod
    refine ⟨j0, hj0pos, ?_, hdvd⟩
    by_contra hc
    obtain ⟨hpi, -⟩ := hunit (p - j0) (by omega)
    apply hpi
    have hle : j0 * r ≤ p * r := Nat.mul_le_mul_right r hj0p.le
    have := hvj j0 hj0pos
    rw [show v + (p - j0) * r = p * r - (j0 * r - v) by rw [Nat.sub_mul]; omega]
    exact Nat.dvd_sub (dvd_mul_right p r) hdvd
  exact ⟨hpv, hBC, j0, hj01, hj0h, hpj0⟩

/-- The classes, `r ≡ 1 (mod pq)`. -/
lemma classes_pos (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hp3 : 3 ≤ p)
    (hlt : p < q) (hqr : q < r) (hrg : (p - 1) * (q - 1) < r)
    (hr1 : r % (p * q) = 1) (hqp : q % p = p - 1) {h v : ℕ} (hv0 : 0 < v) (hvr : v < r)
    (hpv : ¬ p ∣ v) (hBC : v % (p * q) < q ∨ p * q - q < v % (p * q))
    {j0 : ℕ} (hj01 : 1 ≤ j0) (hj0h : j0 + h + 1 ≤ p) (hpj0 : p ∣ j0 * r - v)
    (hchain : ∀ j d, 2 ≤ j → j + h ≤ p → 1 ≤ d → d ≤ (p - 1) * (q - 1) →
      (j = 2 → d + v ≤ r) →
      (j = p → d + v ≤ r → K p q r (p * r) (p * r - v + 1 - d) = 0) →
      Wt p q ((j - 1) * r - v) d ≤ Wt p q (j * r - v) d) :
    p * q ∣ r - v := by
  have h2 := hp.two_le
  have hr0 := hr.pos
  have hn := pq_eq hp.pos hq.pos
  have hg2 : 2 * (q - 1) ≤ (p - 1) * (q - 1) := Nat.mul_le_mul_right (q - 1) (by omega)
  have hnpos : 0 < p * q := Nat.mul_pos hp.pos hq.pos
  have hpn : p ∣ p * q := dvd_mul_right p q
  have hqn : q ∣ p * q := dvd_mul_left q p
  have hq1 := dvd_succ_of_mod h2 hqp
  have hvm := Nat.div_add_mod v (p * q)
  have hrm := Nat.div_add_mod r (p * q)
  have htri := div_tri (p * q) v r
  have hv0lt := Nat.mod_lt v hnpos
  have hna : p * q * (v / (p * q)) = 0 ∨ p * q ≤ p * q * (v / (p * q)) := by
    rcases Nat.eq_zero_or_pos (v / (p * q)) with h0 | h0
    · left; rw [h0, mul_zero]
    · right; exact Nat.le_mul_of_pos_right _ h0
  have hpr : (p - 1) * r + r = p * r := by rw [← add_one_mul, show p - 1 + 1 = p by omega]
  have hnv : ¬ p * q ∣ v := fun hd => hpv (hpn.trans hd)
  have hv0pos : 0 < v % (p * q) :=
    Nat.pos_of_ne_zero fun h0 => hnv (Nat.dvd_of_mod_eq_zero h0)
  have hvj : ∀ j, 1 ≤ j → v < j * r := fun j hj => by
    have : r ≤ j * r := Nat.le_mul_of_pos_left r hj
    omega
  have hpres : p ∣ (j0 * r - v) % (p * q) := (Nat.dvd_mod_iff hpn).2 hpj0
  have hWt : ∀ j ρ d, 1 ≤ j → (j * r - v) % (p * q) = ρ → 0 < ρ →
      d ≤ (p - 1) * (q - 1) + 1 → Wt p q (j * r - v) d = W p q ρ d := by
    intro j ρ d hj hρ hρ0 hd
    have := hvj j hj
    rw [Wt_eq_W' hp hq hlt.ne (by omega) (fun hdvd => by
      rw [Nat.mod_eq_zero_of_dvd hdvd] at hρ; omega) hd, hρ]
  rw [hr1] at hrm
  rcases hBC with hsm | hlg
  · -- `r ≡ 1`, `v mod pq < q`
    rcases Nat.lt_trichotomy j0 (v % (p * q)) with hjv | hjv | hjv
    · -- the multiple of `p` lies below `0`: the chain breaks one step later
      exfalso
      obtain ⟨u, hu⟩ : ∃ u, u + j0 = v % (p * q) := ⟨v % (p * q) - j0, by omega⟩
      have e0 : (j0 * r - v) % (p * q) = p * q - u :=
        res_pos hr1 (hvj j0 hj01).le (by omega) (Or.inr (by omega))
      have hpu : p ∣ u := by
        rw [e0] at hpres
        have h3 := Nat.dvd_sub hpn hpres
        rwa [show p * q - (p * q - u) = u by omega] at h3
      have hpu' : p ≤ u := Nat.le_of_dvd (by omega) hpu
      have e1 : ((j0 + 1) * r - v) % (p * q) = p * q - (u - 1) :=
        res_pos hr1 (hvj (j0 + 1) (by omega)).le (by omega) (Or.inr (by omega))
      have f0 := W_reflect hp hq hlt.ne (z := u) (d := u) (by omega) (by omega) (by omega)
      have f1 := W_reflect hp hq hlt.ne (z := u - 1) (d := u) (by omega) (by omega)
        (by omega)
      have hc := hchain (j0 + 1) ((p - 1) * (q - 1) + 1 - u) (by omega) (by omega)
        (by omega) (by omega) (fun hj => by omega)
        (fun hj hdv => K_zero_of_le hp hq hlt.ne (by omega))
      rw [Nat.add_sub_cancel,
        hWt j0 (p * q - u) ((p - 1) * (q - 1) + 1 - u) hj01 e0 (by omega) (by omega),
        hWt (j0 + 1) (p * q - (u - 1)) ((p - 1) * (q - 1) + 1 - u) (by omega) e1 (by omega)
          (by omega), f0, f1, W_mul_self hp hq hlt (by omega) hpu (by omega),
        W_pred_self hp hq hlt (by omega) hpu (by omega)] at hc
      exact absurd hc (by norm_num)
    · -- the multiple of `p` is a multiple of `pq`
      have e0 : (j0 * r - v) % (p * q) = 0 :=
        res_pos hr1 (hvj j0 hj01).le hnpos (Or.inl (by omega))
      have hdvd := Nat.dvd_of_mod_eq_zero e0
      by_cases hj1 : j0 = 1
      · rw [hj1, one_mul] at hdvd
        exact hdvd
      · exfalso
        have e1 : ((j0 - 1) * r - v) % (p * q) = p * q - 1 :=
          res_pos hr1 (hvj (j0 - 1) (by omega)).le (by omega) (Or.inr (by omega))
        have f := W_reflect hp hq hlt.ne (z := 1) (d := (p - 1) * (q - 1)) (by omega)
          (by omega) (by omega)
        rw [Nat.add_sub_cancel_left] at f
        have hc := hchain j0 1 (by omega) (by omega) le_rfl (by omega) (fun _ => by omega)
          (fun hj _ => absurd hj (by omega))
        have := hvj j0 hj01
        rw [hWt (j0 - 1) (p * q - 1) 1 (by omega) e1 (by omega) (by omega), f,
          W_lt_p hp hq hlt Nat.one_pos (by omega) (by omega), if_neg (by omega),
          Wt_dvd hp hq hlt.ne (by omega) hdvd le_rfl (by omega)] at hc
        exact absurd hc (by norm_num)
    · -- the multiple of `p` would lie in `(0, p)`
      exfalso
      have e0 : (j0 * r - v) % (p * q) = j0 - v % (p * q) :=
        res_pos hr1 (hvj j0 hj01).le (by omega) (Or.inl (by omega))
      rw [e0] at hpres
      have := Nat.le_of_dvd (by omega) hpres
      omega
  · -- `r ≡ 1`, `v mod pq > pq - q`
    exfalso
    have hres : ∀ j, 1 ≤ j → j ≤ p →
        (j * r - v) % (p * q) = j + (p * q - v % (p * q)) :=
      fun j hj1 hjp => res_pos hr1 (hvj j hj1).le (by omega) (Or.inr (by omega))
    obtain ⟨u, hu⟩ : ∃ u, u = j0 + (p * q - v % (p * q)) := ⟨_, rfl⟩
    have e0 := hres j0 hj01 (by omega)
    rw [← hu] at e0
    have e1 := hres (j0 + 1) (by omega) (by omega)
    rw [show j0 + 1 + (p * q - v % (p * q)) = u + 1 by omega] at e1
    have hpu : p ∣ u := by rwa [e0] at hpres
    have hpu' : p ≤ u := Nat.le_of_dvd (by omega) hpu
    have hc := hchain (j0 + 1) u (by omega) (by omega) (by omega) (by omega)
      (fun hj => by omega)
      (fun hj hd => K_top_pos hp hq hr hlt hqr hr1 (by omega) (by omega))
    rw [Nat.add_sub_cancel, hWt j0 u u hj01 e0 (by omega) (by omega),
      hWt (j0 + 1) (u + 1) u (by omega) e1 (by omega) (by omega)] at hc
    rcases mult_cases h2 hqp hpu (by omega) with huq | huq
    · have hne : u + 1 ≠ q := fun he => by
        have h3 := Nat.dvd_sub hq1 hpu
        rw [show q + 1 - u = 2 by omega] at h3
        have := Nat.le_of_dvd (by omega) h3
        omega
      rw [W_mul_self hp hq hlt (by omega) hpu huq,
        W_succ_self hp hq hlt hpu (by omega)] at hc
      exact absurd hc (by norm_num)
    · rw [huq, W_top_self hp hq hlt hq1, W_top_succ hp hq hlt hp3 hq1] at hc
      exact absurd hc (by norm_num)

/-- The classes, `r ≡ -1 (mod pq)`. -/
lemma classes_neg (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hp3 : 3 ≤ p)
    (hlt : p < q) (hqr : q < r) (hrg : (p - 1) * (q - 1) < r)
    (hr1 : r % (p * q) = p * q - 1) (hqp : q % p = p - 1) {h v : ℕ} (hv0 : 0 < v)
    (hvr : v < r)
    (hpv : ¬ p ∣ v) (hBC : v % (p * q) < q ∨ p * q - q < v % (p * q))
    {j0 : ℕ} (hj01 : 1 ≤ j0) (hj0h : j0 + h + 1 ≤ p) (hpj0 : p ∣ j0 * r - v)
    (hchain : ∀ j d, 2 ≤ j → j + h ≤ p → 1 ≤ d → d ≤ (p - 1) * (q - 1) →
      (j = 2 → d + v ≤ r) →
      (j = p → d + v ≤ r → K p q r (p * r) (p * r - v + 1 - d) = 0) →
      Wt p q ((j - 1) * r - v) d ≤ Wt p q (j * r - v) d) :
    p * q ∣ r - v ∨ v = r - 1 ∨ (h = 0 ∧ v < q ∧ v % p = 1) := by
  have h2 := hp.two_le
  have hr0 := hr.pos
  have hn := pq_eq hp.pos hq.pos
  have hg2 : 2 * (q - 1) ≤ (p - 1) * (q - 1) := Nat.mul_le_mul_right (q - 1) (by omega)
  have hnpos : 0 < p * q := Nat.mul_pos hp.pos hq.pos
  have hpn : p ∣ p * q := dvd_mul_right p q
  have hqn : q ∣ p * q := dvd_mul_left q p
  have hq1 := dvd_succ_of_mod h2 hqp
  have hvm := Nat.div_add_mod v (p * q)
  have hrm := Nat.div_add_mod r (p * q)
  have htri := div_tri (p * q) v r
  have hv0lt := Nat.mod_lt v hnpos
  have hna : p * q * (v / (p * q)) = 0 ∨ p * q ≤ p * q * (v / (p * q)) := by
    rcases Nat.eq_zero_or_pos (v / (p * q)) with h0 | h0
    · left; rw [h0, mul_zero]
    · right; exact Nat.le_mul_of_pos_right _ h0
  have hpr : (p - 1) * r + r = p * r := by rw [← add_one_mul, show p - 1 + 1 = p by omega]
  have hnv : ¬ p * q ∣ v := fun hd => hpv (hpn.trans hd)
  have hv0pos : 0 < v % (p * q) :=
    Nat.pos_of_ne_zero fun h0 => hnv (Nat.dvd_of_mod_eq_zero h0)
  have hvj : ∀ j, 1 ≤ j → v < j * r := fun j hj => by
    have : r ≤ j * r := Nat.le_mul_of_pos_left r hj
    omega
  have hpres : p ∣ (j0 * r - v) % (p * q) := (Nat.dvd_mod_iff hpn).2 hpj0
  have hWt : ∀ j ρ d, 1 ≤ j → (j * r - v) % (p * q) = ρ → 0 < ρ →
      d ≤ (p - 1) * (q - 1) + 1 → Wt p q (j * r - v) d = W p q ρ d := by
    intro j ρ d hj hρ hρ0 hd
    have := hvj j hj
    rw [Wt_eq_W' hp hq hlt.ne (by omega) (fun hdvd => by
      rw [Nat.mod_eq_zero_of_dvd hdvd] at hρ; omega) hd, hρ]
  rw [hr1] at hrm
  rcases hBC with hsm | hlg
  · -- `r ≡ -1`, `v mod pq < q`
    have hres : ∀ j, 1 ≤ j → j ≤ p →
        (j * r - v) % (p * q) = p * q - j - v % (p * q) :=
      fun j hj1 hjp => res_neg hnpos hr1 (hvj j hj1).le (by omega) (Or.inl (by omega))
    obtain ⟨u, hu⟩ : ∃ u, u = j0 + v % (p * q) := ⟨_, rfl⟩
    have e0 := hres j0 hj01 (by omega)
    rw [show p * q - j0 - v % (p * q) = p * q - u by omega] at e0
    have e1 := hres (j0 + 1) (by omega) (by omega)
    rw [show p * q - (j0 + 1) - v % (p * q) = p * q - (u + 1) by omega] at e1
    have hpu : p ∣ u := by
      rw [e0] at hpres
      have h3 := Nat.dvd_sub hpn hpres
      rwa [show p * q - (p * q - u) = u by omega] at h3
    have hpu' : p ≤ u := Nat.le_of_dvd (by omega) hpu
    by_cases hC : h = 0 ∧ j0 + 1 = p ∧ v < q
    · -- the entry that breaks the chain lies where `K(p r, ·)` does not vanish
      right; right
      obtain ⟨hh0, hjp, hvq⟩ := hC
      have hvv : v % (p * q) = v := Nat.mod_eq_of_lt (by omega)
      have h3 := Nat.dvd_sub hpu (dvd_refl p)
      rw [show u - p = v - 1 by omega] at h3
      obtain ⟨k, hk⟩ := h3
      refine ⟨hh0, hvq, ?_⟩
      rw [show v = 1 + p * k by omega, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by omega)]
    · exfalso
      have f0 := W_reflect hp hq hlt.ne (z := u) (d := u) (by omega) (by omega) (by omega)
      have f1 := W_reflect hp hq hlt.ne (z := u + 1) (d := u) (by omega) (by omega)
        (by omega)
      have hc := hchain (j0 + 1) ((p - 1) * (q - 1) + 1 - u) (by omega) (by omega)
        (by omega) (by omega) (fun hj => by omega)
        (fun hj hdv => K_zero_of_le hp hq hlt.ne (by omega))
      rw [Nat.add_sub_cancel,
        hWt j0 (p * q - u) ((p - 1) * (q - 1) + 1 - u) hj01 e0 (by omega) (by omega),
        hWt (j0 + 1) (p * q - (u + 1)) ((p - 1) * (q - 1) + 1 - u) (by omega) e1 (by omega)
          (by omega), f0, f1] at hc
      rcases mult_cases h2 hqp hpu (by omega) with huq | huq
      · have hne : u + 1 ≠ q := fun he => by
          have h3 := Nat.dvd_sub hq1 hpu
          rw [show q + 1 - u = 2 by omega] at h3
          have := Nat.le_of_dvd (by omega) h3
          omega
        rw [W_mul_self hp hq hlt (by omega) hpu huq,
          W_succ_self hp hq hlt hpu (by omega)] at hc
        exact absurd hc (by norm_num)
      · rw [huq, W_top_self hp hq hlt hq1, W_top_succ hp hq hlt hp3 hq1] at hc
        exact absurd hc (by norm_num)
  · -- `r ≡ -1`, `v mod pq > pq - q`
    rcases Nat.lt_trichotomy (j0 + v % (p * q)) (p * q) with hjv | hjv | hjv
    · exfalso
      obtain ⟨u, hu⟩ : ∃ u, u + j0 + v % (p * q) = p * q :=
        ⟨p * q - j0 - v % (p * q), by omega⟩
      have e0 : (j0 * r - v) % (p * q) = u :=
        res_neg hnpos hr1 (hvj j0 hj01).le (by omega) (Or.inl (by omega))
      have hpu : p ∣ u := by rwa [e0] at hpres
      have hpu' : p ≤ u := Nat.le_of_dvd (by omega) hpu
      have e1 : ((j0 + 1) * r - v) % (p * q) = u - 1 :=
        res_neg hnpos hr1 (hvj (j0 + 1) (by omega)).le (by omega) (Or.inl (by omega))
      have hc := hchain (j0 + 1) u (by omega) (by omega) (by omega) (by omega)
        (fun hj => by omega) (fun hj hdv => K_zero_of_le hp hq hlt.ne (by omega))
      rw [Nat.add_sub_cancel, hWt j0 u u hj01 e0 (by omega) (by omega),
        hWt (j0 + 1) (u - 1) u (by omega) e1 (by omega) (by omega),
        W_mul_self hp hq hlt (by omega) hpu (by omega),
        W_pred_self hp hq hlt (by omega) hpu (by omega)] at hc
      exact absurd hc (by norm_num)
    · have e0 : (j0 * r - v) % (p * q) = 0 :=
        res_neg hnpos hr1 (hvj j0 hj01).le hnpos (Or.inl (by omega))
      have hdvd := Nat.dvd_of_mod_eq_zero e0
      by_cases hj1 : j0 = 1
      · left
        rw [hj1, one_mul] at hdvd
        exact hdvd
      · by_cases hv1 : v + 1 = r
        · right; left
          omega
        · exfalso
          have e1 : ((j0 - 1) * r - v) % (p * q) = 1 :=
            res_neg hnpos hr1 (hvj (j0 - 1) (by omega)).le (by omega) (Or.inl (by omega))
          have hc := hchain j0 2 (by omega) (by omega) (by omega) (by omega)
            (fun _ => by omega) (fun hj _ => absurd hj (by omega))
          have := hvj j0 hj01
          rw [hWt (j0 - 1) 1 2 (by omega) e1 Nat.one_pos (by omega),
            W_lt_p hp hq hlt Nat.one_pos (by omega) (by omega), if_neg (by omega),
            Wt_dvd hp hq hlt.ne (by omega) hdvd (by omega) (by omega)] at hc
          exact absurd hc (by norm_num)
    · exfalso
      have e0 : (j0 * r - v) % (p * q) = 2 * (p * q) - j0 - v % (p * q) :=
        res_neg hnpos hr1 (hvj j0 hj01).le (by omega) (Or.inr (by omega))
      rw [e0] at hpres
      have h3 := Nat.dvd_sub hpn hpres
      rw [show p * q - (2 * (p * q) - j0 - v % (p * q)) = j0 + v % (p * q) - p * q by
        omega] at h3
      have := Nat.le_of_dvd (by omega) h3
      omega

/-- **The classes that a chain allows.** Let `r ≡ ±1 (mod pq)`, `q ≡ -1 (mod p)`, `g < r`,
`0 < v < r`, `h ≤ p - 2`, every `v + i r`, `i ≤ h`, prime to `pq`, `W_v ≤ 0`, and let the chain
`W_{(j-1)r - v}(d) ≤ W_{jr - v}(d)` hold where `chain` gives it. Then `pq ∣ r - v`, or `r ≡ -1`
and `v = r - 1`, or `r ≡ -1`, `h = 0`, `v < q` and `v ≡ 1 (mod p)`. -/
theorem classes_of_chain (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hp3 : 3 ≤ p)
    (hlt : p < q) (hqr : q < r) (hrg : (p - 1) * (q - 1) < r)
    (hR : r % (p * q) = 1 ∨ r % (p * q) = p * q - 1) (hqp : q % p = p - 1)
    {h v : ℕ} (hv0 : 0 < v) (hvr : v < r)
    (hunit : ∀ i, i ≤ h → ¬ p ∣ v + i * r ∧ ¬ q ∣ v + i * r)
    (hneg : ∀ d, 1 ≤ d → d ≤ (p - 1) * (q - 1) → Wt p q v d ≤ 0)
    (hchain : ∀ j d, 2 ≤ j → j + h ≤ p → 1 ≤ d → d ≤ (p - 1) * (q - 1) →
      (j = 2 → d + v ≤ r) →
      (j = p → d + v ≤ r → K p q r (p * r) (p * r - v + 1 - d) = 0) →
      Wt p q ((j - 1) * r - v) d ≤ Wt p q (j * r - v) d) :
    p * q ∣ r - v ∨ (r % (p * q) = p * q - 1 ∧ v = r - 1)
      ∨ (r % (p * q) = p * q - 1 ∧ h = 0 ∧ v < q ∧ v % p = 1) := by
  obtain ⟨hpv, hBC, j0, hj01, hj0h, hpj0⟩ := chain_setup hp hq hr hp3 hlt hqr hv0 hvr hunit hneg
  rcases hR with hr1 | hr1
  · exact Or.inl (classes_pos hp hq hr hp3 hlt hqr hrg hr1 hqp hv0 hvr hpv hBC hj01 hj0h hpj0
      hchain)
  · rcases classes_neg hp hq hr hp3 hlt hqr hrg hr1 hqp hv0 hvr hpv hBC hj01 hj0h hpj0
      hchain with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl ⟨hr1, h1⟩)
    · exact Or.inr (Or.inr ⟨hr1, h1⟩)

/-! ### Five primes -/

/-- **The classes near a multiple of `pqr`.** Let `3 ≤ p < q < r < s` be primes, `p r < s`,
`r ≡ ±1 (mod pq)`, `q ≡ -1 (mod p)`, and `s ≡ ±(h r + v) (mod pqr)` with `h ≤ p - 2` and
`0 < v < r`. If `Φ_pqrst` is flat for a prime `t ≡ ±1 (mod pqrs)`, then `pq ∣ r - v`, or
`r ≡ -1 (mod pq)` and `v = r - 1`, or `r ≡ -1 (mod pq)`, `h = 0`, `v < q` and
`v ≡ 1 (mod p)`. -/
theorem classes_of_flat (B : Base p q r s) (ht : t.Prime)
    (ht1 : t % (p * q * r * s) = 1 ∨ t % (p * q * r * s) = p * q * r * s - 1)
    (hflat : ∀ N, |(cyclotomic (p * q * r * s * t) ℤ).coeff N| ≤ 1)
    (hR : r % (p * q) = 1 ∨ r % (p * q) = p * q - 1) (hqp : q % p = p - 1)
    (hps : p * r < s) {h v : ℕ} (hv0 : 0 < v) (hvr : v < r) (hh : h + 2 ≤ p)
    (hs : s % (p * q * r) = h * r + v ∨ s % (p * q * r) = p * q * r - (h * r + v)) :
    p * q ∣ r - v ∨ (r % (p * q) = p * q - 1 ∧ v = r - 1)
      ∨ (r % (p * q) = p * q - 1 ∧ h = 0 ∧ v < q ∧ v % p = 1) := by
  have hp := B.hp
  have hq := B.hq
  have hr := B.hr
  have hlt := B.pq
  have hqr := B.qr
  have hrs := B.rs
  have hp3 := B.p3
  have hm := B.m'_ge
  have hr0 := hr.pos
  have hrH := r_gt_of_flat B ht ht1 hflat
  have hg := g_add p hq.pos
  have hrg : (p - 1) * (q - 1) < r := by omega
  have hpm : p ∣ p * q * r := ⟨q * r, mul_assoc p q r⟩
  have hqm : q ∣ p * q * r := ⟨p * r, by ring⟩
  have hrm : r ∣ p * q * r := Dvd.intro_left (p * q) rfl
  have hhr : h * r + r ≤ (p - 1) * r := by
    have := Nat.mul_le_mul_right r (by omega : h + 1 ≤ p - 1)
    rwa [add_one_mul] at this
  have hpr : (p - 1) * r + r = p * r := by rw [← add_one_mul, show p - 1 + 1 = p by omega]
  have hprm : p * r < p * q * r := by
    have h1 : p * 1 < p * q := Nat.mul_lt_mul_of_pos_left hq.one_lt hp.pos
    rw [mul_one] at h1
    exact Nat.mul_lt_mul_of_pos_right h1 hr0
  have hw : h * r + v < p * r := by omega
  have hps' : ¬ p ∣ s % (p * q * r) := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq hp B.hs).1 ((Nat.dvd_mod_iff hpm).1 hd); omega
  have hqs' : ¬ q ∣ s % (p * q * r) := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq hq B.hs).1 ((Nat.dvd_mod_iff hqm).1 hd); omega
  have hrs' : ¬ r ∣ s % (p * q * r) := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq hr B.hs).1 ((Nat.dvd_mod_iff hrm).1 hd); omega
  have hzm : s % (p * q * r) < p * q * r := Nat.mod_lt _ (by omega)
  -- the column of `h r + v` has no negative entry
  have hcol : ∀ c, 0 < c → c ≤ h * r + v → 0 ≤ ∑ n ∈ range c,
      (cyclotomic (p * q * r) ℤ).coeff n * (psi (p * q * r)).coeff (h * r + v - n) := by
    have hR0 := column_of_flat B ht ht1 hflat
    rcases hs with hs | hs
    · rwa [hs] at hR0
    · have := column_reflect hm (z := s % (p * q * r)) (by omega) hzm hR0
      rwa [hs, show p * q * r - (p * q * r - (h * r + v)) = h * r + v by omega] at this
  have hdvd : ∀ {x : ℕ}, x ∣ p * q * r → x ∣ h * r + v → x ∣ s % (p * q * r) := by
    intro x hxm hd
    rcases hs with hs | hs
    · rw [hs]; exact hd
    · rw [hs]; exact Nat.dvd_sub hxm hd
  have hpw : ¬ p ∣ h * r + v := fun hd => hps' (hdvd hpm hd)
  have hqw : ¬ q ∣ h * r + v := fun hd => hqs' (hdvd hqm hd)
  have hrw : ¬ r ∣ h * r + v := fun hd => hrs' (hdvd hrm hd)
  obtain ⟨-, hun⟩ := units_of_column hp hq hr hlt hqr hrg hw hpw hqw hrw hcol
  have hunit : ∀ i, i ≤ h → ¬ p ∣ v + i * r ∧ ¬ q ∣ v + i * r := fun i hi => by
    have hle : i * r ≤ h * r := Nat.mul_le_mul_right r hi
    have := hun (h - i) (by rw [Nat.sub_mul]; omega)
    rwa [show h * r + v - (h - i) * r = v + i * r by rw [Nat.sub_mul]; omega] at this
  have hneg : ∀ d, 1 ≤ d → d ≤ (p - 1) * (q - 1) → Wt p q v d ≤ 0 := fun d hd1 hdg => by
    rcases Nat.lt_or_ge v d with hvd | hvd
    · rw [Wt_of_lt hvd]
    · have h1 := hcol (v + 1 - d) (by omega) (by omega)
      rw [R_eq_all hp hq hr hlt hqr hrg (z := h * r + v) (α0 := h) (x := v) (d := d) hrw
          (by omega) hd1 hdg hvd, psi_pq_coeff hp hq hlt.ne, if_neg (by omega),
        if_pos (by omega), Nat.div_eq_of_lt hvr, zero_add, sum_range_one, b_zero hp hq,
        zero_mul, Nat.sub_zero, one_mul] at h1
      linarith
  exact classes_of_chain hp hq hr hp3 hlt hqr hrg hR hqp hv0 hvr hunit hneg
    (fun j d hj2 hjp hd1 hdg hA hB =>
      chain B ht ht1 hflat hrg hR hv0 hvr hps hs hj2 hjp hd1 hdg hA hB)

/-- **Five primes, `t ≡ ±1 (mod pqrs)`: what a flat `Φ_pqrst` forces.** Then `r ≡ ±1 (mod pq)`,
`q ≡ -1 (mod p)`, and `s ≡ ±(h r + v) (mod pqr)` with `h ≤ p - 2`, `0 < v < r` in one of three
families: `pq ∣ r - v`; or `r ≡ -1` and `v = r - 1`; or `r ≡ -1`, `h = 0`, `v < q` and
`v ≡ 1 (mod p)`. -/
theorem of_flat_five_last (B : Base p q r s) (ht : t.Prime)
    (ht1 : t % (p * q * r * s) = 1 ∨ t % (p * q * r * s) = p * q * r * s - 1)
    (hflat : ∀ N, |(cyclotomic (p * q * r * s * t) ℤ).coeff N| ≤ 1) :
    (r % (p * q) = 1 ∨ r % (p * q) = p * q - 1) ∧ q % p = p - 1
      ∧ ∃ h v, h + 2 ≤ p ∧ 0 < v ∧ v < r
        ∧ (s % (p * q * r) = h * r + v ∨ s % (p * q * r) = p * q * r - (h * r + v))
        ∧ (p * q ∣ r - v ∨ (r % (p * q) = p * q - 1 ∧ v = r - 1)
          ∨ (r % (p * q) = p * q - 1 ∧ h = 0 ∧ v < q ∧ v % p = 1)) := by
  obtain ⟨hs1, hnear, hR, hqp⟩ := of_flat_five_near B ht ht1 hflat
  have hp := B.hp
  have hq := B.hq
  have hr := B.hr
  have hp3 := B.p3
  have hrs := B.rs
  have hm := B.m'_ge
  have hr0 := hr.pos
  have hrm : r ∣ p * q * r := Dvd.intro_left (p * q) rfl
  have hrs' : ¬ r ∣ s % (p * q * r) := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq hr B.hs).1 ((Nat.dvd_mod_iff hrm).1 hd); omega
  have hzm : s % (p * q * r) < p * q * r := Nat.mod_lt _ (by omega)
  have hpr : (p - 1) * r + r = p * r := by rw [← add_one_mul, show p - 1 + 1 = p by omega]
  have h2p : p + (p - 1) ≤ p * q := by
    have := Nat.mul_le_mul_left p hq.two_le
    omega
  have hbig : (p + (p - 1)) * r ≤ p * q * r := Nat.mul_le_mul_right r h2p
  rw [add_mul] at hbig
  have hps : p * r < s := by omega
  refine ⟨hR, hqp, ?_⟩
  -- the distance `w` from `s` to the multiples of `pqr`, written as `h r + v`
  have key : ∀ w, w < (p - 1) * r → ¬ r ∣ w →
      (s % (p * q * r) = w ∨ s % (p * q * r) = p * q * r - w) →
      ∃ h v, h + 2 ≤ p ∧ 0 < v ∧ v < r
        ∧ (s % (p * q * r) = h * r + v ∨ s % (p * q * r) = p * q * r - (h * r + v))
        ∧ (p * q ∣ r - v ∨ (r % (p * q) = p * q - 1 ∧ v = r - 1)
          ∨ (r % (p * q) = p * q - 1 ∧ h = 0 ∧ v < q ∧ v % p = 1)) := by
    intro w hw hrw hsw
    have hdm : w / r * r + w % r = w := by rw [mul_comm]; exact Nat.div_add_mod w r
    have hv0 : 0 < w % r := Nat.pos_of_ne_zero fun h0 => hrw (Nat.dvd_of_mod_eq_zero h0)
    have hvr : w % r < r := Nat.mod_lt _ hr0
    have hh : w / r + 2 ≤ p := by
      have : w / r < p - 1 := Nat.div_lt_of_lt_mul (by rwa [mul_comm] at hw)
      omega
    have hs' : s % (p * q * r) = w / r * r + w % r
        ∨ s % (p * q * r) = p * q * r - (w / r * r + w % r) := by rwa [hdm]
    exact ⟨w / r, w % r, hh, hv0, hvr, hs',
      classes_of_flat B ht ht1 hflat hR hqp hps hv0 hvr hh hs'⟩
  rcases hnear with hlow | hhigh
  · exact key _ hlow hrs' (Or.inl rfl)
  · refine key (p * q * r - s % (p * q * r)) (by omega) (fun hd => hrs' ?_) (Or.inr (by omega))
    have h3 := Nat.dvd_sub hrm hd
    rwa [show p * q * r - (p * q * r - s % (p * q * r)) = s % (p * q * r) by omega] at h3

/-- **Coverage of the family `t ≡ ±1 (mod pqrs)`.** For all primes `3 ≤ p < q < r < s` and
every prime `t ≡ ±1 (mod pqrs)`: either `Φ_pqrst` has a coefficient of absolute value at
least `2`, or `r ≡ ±1 (mod pq)`, `q ≡ -1 (mod p)` and `s` lies in one of the three families of
classes modulo `pqr` of `of_flat_five_last`. There is no other case. -/
theorem covered_last (B : Base p q r s) (ht : t.Prime)
    (ht1 : t % (p * q * r * s) = 1 ∨ t % (p * q * r * s) = p * q * r * s - 1) :
    (∃ N, 2 ≤ |(cyclotomic (p * q * r * s * t) ℤ).coeff N|)
      ∨ ((r % (p * q) = 1 ∨ r % (p * q) = p * q - 1) ∧ q % p = p - 1
        ∧ ∃ h v, h + 2 ≤ p ∧ 0 < v ∧ v < r
          ∧ (s % (p * q * r) = h * r + v ∨ s % (p * q * r) = p * q * r - (h * r + v))
          ∧ (p * q ∣ r - v ∨ (r % (p * q) = p * q - 1 ∧ v = r - 1)
            ∨ (r % (p * q) = p * q - 1 ∧ h = 0 ∧ v < q ∧ v % p = 1))) := by
  by_cases h : ∃ N, 2 ≤ |(cyclotomic (p * q * r * s * t) ℤ).coeff N|
  · exact Or.inl h
  · push Not at h
    exact Or.inr (of_flat_five_last B ht ht1 (fun N => by have := h N; omega))

end Quinary.Column
