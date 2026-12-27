import Math.NumberTheory.Cyclotomic.Quinary.InverseSample

/-!
# Variable inverse steps, the class `q ≡ -1 (mod p)`

For primes `p < q < r < s` with `q ≡ -1 (mod p)`, any step `2 ≤ d ≤ p - 2` with `d q < r` and
`d · deg ψ_pqrs < pqrs`, and any prime `t` with `d t ≡ ±1 (mod pqrs)`, the polynomial
`Φ_pqrst` is not flat (`not_flat_inv_minus`).

This is the class `q = Hp - 1` of row I in `notes/quinary-inverses/variable.tex` (a note by a
model of OpenAI). The witness is one formula for both of the note's cases M1 and M2: row
`k = (d-1)q + l p`, offset one, where the sampled sum adds `p - 1` values of `Φ_pq`, none
negative and two of them `1` (`window_two`). The second `1` comes from a step `g < d` with
`|[g p⁻¹]_d - g H| < H` (`exists_step`), found by a pigeonhole on the multiples of `q p⁻¹`
modulo `d`.
-/

open Polynomial Finset

namespace Quinary

namespace InvVar

open InvSample

/-! ### The pigeonhole on residues modulo `d` -/

lemma mod_cancel {d a b x : ℕ} (ha : a < d) (hb : b < d) (h : (a + x) % d = (b + x) % d) :
    a = b := by
  have := Nat.ModEq.add_right_cancel' x h
  unfold Nat.ModEq at this
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

lemma res_split {d H h v : ℕ} (hhv : (h + v) % d = H % d) (g : ℕ) :
    ((g * h) % d + (g * v) % d) % d = (g * H) % d := by
  rw [← Nat.add_mod, ← mul_add, Nat.mul_mod, hhv, ← Nat.mul_mod]

lemma res_ne_zero {d v g : ℕ} (hv : Nat.Coprime v d) (hg1 : 1 ≤ g) (hgd : g < d) :
    (g * v) % d ≠ 0 := by
  intro h
  have h1 : d ∣ g * v := Nat.dvd_of_mod_eq_zero h
  have h2 : d ∣ g := (Nat.Coprime.symm hv).dvd_of_dvd_mul_right h1
  exact absurd (Nat.le_of_dvd (by omega) h2) (by omega)

/-- The value `[g h]_d` when `g H - x` lies in `[0, d)`, where `x = [g v]_d`. -/
lemma m_eq_sub {d H h v g : ℕ} (hd : 0 < d) (hhv : (h + v) % d = H % d)
    (hx : (g * v) % d ≤ g * H) (hlt : g * H - (g * v) % d < d) :
    (g * h) % d = g * H - (g * v) % d := by
  apply mod_cancel (x := (g * v) % d) (Nat.mod_lt _ hd) hlt
  rw [res_split hhv, Nat.sub_add_cancel hx]

/-- The value `[g h]_d` when `g H + d - x` lies in `[0, d)`. -/
lemma m_eq_add {d H h v g : ℕ} (hd : 0 < d) (hhv : (h + v) % d = H % d)
    (hx : g * H < (g * v) % d) :
    (g * h) % d = g * H + d - (g * v) % d := by
  have hxd := Nat.mod_lt (g * v) hd
  apply mod_cancel (x := (g * v) % d) (Nat.mod_lt _ hd) (by omega)
  rw [res_split hhv, show g * H + d - (g * v) % d + (g * v) % d = g * H + d by omega,
    Nat.add_mod_right]

/-- **A step close to its multiple of `H`.** If `h` is a unit modulo `d`, `2 ≤ H`, and
`h + v ≡ H (mod d)` with `v` a unit too, then some `1 ≤ g < d` has `|[g h]_d - g H| < H`. -/
theorem exists_step {d H h v : ℕ} (hd : 2 ≤ d) (hH : 2 ≤ H) (hh : Nat.Coprime h d)
    (hv : Nat.Coprime v d) (hhv : (h + v) % d = H % d) :
    ∃ g, 1 ≤ g ∧ g < d ∧ g * H < (g * h) % d + H ∧ (g * h) % d < g * H + H := by
  have hd0 : 0 < d := by omega
  by_cases hHd : d ≤ H
  · -- one step: `[h]_d` lies in `(0, d)`
    refine ⟨1, le_rfl, by omega, ?_, ?_⟩
    · have : (1 * h) % d ≠ 0 := res_ne_zero hh le_rfl (by omega)
      omega
    · have := Nat.mod_lt (1 * h) hd0
      omega
  push Not at hHd
  have hH0 : 0 < H := by omega
  have hB1 : 1 ≤ d / H := Nat.div_pos hHd.le hH0
  have hdm : d / H * H + d % H = d := Nat.div_add_mod' d H
  generalize d / H = B at hB1 hdm
  have hmH := Nat.mod_lt d hH0
  have hBH : B * H ≤ d := by omega
  have hdB : d < B * H + H := by omega
  have hBd : B < d := by
    have : B * 2 ≤ B * H := Nat.mul_le_mul_left B hH
    omega
  set x : ℕ → ℕ := fun g => (g * v) % d with hx
  have hxd : ∀ g, x g < d := fun g => Nat.mod_lt _ hd0
  by_contra hcon
  -- (A) no small residue among the first `B` multiples
  have hA : ∀ g, 1 ≤ g → g ≤ B → H ≤ x g := by
    intro g hg1 hgB
    by_contra hlt
    push Not at hlt
    have h1 : H ≤ g * H := by nlinarith
    have h2 : g * H ≤ B * H := Nat.mul_le_mul_right H hgB
    simp only [hx] at hlt
    have e1 : (g * v) % d ≤ g * H := by omega
    have hx0 : (g * v) % d ≠ 0 := res_ne_zero hv hg1 (by omega)
    have e2 : g * H - (g * v) % d < d := by omega
    have hm := m_eq_sub hd0 hhv e1 e2
    exact hcon ⟨g, hg1, by omega, by rw [hm]; omega, by rw [hm]; omega⟩
  -- (B) no large residue among the first `B - 1` multiples
  have hB' : ∀ g, 1 ≤ g → g + 1 ≤ B → x g + H ≤ d := by
    intro g hg1 hgB
    by_contra hlt
    push Not at hlt
    have h2 : (g + 1) * H ≤ B * H := Nat.mul_le_mul_right H hgB
    rw [add_mul, one_mul] at h2
    simp only [hx] at hlt
    have hm := m_eq_add (g := g) hd0 hhv (by omega)
    have := hxd g
    simp only [hx] at this
    exact hcon ⟨g, hg1, by omega, by rw [hm]; omega, by rw [hm]; omega⟩
  -- (C) all of them lie in `[H, B H)`
  have hlt : ∀ g, 1 ≤ g → g ≤ B → x g < B * H := by
    intro g hg1 hgB
    rcases Nat.lt_or_ge g B with hg | hg
    · have := hB' g hg1 (by omega)
      omega
    · have hgB' : g = B := by omega
      subst hgB'
      by_contra hge
      push Not at hge
      by_cases hsm : x g + H ≤ d
      · omega
      · rcases Nat.lt_or_ge (g * H) (x g) with hgt | hle
        · simp only [hx] at hgt
          have hm := m_eq_add (g := g) hd0 hhv hgt
          have := hxd g
          simp only [hx] at this hsm
          exact hcon ⟨g, hg1, by omega, by rw [hm]; omega, by rw [hm]; omega⟩
        · have heq : x g = g * H := by omega
          have hz : (g * h) % d = 0 := by
            apply mod_cancel (x := x g) (Nat.mod_lt _ hd0) hd0
            rw [zero_add, heq, show (g * h) % d + g * H = (g * h) % d + (g * v) % d by
              rw [← heq]]
            exact res_split hhv g
          exact res_ne_zero hh hg1 hBd hz
  -- pigeonhole on the boxes `[H + iH, H + (i+1)H)`
  have hmaps : Set.MapsTo (fun g => (x g - H) / H) (Icc 1 B : Finset ℕ) (range (B - 1)) := by
    intro g hg
    rw [coe_Icc, Set.mem_Icc] at hg
    rw [coe_range, Set.mem_Iio]
    have h1 := hA g hg.1 hg.2
    have h2 := hlt g hg.1 hg.2
    show (x g - H) / H < B - 1
    rw [Nat.div_lt_iff_lt_mul hH0, Nat.sub_mul, one_mul]
    omega
  have hc : (range (B - 1)).card < (Icc 1 B).card := by
    rw [card_range, Nat.card_Icc]; omega
  obtain ⟨g1, hg1, g2, hg2, hne, heq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hc hmaps
  have hclose : ∀ a b, H ≤ a → H ≤ b → (a - H) / H = (b - H) / H → a < b + H ∧ b < a + H := by
    intro a b ha hb hab
    have e1 := Nat.div_add_mod (a - H) H
    have e2 := Nat.div_add_mod (b - H) H
    have r1 := Nat.mod_lt (a - H) hH0
    have r2 := Nat.mod_lt (b - H) hH0
    rw [hab] at e1
    omega
  have key : ∀ a b, 1 ≤ a → b ≤ B → a < b → x a < x b + H → x b < x a + H → False := by
    intro a b ha hb hab c1 c2
    set j := b - a with hj
    have hres : (x j + x a) % d = x b := by
      simp only [hx]
      rw [← Nat.add_mod, ← add_mul, hj, Nat.sub_add_cancel hab.le]
    have hxb : x b % d = x b := Nat.mod_eq_of_lt (hxd b)
    rcases le_or_gt (x a) (x b) with hle | hgt
    · have hxj : x j = x b - x a := by
        apply mod_cancel (x := x a) (hxd j) (by have := hxd b; omega)
        rw [hres, Nat.sub_add_cancel hle, hxb]
      have := hA j (by omega) (by omega)
      omega
    · have hxj : x j = x b + d - x a := by
        apply mod_cancel (x := x a) (hxd j) (by have := hxd b; have := hxd a; omega)
        rw [hres, show x b + d - x a + x a = x b + d by have := hxd a; omega, Nat.add_mod_right,
          hxb]
      have := hB' j (by omega) (by omega)
      have := hxd a
      omega
  rw [mem_Icc] at hg1 hg2
  have hc1 := hclose _ _ (hA g1 hg1.1 hg1.2) (hA g2 hg2.1 hg2.2) heq
  rcases Nat.lt_or_gt_of_ne hne with h12 | h12
  · exact key g1 g2 hg1.1 hg2.2 h12 hc1.1 hc1.2
  · exact key g2 g1 hg2.1 hg1.2 h12 hc1.2 hc1.1

/-! ### `Φ_pq` for `q ≡ -1 (mod p)` -/

section Binary

variable {p q r s : ℕ}

/-- Below `pq`, a coefficient of `Φ_pq` is a sum of `e` along `q j + (N mod q)`. -/
lemma apq_sum (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {N : ℕ} (hN : N < p * q) :
    (cyclotomic (p * q) ℤ).coeff N = ∑ j ∈ range (N / q + 1), e p (q * j + N % q) := by
  have hdiv : ¬ q ∣ p := fun h => hpq ((Nat.prime_dvd_prime_iff_eq hq hp).1 h).symm
  have h := class_formula hp.two_le hq hdiv (N / q) (N % q) (Nat.mod_lt _ hq.pos)
  rw [Nat.div_add_mod] at h
  have hk : N / q < p := by
    rw [Nat.div_lt_iff_lt_mul hq.pos]; exact hN
  rw [h, ← sum_neg_distrib, ← sum_range_reflect]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  rw [coeff_cyclotomic_prime hp, if_pos (by omega), one_mul, psi_prime_coeff hp,
    show N / q - (N / q + 1 - 1 - j) = j by omega, e]
  ring

lemma mod_add_q_minus {p q x : ℕ} (hp : 2 ≤ p) (hq : q % p = p - 1) :
    (x + q) % p = 0 ↔ x % p = 1 := by
  rw [Nat.add_mod, hq]
  have hx := Nat.mod_lt x (by omega : 0 < p)
  rcases Nat.eq_zero_or_pos (x % p) with h | h
  · rw [h, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [show x % p + (p - 1) = (x % p - 1) + p by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]; omega

/-- **`Φ_pq` for `q ≡ -1 (mod p)`, below `pq`:** `1` where `N mod q` is a multiple of `p`,
`-1` where `N ≡ 1 (mod p)`. -/
lemma apq_minus (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hqm : q % p = p - 1) {N : ℕ}
    (hN : N < p * q) :
    (cyclotomic (p * q) ℤ).coeff N
      = (if N % q % p = 0 then 1 else 0) - (if N % p = 1 then 1 else 0) := by
  rw [apq_sum hp hq hpq hN]
  have hterm : ∀ j, e p (q * j + N % q)
      = (fun j => if (q * j + N % q) % p = 0 then (1 : ℤ) else 0) j
        - (fun j => if (q * j + N % q) % p = 0 then (1 : ℤ) else 0) (j + 1) := by
    intro j
    simp only [e]
    rw [show q * (j + 1) + N % q = (q * j + N % q) + q by ring]
    simp only [mod_add_q_minus hp.two_le hqm]
  rw [sum_congr rfl fun j _ => hterm j, sum_range_sub']
  simp only [mul_zero, zero_add]
  rw [show q * (N / q + 1) + N % q = N + q by
      rw [mul_add, mul_one]; have := Nat.div_add_mod N q; omega]
  simp only [mod_add_q_minus hp.two_le hqm]

/-- Below `r`, `Φ_pqrs` agrees with `Φ_pq`. -/
lemma aM_lt_r (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (hpq : p < q)
    (hqr : q < r) (hrs : r < s) {i : ℕ} (hi : i < r) :
    (cyclotomic (p * q * r * s) ℤ).coeff i = (cyclotomic (p * q) ℤ).coeff i := by
  have hdiv := not_dvd_pqr_of_lt hp hq hr hs hpq hqr hrs
  have hm := two_le_mul3 hp hq hr
  have hipqr : i < p * q * r :=
    lt_of_lt_of_le hi (Nat.le_mul_of_pos_left r (Nat.mul_pos hp.pos hq.pos))
  have h := class_formula hm hs hdiv 0 i (by omega)
  rw [mul_zero, zero_add] at h
  rw [h, sum_range_one, cyclotomic_coeff_zero ℤ hm, one_mul, Nat.sub_zero, mul_zero, zero_add,
    Nat.mod_eq_of_lt hipqr, psi_pqr_lt_r hp hq hr hpq hqr hi, neg_neg]

end Binary

/-! ### The window at row `(d-1) q + l p` -/

section Window

variable {p q r s : ℕ}

/-- The sampled sum at offset one: `p - 1` values of `Φ_pqrs` read downwards from row `k`. -/
lemma sample_window (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (hpq : p < q)
    (hqr : q < r) (hrs : r < s) {d k : ℕ} (hd : 0 < d) (hk1 : d * (p - 2) ≤ k)
    (hk2 : k + d < d * q) :
    ∑ i ∈ range (k + 1), (cyclotomic (p * q * r * s) ℤ).coeff i *
        (if d ∣ (k + d * 1 - i) then (psi (p * q * r * s)).coeff ((k + d * 1 - i) / d) else 0)
      = - ∑ u ∈ range (p - 1), (cyclotomic (p * q * r * s) ℤ).coeff (k - d * u) := by
  rw [sum_line hd]
  have hdiv : (k + d * 1) / d = k / d + 1 := by
    rw [mul_one, Nat.add_div_right _ hd]
  have hkd : p - 2 ≤ k / d := (Nat.le_div_iff_mul_le hd).2 (by rw [mul_comm]; exact hk1)
  have hq' : (k + d * 1) / d < q := by
    rw [Nat.div_lt_iff_lt_mul hd, mul_one, mul_comm]; exact hk2
  have hp2 := hp.two_le
  rw [← sum_Ico_consecutive _ (show 1 ≤ p by omega) (show p ≤ (k + d * 1) / d + 1 by omega)]
  rw [sum_eq_zero (s := Ico p ((k + d * 1) / d + 1)), add_zero]
  · rw [sum_Ico_eq_sum_range, ← sum_neg_distrib]
    refine sum_congr rfl fun u hu => ?_
    rw [mem_range] at hu
    rw [psi_M_lt_q hp hq hr hs hpq hqr hrs (by omega), if_pos (by omega),
      show k + d * 1 - d * (1 + u) = k - d * u by rw [mul_add, mul_one]; omega]
    ring
  · intro u hu
    rw [mem_Ico] at hu
    rw [psi_M_lt_q hp hq hr hs hpq hqr hrs (by omega), if_neg (by omega), mul_zero]

/-- `q ≡ -1 (mod p)` in the form `q + 1 = H p`. -/
lemma exists_H (hp : 2 ≤ p) (hqm : q % p = p - 1) : ∃ H, q + 1 = H * p := by
  refine ⟨q / p + 1, ?_⟩
  have := Nat.div_add_mod q p
  rw [hqm] at this
  rw [add_mul, one_mul, mul_comm (q / p)]
  omega

/-- Sizes of the row `k = (d-1) q + l p`. -/
lemma row_bounds (hp : 2 ≤ p) {d H l : ℕ} (hd2 : 2 ≤ d) (hdp : d + 2 ≤ p) (hpq : p < q)
    (hH : q + 1 = H * p) (hl : l < H) :
    l * p < q ∧ l * p + d < q ∧ d * (p - 2) ≤ (d - 1) * q ∧
      (d - 1) * q + l * p + d < d * q := by
  have hlp : (l + 1) * p ≤ H * p := Nat.mul_le_mul_right p hl
  rw [add_mul, one_mul] at hlp
  have h1 : l * p + d < q := by omega
  have hq2 : 2 * p ≤ q + 1 := by
    rw [hH]; apply Nat.mul_le_mul_right
    by_contra h0
    push Not at h0
    interval_cases H <;> omega
  obtain ⟨D, rfl⟩ : ∃ D, d = D + 1 := ⟨d - 1, by omega⟩
  obtain ⟨P, rfl⟩ : ∃ P, p = P + 2 := ⟨p - 2, by omega⟩
  simp only [Nat.add_sub_cancel]
  refine ⟨by omega, h1, by nlinarith, ?_⟩
  rw [add_mul, one_mul]
  omega

/-- Row `k = (d-1) q + l p` with `q + 1 = H p`: `k + d ≡ 1 (mod p)`, so no index of the window
is `≡ 1 (mod p)`. -/
lemma window_mod (hp : p.Prime) {d H l u : ℕ} (hd1 : 1 ≤ d) (hdp : d < p) (hH : q + 1 = H * p)
    (hu : u + 1 < p) (hdu : d * u ≤ (d - 1) * q + l * p) :
    ((d - 1) * q + l * p - d * u) % p ≠ 1 := by
  intro h1
  have hkd : (d - 1) * q + l * p + d = ((d - 1) * H + l) * p + 1 := by
    obtain ⟨D, rfl⟩ : ∃ D, d = D + 1 := ⟨d - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    calc D * q + l * p + (D + 1) = D * (q + 1) + l * p + 1 := by ring
      _ = D * (H * p) + l * p + 1 := by rw [hH]
      _ = (D * H + l) * p + 1 := by ring
  have hmod : ((d - 1) * q + l * p + d) % p = 1 := by
    rw [hkd, mul_comm _ p, Nat.mul_add_mod, Nat.mod_eq_of_lt hp.one_lt]
  set N := (d - 1) * q + l * p - d * u with hN
  have hsum : N + d * (u + 1) = (d - 1) * q + l * p + d := by
    rw [hN, mul_add, mul_one]; omega
  have hcong : N + d * (u + 1) ≡ N + 0 [MOD p] := by
    unfold Nat.ModEq; rw [hsum, hmod, add_zero, h1]
  have h0 := Nat.ModEq.add_left_cancel' N hcong
  have hdvd : p ∣ d * (u + 1) := (Nat.modEq_zero_iff_dvd).1 h0
  rcases (Nat.Prime.dvd_mul hp).1 hdvd with h | h
  · exact absurd (Nat.le_of_dvd (by omega) h) (by omega)
  · exact absurd (Nat.le_of_dvd (by omega) h) (by omega)

/-- **Two ones and no minus one.** For `q + 1 = H p`, a step `1 ≤ g < d` and `m < d` with
`m p ≡ g (mod d)`, and `0 ≤ g H + l - m < H`, the window of `p - 1` values of `Φ_pq` read
downwards from `(d-1) q + l p` in steps of `d` adds up to at least `2`. -/
lemma window_two (hp : p.Prime) (hq : q.Prime) (hpq : p < q) {d H l g m : ℕ}
    (hd2 : 2 ≤ d) (hdp : d + 2 ≤ p) (hH : q + 1 = H * p) (hl : l < H)
    (hg1 : 1 ≤ g) (hgd : g < d) (hmd : m < d) (hdvd : d ∣ m * p - g) (hgm : g ≤ m * p)
    (hlo : m ≤ g * H + l) (hhi : g * H + l < m + H) :
    2 ≤ ∑ u ∈ range (p - 1), (cyclotomic (p * q) ℤ).coeff ((d - 1) * q + l * p - d * u) := by
  have hqm : q % p = p - 1 := by
    have hH1 : 1 ≤ H := by
      rcases Nat.eq_zero_or_pos H with h | h
      · rw [h, zero_mul] at hH; omega
      · exact h
    have : q = (H - 1) * p + (p - 1) := by
      rw [Nat.sub_mul, one_mul]
      have : p ≤ H * p := Nat.le_mul_of_pos_left p (by omega)
      have := hp.two_le
      omega
    rw [this, mul_comm _ p, Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := hp.two_le; omega)]
  obtain ⟨hlq, hlqd, hrow, -⟩ := row_bounds hp.two_le hd2 hdp hpq hH hl
  set k := (d - 1) * q + l * p with hk
  have hkpq : k < p * q := by
    have : d * q ≤ p * q := Nat.mul_le_mul_right q (by omega)
    obtain ⟨-, -, -, h4⟩ := row_bounds hp.two_le hd2 hdp hpq hH hl
    omega
  have hdu : ∀ u, u < p - 1 → d * u ≤ k := fun u hu =>
    le_trans (Nat.mul_le_mul_left d (show u ≤ p - 2 by omega)) (by omega)
  have hval : ∀ u, u < p - 1 → (cyclotomic (p * q) ℤ).coeff (k - d * u)
      = if (k - d * u) % q % p = 0 then 1 else 0 := by
    intro u hu
    rw [apq_minus hp hq hpq.ne hqm (by omega),
      if_neg (window_mod hp (by omega) (by omega) hH (by omega) (hdu u hu))]
    ring
  -- the first one: `u = 0`
  have hf0 : (cyclotomic (p * q) ℤ).coeff (k - d * 0) = 1 := by
    rw [hval 0 (by have := hp.two_le; omega), mul_zero, Nat.sub_zero, hk,
      show (d - 1) * q + l * p = l * p + (d - 1) * q by ring, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt hlq, Nat.mul_mod_left, if_pos rfl]
  -- the second one: `d u₂ = m p - g`
  obtain ⟨u₂, hu₂⟩ := hdvd
  have hm1 : 1 ≤ m := by
    have : H ≤ g * H := Nat.le_mul_of_pos_left H hg1
    omega
  have hmp : p ≤ m * p := Nat.le_mul_of_pos_left p hm1
  have hu₂0 : u₂ ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hu₂
    omega
  have hu₂p : u₂ < p - 1 := by
    by_contra h
    push Not at h
    have h1 : d * (p - 1) ≤ d * u₂ := Nat.mul_le_mul_left d h
    have h2 : m * p ≤ (d - 1) * p := Nat.mul_le_mul_right p (by omega)
    have h3 : d * (p - 1) = (d - 1) * p + (p - d) := by
      obtain ⟨D, rfl⟩ : ∃ D, d = D + 1 := ⟨d - 1, by omega⟩
      obtain ⟨P, rfl⟩ : ∃ P, p = P + 1 := ⟨p - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      rw [show P + 1 - (D + 1) = P - D by omega]
      have : D ≤ P := by omega
      zify [this]
      ring
    omega
  have hf2 : (cyclotomic (p * q) ℤ).coeff (k - d * u₂) = 1 := by
    rw [hval u₂ hu₂p]
    set c := g * H + l - m with hc
    have hcH : c < H := by omega
    have hcm : c + m = g * H + l := by omega
    have e1 : c * p + m * p = g * q + g + l * p := by
      rw [← add_mul, hcm, add_mul, mul_assoc, ← hH]; ring
    have e2 : (d - 1) * q = (d - 1 - g) * q + g * q := by
      rw [← add_mul, Nat.sub_add_cancel (by omega)]
    have hN : k - d * u₂ = c * p + (d - 1 - g) * q := by
      rw [hk]; omega
    have hcp : c * p < q := by
      have : (c + 1) * p ≤ H * p := Nat.mul_le_mul_right p hcH
      rw [add_mul, one_mul] at this
      omega
    rw [hN, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hcp, Nat.mul_mod_left, if_pos rfl]
  -- nonnegative terms
  have hnn : ∀ u, u < p - 1 → 0 ≤ (cyclotomic (p * q) ℤ).coeff (k - d * u) := by
    intro u hu
    rw [hval u hu]
    split_ifs <;> norm_num
  have hsub : ({0, u₂} : Finset ℕ) ⊆ range (p - 1) := by
    intro x hx
    rw [mem_insert, mem_singleton] at hx
    rw [mem_range]
    rcases hx with rfl | rfl
    · have := hp.two_le; omega
    · exact hu₂p
  have := sum_le_sum_of_subset_of_nonneg hsub (fun i hi _ => hnn i (mem_range.1 hi))
  rw [sum_pair (Ne.symm hu₂0), hf0, hf2] at this
  linarith

end Window

/-! ### The theorem -/

/-- **Variable inverse steps, `q ≡ -1 (mod p)`.** For primes `p < q < r < s` with
`q ≡ -1 (mod p)`, a step `2 ≤ d ≤ p - 2` with `d q < r` and `d · deg ψ_pqrs < pqrs`, and a
prime `t` with `d t ≡ ±1 (mod pqrs)`, the polynomial `Φ_pqrst` is not flat. -/
theorem not_flat_inv_minus {p q r s t d : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (ht : t.Prime) (hpq : p < q) (hqr : q < r) (hrs : r < s) (hd2 : 2 ≤ d)
    (hdp : d + 2 ≤ p) (hqm : q % p = p - 1) (hdr : d * q < r)
    (hE : d * (psi (p * q * r * s)).natDegree < p * q * r * s)
    (hdt : (d * t) % (p * q * r * s) = 1 ∨ (d * t) % (p * q * r * s) = p * q * r * s - 1) :
    ¬ ∀ x, |(cyclotomic (p * q * r * s * t) ℤ).coeff x| ≤ 1 := by
  intro hflat
  have hp2 := hp.two_le
  obtain ⟨H, hH⟩ := exists_H hp2 hqm
  have hH2 : 2 ≤ H := by
    by_contra h0
    push Not at h0
    interval_cases H <;> omega
  -- the step `g` and its residue `m = [g p⁻¹]_d`
  have hpd : Nat.Coprime p d :=
    (Nat.Prime.coprime_iff_not_dvd hp).2 fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega)
  have hqd : Nat.Coprime q d :=
    (Nat.Prime.coprime_iff_not_dvd hq).2 fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega)
  obtain ⟨h, -, hph⟩ := Nat.exists_mul_mod_eq_one_of_coprime hpd (by omega)
  have hhd : Nat.Coprime h d :=
    Nat.coprime_of_mul_modEq_one p (by unfold Nat.ModEq; rw [mul_comm, hph,
      Nat.mod_eq_of_lt (by omega)])
  have hvd : Nat.Coprime ((q * h) % d) d := by
    unfold Nat.Coprime
    rw [← Nat.gcd_rec]
    exact (Nat.coprime_mul_iff_left.2 ⟨hqd, hhd⟩).symm
  have hhv : (h + (q * h) % d) % d = H % d := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show h + q * h = H * (p * h) by rw [show h + q * h = h * (q + 1) by ring, hH]; ring,
      Nat.mul_mod, hph, mul_one, Nat.mod_mod]
  obtain ⟨g, hg1, hgd, hlo', hhi'⟩ := exists_step hd2 hH2 hhd hvd hhv
  set m := (g * h) % d with hm
  have hmd : m < d := Nat.mod_lt _ (by omega)
  have hm1 : 1 ≤ m := by
    have : H ≤ g * H := Nat.le_mul_of_pos_left H hg1
    omega
  have hgm : g ≤ m * p := by
    have : p ≤ m * p := Nat.le_mul_of_pos_left p hm1
    omega
  have hdvd : d ∣ m * p - g := by
    apply (Nat.modEq_iff_dvd' hgm).1
    unfold Nat.ModEq
    rw [hm, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, mul_assoc, Nat.mul_mod, mul_comm h p, hph,
      mul_one, Nat.mod_mod]
  -- the row
  obtain ⟨l, hl, hlo, hhi⟩ : ∃ l, l < H ∧ m ≤ g * H + l ∧ g * H + l < m + H := by
    rcases le_or_gt m (g * H) with hle | hgt
    · exact ⟨0, by omega, by omega, by omega⟩
    · exact ⟨m - g * H, by omega, by omega, by omega⟩
  have hsum := window_two hp hq hpq hd2 hdp hH hl hg1 hgd hmd hdvd hgm hlo hhi
  obtain ⟨-, -, hrow, hk2⟩ := row_bounds hp2 hd2 hdp hpq hH hl
  set k := (d - 1) * q + l * p with hk
  have hk1 : d * (p - 2) ≤ k := by omega
  have hwin := sample_window hp hq hr hs hpq hqr hrs (by omega) hk1 hk2
  have hlow : ∑ u ∈ range (p - 1), (cyclotomic (p * q * r * s) ℤ).coeff (k - d * u)
      = ∑ u ∈ range (p - 1), (cyclotomic (p * q) ℤ).coeff (k - d * u) :=
    sum_congr rfl fun u _ => aM_lt_r hp hq hr hs hpq hqr hrs (by omega)
  rw [hlow] at hwin
  -- the sampling
  have hM : 2 ≤ p * q * r * s :=
    le_trans (two_le_mul3 hp hq hr) (Nat.le_mul_of_pos_right _ hs.pos)
  have hp5 : 5 ≤ p := by
    by_contra h0
    push Not at h0
    have h4 : p = 4 := by omega
    rw [h4] at hp
    norm_num at hp
  obtain ⟨hEq, -⟩ := E_bounds hp hq hr hs hp5 hpq hqr hrs
  have hqE : q ≤ (psi (p * q * r * s)).natDegree := by
    have : q ≤ q * r * s :=
      Nat.le_mul_of_pos_right _ (Nat.mul_pos hr.pos hs.pos) |>.trans (by rw [mul_assoc])
    omega
  have hdqE : d * q ≤ d * (psi (p * q * r * s)).natDegree := Nat.mul_le_mul_left d hqE
  have hdqM : d * q < p * q * r * s := lt_of_le_of_lt hdqE hE
  have hdiv : ¬ t ∣ p * q * r * s := by
    intro hdvd
    have hts : t ≤ s := by
      rcases (Nat.Prime.dvd_mul ht).1 hdvd with h | h
      · rcases (Nat.Prime.dvd_mul ht).1 h with h | h
        · rcases (Nat.Prime.dvd_mul ht).1 h with h | h
          · rw [(Nat.prime_dvd_prime_iff_eq ht hp).1 h]; omega
          · rw [(Nat.prime_dvd_prime_iff_eq ht hq).1 h]; omega
        · rw [(Nat.prime_dvd_prime_iff_eq ht hr).1 h]; omega
      · rw [(Nat.prime_dvd_prime_iff_eq ht hs).1 h]
    have h1 : d * t ≤ p * s := Nat.mul_le_mul (by omega) hts
    have h2 : 2 * (p * s) ≤ p * q * r * s := by
      have : 2 ≤ q * r := le_trans hq.two_le (Nat.le_mul_of_pos_right _ hr.pos)
      calc 2 * (p * s) ≤ (q * r) * (p * s) := Nat.mul_le_mul_right _ this
        _ = p * q * r * s := by ring
    have h3 : 4 ≤ d * t := Nat.mul_le_mul hd2 ht.two_le
    rw [Nat.mod_eq_of_lt (by omega)] at hdt
    omega
  have habs : 2 ≤ |∑ i ∈ range (k + 1), (cyclotomic (p * q * r * s) ℤ).coeff i *
        (if d ∣ (k + d * 1 - i) then (psi (p * q * r * s)).coeff ((k + d * 1 - i) / d)
          else 0)| := by
    rw [hwin, abs_neg, abs_of_nonneg (by linarith)]; exact hsum
  rcases hdt with h1 | h1
  · have hc := coeff_inv_one hM ht hdiv h1 hE k 1 ht.one_lt (by omega)
    have := hflat (t * k + 1)
    rw [hc, abs_neg] at this
    linarith
  · have htE : (psi (p * q * r * s)).natDegree ≤ t := by
      have h2 : p * q * r * s - 1 ≤ d * t := by rw [← h1]; exact Nat.mod_le _ _
      have h3 : d * (psi (p * q * r * s)).natDegree ≤ d * t := by omega
      exact Nat.le_of_mul_le_mul_left h3 (by omega)
    have hc := coeff_inv_neg hM ht hdiv h1 hE k 1 (by omega) (by omega) (by omega) (by omega)
    have := hflat (t * k + ((psi (p * q * r * s)).natDegree - 1))
    rw [hc] at this
    linarith

end InvVar

end Quinary
