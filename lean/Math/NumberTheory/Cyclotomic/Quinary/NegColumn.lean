import Math.NumberTheory.Cyclotomic.Quinary.MinRel

/-!
# Coefficients at a negative column (support bound (6) of the step-one proof)

Let `m = n r` with `r` prime, `r ∤ n`, `g = φ(n) < r`, and let `s` be a prime with `s ∤ m` in a
class `1/w` modulo `m`: `s w ≡ 1 (mod m)`, `w ≡ 1 (mod n)`, `g w < r`. Put
`S = ψ_n(X^r) Φ_n(X^w)`.

* `psi_mod_eq_S`: `ψ_m((s y) mod m) = [X^y] S` for `y < m`. Indeed `ψ_m(Rr + i) = ψ_n(R) a_n(i)`
  (`psi_mul_prime_split`), and `s(Rr + wi) ≡ Rr + i (mod m)` since `wr ≡ r`.
* `coeff_neg_col_S`: below the row `k` at the "negative column" `-c`,
  `[X^{sk - c}] Φ_ms = -[X^{k - wc}] (Φ_m S)` (zero if `wc > k`), provided that
  `wc + r(n - g) + wg < m` (no wrap). This is the class formula with the substitution
  `s(k - j) - c ≡ s(k - j - wc)`.
* `cyclotomic_mul_S`: `Φ_m S = (X^m - 1) Q` with `Φ_n Q = Φ_n(X^w)` (a polynomial since
  `w ≡ 1 (mod n)`), `deg Q = g (w - 1)`.
* `coeff_neg_col`: `[X^{sk - c}] Φ_ms = [X^{k - wc}] Q` if `wc ≤ k`, else `0`. So it vanishes
  unless `0 ≤ k - wc ≤ g (w - 1)` (`coeff_neg_col_eq_zero`), which is (6) of the step-one proof.

Notes: notes/coordinated-proof/step-one.md, formula (6); README §4A.6k.
-/

open Polynomial Finset

namespace Quinary.Window

section neg

variable {n r s w : ℕ}

/-- `Φ_n ∣ Φ_n(X^w)` when `w ≡ 1 (mod n)`. -/
lemma cyclotomic_dvd_expand (hn : 0 < n) (hwn : w % n = 1) :
    cyclotomic n ℤ ∣ expand ℤ w (cyclotomic n ℤ) := by
  have h1 : (X : ℤ[X]) ^ n - 1 ∣ X ^ w - X := by
    have hw : w = n * (w / n) + 1 := by have := Nat.div_add_mod w n; omega
    have : (X : ℤ[X]) ^ w - X = X * ((X ^ n) ^ (w / n) - 1 ^ (w / n)) := by
      rw [one_pow, mul_sub, mul_one, ← pow_mul, ← pow_succ']
      conv_lhs => rw [hw]
    rw [this]
    exact Dvd.dvd.mul_left (sub_dvd_pow_sub_pow _ _ _) _
  have h2 : (X : ℤ[X]) ^ w - X ∣ expand ℤ w (cyclotomic n ℤ) - cyclotomic n ℤ := by
    have h := sub_dvd_eval_sub ((X : ℤ[X]) ^ w) X ((cyclotomic n ℤ).map C)
    rwa [eval_map, eval_map, ← comp, ← comp, comp_X, ← expand_eq_comp_X_pow] at h
  have h3 := (cyclotomic.dvd_X_pow_sub_one n ℤ).trans (h1.trans h2)
  have := dvd_add h3 (dvd_refl (cyclotomic n ℤ))
  rwa [sub_add_cancel] at this

/-- `ψ_m((s y) mod m) = [X^y] ψ_n(X^r) Φ_n(X^w)` for `y < nr`. -/
lemma psi_mod_eq_S (hn : 2 ≤ n) (hr : r.Prime) (hrn : ¬ r ∣ n) (hgr : n.totient * w < r)
    (hw : 1 ≤ w) (hwn : w % n = 1) (hsw : (s * w) % (n * r) = 1) {y : ℕ} (hy : y < n * r) :
    (psi (n * r)).coeff ((s * y) % (n * r))
      = (expand ℤ r (psi n) * expand ℤ w (cyclotomic n ℤ)).coeff y := by
  have hn0 : 0 < n := by omega
  have hm0 : 0 < n * r := Nat.mul_pos hn0 hr.pos
  set m := n * r with hm
  have : NeZero m := ⟨by omega⟩
  set g := n.totient with hg
  have hgr' : g < r := lt_of_le_of_lt (Nat.le_mul_of_pos_right g hw) hgr
  have hb : ∀ i, g < i → (cyclotomic n ℤ).coeff i = 0 := fun i hi =>
    coeff_eq_zero_of_natDegree_lt (by rw [natDegree_cyclotomic]; exact hi)
  -- casts in `ZMod m`
  have hws : (w : ZMod m) * s = 1 := by
    have h := congrArg (fun x : ℕ => (x : ZMod m)) hsw
    simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_one] at h
    rw [mul_comm]; exact h
  have hwr : (w : ZMod m) * r = r := by
    have h1 := Nat.div_add_mod w n
    rw [hwn] at h1
    have h2 : (w : ZMod m) = (n : ZMod m) * ((w / n : ℕ) : ZMod m) + 1 := by
      conv_lhs => rw [← h1]
      push_cast; ring
    have hnr : (n : ZMod m) * r = 0 := by rw [hm]; exact_mod_cast ZMod.natCast_self (n * r)
    rw [h2, add_mul, one_mul, mul_assoc, mul_comm _ (r : ZMod m), ← mul_assoc, hnr, zero_mul,
      zero_add]
  have hsr : (s : ZMod m) * r = r := by
    calc (s : ZMod m) * r = s * ((w : ZMod m) * r) := by rw [hwr]
      _ = ((w : ZMod m) * s) * r := by ring
      _ = r := by rw [hws, one_mul]
  -- the right side
  have hRHS : (expand ℤ r (psi n) * expand ℤ w (cyclotomic n ℤ)).coeff y
      = (psi n).coeff (y / r) * (if w ∣ y % r then (cyclotomic n ℤ).coeff (y % r / w) else 0) := by
    rw [coeff_expand_mul hr.pos _ _ (le_refl y), sum_eq_single (y / r)]
    · rw [if_pos (Nat.mul_div_le y r), coeff_expand
        (by omega), show y - r * (y / r) = y % r by rw [Nat.mod_def]]
    · intro R _ hR
      split_ifs with hle
      · rw [coeff_expand (by omega)]
        split_ifs with hdw
        · have hRlt : R < y / r := by
            have : R ≤ y / r := (Nat.le_div_iff_mul_le hr.pos).2 (by rw [mul_comm]; exact hle)
            omega
          have hbig : r ≤ y - r * R := by
            have h1 : r * (R + 1) ≤ r * (y / r) := Nat.mul_le_mul_left r hRlt
            have h2 : r * (y / r) ≤ y := Nat.mul_div_le y r
            have h3 : r * (R + 1) = r * R + r := by ring
            omega
          rw [hb, mul_zero]
          rw [Nat.lt_div_iff_mul_lt' hdw]
          nlinarith
        · rw [mul_zero]
      · rfl
    · intro h
      exact absurd (mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_self y r))) h
  rw [hRHS]
  -- the left side
  set z := (s * y) % m with hz
  have hzm : z < m := Nat.mod_lt _ hm0
  have hzdec : z = z / r * r + z % r := (Nat.div_add_mod' z r).symm
  have hRn : z / r < n := by
    by_contra h
    have : n * r ≤ z / r * r := Nat.mul_le_mul_right r (by omega)
    omega
  have hLHS : (psi m).coeff z = (cyclotomic n ℤ).coeff (z % r) * (psi n).coeff (z / r) := by
    conv_lhs => rw [hzdec]
    exact psi_mul_prime_split hn0 hr hrn (by omega) _ (Nat.mod_lt _ hr.pos)
  rw [hLHS]
  -- `y ≡ w z (mod m)`
  have hyz : (y : ZMod m) = (w : ZMod m) * z := by
    rw [hz, ZMod.natCast_mod, Nat.cast_mul, ← mul_assoc, hws, one_mul]
  -- `s (R r + w i) ≡ R r + i`
  have hsfwd : ∀ R i : ℕ, (s : ZMod m) * ((R * r + w * i : ℕ) : ZMod m) = ((R * r + i : ℕ) : ZMod m) := by
    intro R i
    push_cast
    rw [mul_add, ← mul_assoc, mul_comm (s : ZMod m) R, mul_assoc, hsr, ← mul_assoc, mul_comm
      (s : ZMod m) w, hws, one_mul]
  by_cases hi : z % r ≤ g
  · -- then `y = R r + w i`
    have hlt : z / r * r + w * (z % r) < m := by
      have : w * (z % r) ≤ w * g := Nat.mul_le_mul_left w hi
      have : (z / r + 1) * r ≤ n * r := Nat.mul_le_mul_right r hRn
      rw [mul_comm w g] at *
      nlinarith
    have hyeq : y = z / r * r + w * (z % r) := by
      have h : ((y : ℕ) : ZMod m) = ((z / r * r + w * (z % r) : ℕ) : ZMod m) := by
        rw [hyz]
        conv_lhs => rw [hzdec]
        push_cast
        rw [mul_add, ← mul_assoc, mul_comm (w : ZMod m) _, mul_assoc, hwr]
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt hlt] at h
      exact h
    have hwi : w * (z % r) < r := by
      have : w * (z % r) ≤ w * g := Nat.mul_le_mul_left w hi
      rw [mul_comm w g] at this; omega
    have hdiv : y / r = z / r := by
      rw [hyeq, Nat.add_comm, Nat.add_mul_div_right _ _ hr.pos, Nat.div_eq_of_lt hwi, zero_add]
    have hmod : y % r = w * (z % r) := by
      rw [hyeq, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hwi]
    rw [hdiv, hmod, if_pos (dvd_mul_right w _), Nat.mul_div_cancel_left _ (by omega)]
    ring
  · push_neg at hi
    rw [hb _ hi, zero_mul]
    split_ifs with hdw
    · obtain ⟨i, hi'⟩ := hdw
      by_cases hig : i ≤ g
      · exfalso
        -- then `z = (y / r) r + i`, so `z mod r = i ≤ g`
        have hiR : i < r := by omega
        have hlt : y / r * r + i < m := by
          have hyr : y / r < n := by
            rw [Nat.div_lt_iff_lt_mul hr.pos]; rwa [hm] at hy
          have : (y / r + 1) * r ≤ n * r := Nat.mul_le_mul_right r hyr
          nlinarith
        have hy' : y = y / r * r + w * i := by
          rw [← hi']; exact (Nat.div_add_mod' y r).symm
        have h : ((z : ℕ) : ZMod m) = ((y / r * r + i : ℕ) : ZMod m) := by
          rw [hz, ZMod.natCast_mod, Nat.cast_mul, ← hsfwd]
          conv_lhs => rw [hy']
        rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hzm, Nat.mod_eq_of_lt hlt] at h
        have : z % r = i := by
          rw [h, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hiR]
        omega
      · push_neg at hig
        rw [hi', Nat.mul_div_cancel_left _ (by omega), hb _ hig, mul_zero]
    · rw [mul_zero]

/-- `[X^y] ψ_n(X^r) Φ_n(X^w) = 0` above `r (n - g) + w g`. -/
lemma S_coeff_eq_zero (hn : 2 ≤ n) (hr : r.Prime) (hw : 1 ≤ w) {y : ℕ}
    (hy : r * (n - n.totient) + w * n.totient < y) :
    (expand ℤ r (psi n) * expand ℤ w (cyclotomic n ℤ)).coeff y = 0 := by
  have hn0 : 0 < n := by omega
  have hdeg : (psi n).natDegree = n - n.totient := by have := psi_natDegree hn0; omega
  apply coeff_eq_zero_of_natDegree_lt
  calc (expand ℤ r (psi n) * expand ℤ w (cyclotomic n ℤ)).natDegree
      ≤ (expand ℤ r (psi n)).natDegree + (expand ℤ w (cyclotomic n ℤ)).natDegree :=
        natDegree_mul_le
    _ = r * (n - n.totient) + w * n.totient := by
        rw [natDegree_expand, natDegree_expand, hdeg, natDegree_cyclotomic]; ring
    _ < y := hy

/-- **The coefficient at a negative column, through `S`.** For `1 ≤ c ≤ s`, `1 ≤ k < nr` and
`wc + r(n - g) + wg < nr`: `[X^{sk - c}] Φ_{nrs} = -[X^{k - wc}] (Φ_{nr} S)` if `wc ≤ k`, else `0`. -/
lemma coeff_neg_col_S (hn : 2 ≤ n) (hr : r.Prime) (hrn : ¬ r ∣ n) (hs : s.Prime)
    (hsm : ¬ s ∣ n * r) (hgr : n.totient * w < r) (hw : 1 ≤ w) (hwn : w % n = 1)
    (hsw : (s * w) % (n * r) = 1) {k c : ℕ} (hc1 : 1 ≤ c) (hcs : c ≤ s) (hk1 : 1 ≤ k)
    (hkm : k < n * r) (hwrap : w * c + r * (n - n.totient) + w * n.totient < n * r) :
    (cyclotomic (n * r * s) ℤ).coeff (s * k - c)
      = -(if w * c ≤ k then (cyclotomic (n * r) ℤ * (expand ℤ r (psi n)
          * expand ℤ w (cyclotomic n ℤ))).coeff (k - w * c) else 0) := by
  have hn0 : 0 < n := by omega
  have hm2 : 2 ≤ n * r := by nlinarith [hr.two_le]
  set m := n * r with hm
  have : NeZero m := ⟨by omega⟩
  set S := expand ℤ r (psi n) * expand ℤ w (cyclotomic n ℤ) with hS
  have hidx : s * k - c = s * (k - 1) + (s - c) := by
    have : s * k = s * (k - 1) + s := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega]
      ring
    omega
  rw [hidx, class_formula hm2 hs hsm (k - 1) (s - c) (by omega), show k - 1 + 1 = k by omega]
  congr 1
  -- each term: `ψ_m((s(k-1-j) + s - c) mod m) = [X^{y_j}] S`
  have hws : (w : ZMod m) * s = 1 := by
    have h := congrArg (fun x : ℕ => (x : ZMod m)) hsw
    simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_one] at h
    rw [mul_comm]; exact h
  have hinner : ∀ j ∈ range k, (psi m).coeff ((s * (k - 1 - j) + (s - c)) % m)
      = (if w * c + j ≤ k then S.coeff (k - w * c - j) else 0) := by
    intro j hj
    have hjk := mem_range.1 hj
    set y := (k - j + (m - w * c)) % m with hy
    have hym : y < m := Nat.mod_lt _ (by omega)
    have hcong : (s * (k - 1 - j) + (s - c)) % m = (s * y) % m := by
      rw [← ZMod.natCast_eq_natCast_iff']
      have e1 : (((k - 1 - j : ℕ) : ZMod m)) + 1 + j - k = 0 := by
        have : (k - 1 - j) + 1 + j = k := by omega
        have h := congrArg (fun x : ℕ => (x : ZMod m)) this
        push_cast at h
        rw [h]; ring
      have e2 : (((s - c : ℕ) : ZMod m)) + c - s = 0 := by
        have : (s - c) + c = s := by omega
        have h := congrArg (fun x : ℕ => (x : ZMod m)) this
        push_cast at h
        rw [h]; ring
      have e3 : (y : ZMod m) + w * c - k + j = 0 := by
        obtain ⟨T, hT⟩ : ∃ T, T = k - j + (m - w * c) := ⟨_, rfl⟩
        have h1 : ((y : ℕ) : ZMod m) = (T : ZMod m) := by
          rw [hy, ← hT, ZMod.natCast_mod]
        have h2 : T + w * c + j = k + m := by omega
        have h3 := congrArg (fun x : ℕ => (x : ZMod m)) h2
        simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, add_zero] at h3
        rw [h1]
        linear_combination h3
      push_cast
      linear_combination (s : ZMod m) * e1 + e2 - (s : ZMod m) * e3 + (c : ZMod m) * hws
    rw [hcong, psi_mod_eq_S hn hr hrn hgr hw hwn hsw hym]
    split_ifs with hle
    · congr 1
      rw [hy, show k - j + (m - w * c) = (k - w * c - j) + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    · apply S_coeff_eq_zero hn hr hw
      rw [hy, Nat.mod_eq_of_lt (by omega)]
      omega
  rw [sum_congr rfl fun j hj => by rw [hinner j hj]]
  have hwc1 : 1 ≤ w * c := Nat.mul_pos (by omega) (by omega)
  split_ifs with hwc
  · rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    symm
    calc ∑ j ∈ range (k - w * c).succ,
          (cyclotomic m ℤ).coeff (j, k - w * c - j).1 * S.coeff (j, k - w * c - j).2
        = ∑ j ∈ range (k - w * c).succ, (cyclotomic m ℤ).coeff j
            * (if w * c + j ≤ k then S.coeff (k - w * c - j) else 0) :=
          sum_congr rfl fun j hj => by
            have := Nat.lt_succ_iff.1 (mem_range.1 hj)
            rw [if_pos (by omega)]
      _ = _ := sum_subset (range_subset_range.2 (by omega)) fun j hj hj' => by
            rw [mem_range, Nat.lt_succ_iff, not_le] at hj'
            rw [if_neg (by omega), mul_zero]
  · exact sum_eq_zero fun j hj => by
      have := mem_range.1 hj
      rw [if_neg (by omega), mul_zero]

/-- `Φ_{nr} ψ_n(X^r) Φ_n(X^w) = (X^{nr} - 1) Q` with `Φ_n Q = Φ_n(X^w)`. -/
lemma cyclotomic_mul_S (hn : 2 ≤ n) (hr : r.Prime) (hrn : ¬ r ∣ n) (hwn : w % n = 1) :
    ∃ Q : ℤ[X], cyclotomic n ℤ * Q = expand ℤ w (cyclotomic n ℤ) ∧
      cyclotomic (n * r) ℤ * (expand ℤ r (psi n) * expand ℤ w (cyclotomic n ℤ))
        = (X ^ (n * r) - 1) * Q := by
  have hn0 : 0 < n := by omega
  obtain ⟨Q, hQ⟩ := cyclotomic_dvd_expand hn0 hwn
  refine ⟨Q, hQ.symm, ?_⟩
  rw [hQ, ← cyclotomic_mul_psi (Nat.mul_pos hn0 hr.pos), psi_mul_prime hn0 hr hrn]
  ring

/-- **Support bound (6) of the step-one proof.** In a class `1/w` (`s w ≡ 1 mod nr`,
`w ≡ 1 mod n`, `g w < r`), for `1 ≤ c ≤ s`, `1 ≤ k < nr` and `wc + r(n - g) + wg < nr`:
`[X^{sk - c}] Φ_{nrs} = [X^{k - wc}] Φ_n(X^w)/Φ_n(X)` if `wc ≤ k`, else `0`. -/
theorem coeff_neg_col (hn : 2 ≤ n) (hr : r.Prime) (hrn : ¬ r ∣ n) (hs : s.Prime)
    (hsm : ¬ s ∣ n * r) (hgr : n.totient * w < r) (hw : 1 ≤ w) (hwn : w % n = 1)
    (hsw : (s * w) % (n * r) = 1) {k c : ℕ} (hc1 : 1 ≤ c) (hcs : c ≤ s) (hk1 : 1 ≤ k)
    (hkm : k < n * r) (hwrap : w * c + r * (n - n.totient) + w * n.totient < n * r) :
    ∃ Q : ℤ[X], cyclotomic n ℤ * Q = expand ℤ w (cyclotomic n ℤ) ∧
      (cyclotomic (n * r * s) ℤ).coeff (s * k - c) = if w * c ≤ k then Q.coeff (k - w * c) else 0 := by
  obtain ⟨Q, hQ, hprod⟩ := cyclotomic_mul_S (w := w) hn hr hrn hwn
  refine ⟨Q, hQ, ?_⟩
  rw [coeff_neg_col_S hn hr hrn hs hsm hgr hw hwn hsw hc1 hcs hk1 hkm hwrap, hprod]
  split_ifs with hwc
  · rw [sub_mul, one_mul, coeff_sub, coeff_X_pow_mul', if_neg (by omega)]
    ring
  · rfl

/-- **(6), vanishing form.** The coefficient at the negative column vanishes unless
`w c ≤ k ≤ w c + g (w - 1)`. -/
theorem coeff_neg_col_eq_zero (hn : 2 ≤ n) (hr : r.Prime) (hrn : ¬ r ∣ n) (hs : s.Prime)
    (hsm : ¬ s ∣ n * r) (hgr : n.totient * w < r) (hw : 1 ≤ w) (hwn : w % n = 1)
    (hsw : (s * w) % (n * r) = 1) {k c : ℕ} (hc1 : 1 ≤ c) (hcs : c ≤ s) (hk1 : 1 ≤ k)
    (hkm : k < n * r) (hwrap : w * c + r * (n - n.totient) + w * n.totient < n * r)
    (hout : k < w * c ∨ w * c + n.totient * (w - 1) < k) :
    (cyclotomic (n * r * s) ℤ).coeff (s * k - c) = 0 := by
  obtain ⟨Q, hQ, h⟩ := coeff_neg_col hn hr hrn hs hsm hgr hw hwn hsw hc1 hcs hk1 hkm hwrap
  rw [h]
  split_ifs with hwc
  · have hn0 : 0 < n := by omega
    have hQ0 : Q ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hQ
      exact (expand_ne_zero (by omega)).2 (cyclotomic_ne_zero n ℤ) hQ.symm
    have hdeg : Q.natDegree = n.totient * (w - 1) := by
      have := congrArg natDegree hQ
      rw [natDegree_mul (cyclotomic_ne_zero n ℤ) hQ0, natDegree_expand, natDegree_cyclotomic] at this
      have h1 : w * n.totient = n.totient + n.totient * (w - 1) := by
        obtain ⟨w', rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
        rw [Nat.add_sub_cancel]; ring
      have h2 : n.totient * w = w * n.totient := mul_comm _ _
      omega
    apply coeff_eq_zero_of_natDegree_lt
    rw [hdeg]; omega
  · rfl

end neg

end Quinary.Window
