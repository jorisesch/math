import Math.NumberTheory.Cyclotomic.Quinary.Low
import Math.NumberTheory.Cyclotomic.Quinary.KaplanReflect
import Math.NumberTheory.Cyclotomic.Quinary.Reflect

/-!
# The classes `u ≡ ±1/w` of §4A.4: a coefficient `3`, and `A(pqr) ≤ A(pqrs)`

Let `3 ≤ p < q < r < s` be primes, `n = pq`, `g = φ(n)`, `w ≥ 2` with `w ≡ 1 (mod n)` and
`g w < r`, and let `s > pqr` with `s w ≡ ±1 (mod pqr)`. If `r + q + t ≡ a (mod n)` with
`a < p`, `1 ≤ t < p` and `p ∤ q + t`, then `Φ_pqrs` has a coefficient `±3`
(`three_le_height`). All primes are letters. The statement and the paper proof are in
notes/coordinated-proof/README.md, §4A.4 (Theorem 4A.4c, W1); the formal proof computes the
coefficient directly.

* `coeff_eq_three`: for `s w ≡ 1` the coefficient at `s k + y`, `k = r + (q - 1) w + t`,
  `y = (q + p - 1) r + 1`, is `3`. In the class formula `-Σ_l a_pqr(k - l) ψ_pqr(s l + y)` only
  `l = w d` with `d < g` survive, with `ψ_pqr = a_pq(d + 1)` (`psi_term`; this uses
  `ψ_{pq r}(i r + e) = a_pq(e) ψ_pq(i)`, `psi_mul_prime_split`). The rows `d < q` are in the
  second band of `Φ_pqr` (`apqr_row_one`), the rows `q ≤ d < g` in the first. What is left is
  the prefix sum `Σ_{d < q} a_pq(d + 1) ψ_pq(q + t - 1 - d) = -2` (`first_sum`, where `p ∤ q + t`
  enters) and the cyclic identity `Σ_e a_pq(e) ψ_pq(c - e) = 0` (`cyclic`), read at `c = a`.
* `three_le_height`: the case `s w ≡ -1` follows by Kaplan's reflection
  (`KaplanReflect.exists_coeff_reflect`) from a prime `s' ≡ -s (mod pqr)` (Dirichlet,
  `exists_reflect`).
* `coeff_band` (Proposition 4A.4e with `e₀ = 1`, `D = g - 1`): for `c₀ < w` and
  `K + q + p + 1 ≤ pq` the coefficient of `Φ_pqrs` at `s k + y`, `k = K r + (g - 1) w + c₀`, is
  `a_pqr(k + 1)`; the same survivors, the band formula of `Φ_pqr`, and the cyclic identity.
* `height_le_height` (Corollary 4A.4f): with no condition on `r mod pq`, every coefficient of
  `Φ_pqr` is matched in absolute value by one of `Φ_pqrs`, so `A(pqr) ≤ A(pqrs)`. Rows `0` and
  `g - 1` of `Φ_pqr` hold only `0, ±1` (the second by the palindrome); in the other rows a
  coefficient depends only on its offset modulo `pq`, which `coeff_band` reaches.
-/

open Polynomial Finset

namespace Quinary.Window

/-- `ψ_M` read on `ZMod M`. -/
noncomputable def Ψ (M : ℕ) (z : ZMod M) : ℤ := (psi M).coeff z.val

/-- `ψ_{Mr}(i r + e) = a_M(e) ψ_M(i)` for `e < r` when `φ(M) < r`. -/
lemma psi_mul_prime_split {M r : ℕ} (hM : 0 < M) (hr : r.Prime) (hdiv : ¬ r ∣ M)
    (hφ : M.totient < r) (i : ℕ) {e : ℕ} (he : e < r) :
    (psi (M * r)).coeff (i * r + e) = (cyclotomic M ℤ).coeff e * (psi M).coeff i := by
  rw [psi_mul_prime hM hr hdiv, mul_comm, coeff_expand_mul hr.pos _ _ (le_refl (i * r + e)),
    sum_eq_single i]
  · rw [if_pos (by rw [mul_comm]; omega), show i * r + e - r * i = e by rw [mul_comm]; omega]
    ring
  · intro j hj hji
    split_ifs with h
    · have hj' : j < i := by
        rcases Nat.lt_or_ge j i with h1 | h1
        · exact h1
        · exfalso
          have h2 : i < j := lt_of_le_of_ne h1 (Ne.symm hji)
          have : r * (i + 1) ≤ r * j := Nat.mul_le_mul_left r h2
          rw [Nat.mul_succ, mul_comm r i] at this
          omega
      have : r ≤ i * r + e - r * j := by
        have : r * (j + 1) ≤ r * i := Nat.mul_le_mul_left r hj'
        rw [mul_comm i r]
        rw [Nat.mul_succ] at this
        omega
      rw [coeff_eq_zero_of_natDegree_lt (p := cyclotomic M ℤ)
        (by rw [natDegree_cyclotomic]; omega), mul_zero]
    · rfl
  · intro h; exact absurd (mem_range.2 (by nlinarith [hr.pos] : i < i * r + e + 1)) h

/-- **The cyclic identity** `Σ_e a_M(e) ψ_M(c - e) = 0` on `ZMod M`. -/
lemma cyclic {M : ℕ} (hM : 2 ≤ M) (c : ZMod M) :
    ∑ e ∈ range (M.totient + 1), (cyclotomic M ℤ).coeff e * Ψ M (c - e) = 0 := by
  have hM0 : 0 < M := by omega
  have : NeZero M := ⟨by omega⟩
  set Q : ℤ[X] := psi M * (1 + X ^ M) with hQ
  have hdeg := psi_natDegree_lt hM0
  have hQc : ∀ z, z < 2 * M → Q.coeff z = (psi M).coeff (z % M) := by
    intro z hz
    rw [hQ, mul_add, mul_one, coeff_add, coeff_mul_X_pow']
    rcases Nat.lt_or_ge z M with h | h
    · rw [if_neg (by omega), add_zero, Nat.mod_eq_of_lt h]
    · rw [if_pos h, coeff_eq_zero_of_natDegree_lt (by omega), zero_add,
        Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
  set N := c.val + M with hN
  have hprod : (cyclotomic M ℤ * Q).coeff N = 0 := by
    rw [hQ, ← mul_assoc, cyclotomic_mul_psi hM0]
    have : (X ^ M - 1 : ℤ[X]) * (1 + X ^ M) = X ^ (2 * M) - 1 := by ring
    rw [this, coeff_sub, coeff_X_pow, coeff_one, if_neg, if_neg]
    · simp
    · omega
    · have := ZMod.val_lt c; omega
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hprod
  have hφ : M.totient < M := Nat.totient_lt M (by omega)
  rw [← hprod]
  symm
  rw [← sum_range_add_sum_Ico _ (by omega : M.totient + 1 ≤ N + 1)]
  have hzero : ∑ e ∈ Ico (M.totient + 1) (N + 1),
      (cyclotomic M ℤ).coeff e * Q.coeff (N - e) = 0 := by
    refine sum_eq_zero fun e he => ?_
    rw [coeff_eq_zero_of_natDegree_lt (p := cyclotomic M ℤ)
      (by rw [natDegree_cyclotomic]; exact (mem_Ico.1 he).1), zero_mul]
  rw [hzero, add_zero]
  refine sum_congr rfl fun e he => ?_
  have he' : e < M := by have := mem_range.1 he; omega
  rw [hQc _ (by have := ZMod.val_lt c; omega), Ψ]
  congr 2
  have hcast : ((N - e : ℕ) : ZMod M) = c - e := by
    rw [Nat.cast_sub (by omega), hN, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_self,
      add_zero]
  rw [← hcast, ZMod.val_natCast]


/-! ### The binary cyclotomic polynomial near `q` -/

lemma mod_succ_one' {p : ℕ} (hp : 2 ≤ p) (d : ℕ) : (d + 1) % p = 1 ↔ d % p = 0 := by
  have hlt := Nat.mod_lt d (by omega : 0 < p)
  rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < p)]
  rcases Nat.lt_or_ge (d % p + 1) p with h1 | h1
  · rw [Nat.mod_eq_of_lt h1]; omega
  · have h2 : d % p + 1 = p := by omega
    rw [h2, Nat.mod_self]; omega

lemma e_succ {p : ℕ} (hp : 2 ≤ p) (d : ℕ) :
    e p (d + 1) = (if (d + 1) % p = 0 then 1 else 0) - (if d % p = 0 then 1 else 0) := by
  have h := mod_succ_one' hp d
  unfold e
  by_cases h1 : d % p = 0
  · rw [if_pos (h.2 h1), if_pos h1]
  · rw [if_neg (fun h2 => h1 (h.1 h2)), if_neg h1]

/-- Telescoping: `Σ_{A ≤ d < B} e(d + 1) = [p ∣ B] - [p ∣ A]`. -/
lemma sum_e_succ {p : ℕ} (hp : 2 ≤ p) {A B : ℕ} (hAB : A ≤ B) :
    ∑ d ∈ Ico A B, e p (d + 1) = (if B % p = 0 then 1 else 0) - (if A % p = 0 then 1 else 0) := by
  induction B, hAB using Nat.le_induction with
  | base => simp
  | succ B hAB ih => rw [sum_Ico_succ_top hAB, ih, e_succ hp]; ring

/-- `Σ_{d < q} a_pq(d + 1) ψ_pq(q + t - 1 - d) = -2` for `1 ≤ t < p`, `p ∤ q + t`. -/
lemma first_sum {p q t : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (ht1 : 1 ≤ t)
    (htp : t < p) (hpt : ¬ p ∣ q + t) :
    ∑ d ∈ range q, (cyclotomic (p * q) ℤ).coeff (d + 1) * (psi (p * q)).coeff (q + t - 1 - d)
      = -2 := by
  have hp2 := hp.two_le
  have hne : p ≠ q := by omega
  rw [← sum_range_add_sum_Ico _ (by omega : t ≤ q),
    ← sum_Ico_consecutive _ (by omega : t ≤ q + t - p) (by omega : q + t - p ≤ q)]
  have h1 : ∑ d ∈ range t, (cyclotomic (p * q) ℤ).coeff (d + 1) * (psi (p * q)).coeff (q + t - 1 - d)
      = ∑ d ∈ Ico 0 t, e p (d + 1) := by
    rw [range_eq_Ico]
    refine sum_congr rfl fun d hd => ?_
    rw [mem_Ico] at hd
    rw [psi_pq_coeff hp hq hne, if_pos (by omega), if_neg (by omega), apq_lt_q hp hq hne (by omega)]
    ring
  have h2 : ∑ d ∈ Ico t (q + t - p),
      (cyclotomic (p * q) ℤ).coeff (d + 1) * (psi (p * q)).coeff (q + t - 1 - d) = 0 := by
    refine sum_eq_zero fun d hd => ?_
    rw [mem_Ico] at hd
    rw [psi_pq_coeff hp hq hne, if_neg (by omega), if_neg (by omega)]
    ring
  have h3 : ∑ d ∈ Ico (q + t - p) q,
      (cyclotomic (p * q) ℤ).coeff (d + 1) * (psi (p * q)).coeff (q + t - 1 - d)
      = - (∑ d ∈ Ico (q + t - p) (q - 1), e p (d + 1)) - (e p q + e p 0) := by
    have hsplit := sum_Ico_succ_top (by omega : q + t - p ≤ q - 1)
      (fun d => (cyclotomic (p * q) ℤ).coeff (d + 1) * (psi (p * q)).coeff (q + t - 1 - d))
    rw [show q - 1 + 1 = q by omega] at hsplit
    rw [hsplit, show q + t - 1 - (q - 1) = t by omega, apq_lt_two_q hp hq hne le_rfl (by omega),
      Nat.sub_self, psi_pq_coeff hp hq hne, if_neg (by omega), if_pos htp, sub_eq_add_neg,
      ← neg_one_mul (∑ d ∈ Ico (q + t - p) (q - 1), e p (d + 1)), mul_sum]
    congr 1
    · refine sum_congr rfl fun d hd => ?_
      rw [mem_Ico] at hd
      rw [psi_pq_coeff hp hq hne, if_neg (by omega), if_pos (by omega),
        apq_lt_q hp hq hne (by omega)]
      ring
    · ring
  rw [h1, h2, h3, sum_e_succ hp2 (Nat.zero_le t), sum_e_succ hp2 (by omega : q + t - p ≤ q - 1)]
  have hq1 : ¬ q % p = 0 := fun h => hne ((Nat.prime_dvd_prime_iff_eq hp hq).1
    (Nat.dvd_of_mod_eq_zero h))
  have ht0 : ¬ t % p = 0 := by rw [Nat.mod_eq_of_lt htp]; omega
  have hA : ¬ (q + t - p) % p = 0 := by
    intro h
    apply hpt
    have := Nat.dvd_of_mod_eq_zero h
    have h2 : q + t = (q + t - p) + p := by omega
    rw [h2]; exact Nat.dvd_add this (dvd_refl p)
  have hq1' : (q % p = 1) ↔ ((q - 1) % p = 0) := by
    have := mod_succ_one' hp2 (q - 1)
    rwa [show q - 1 + 1 = q by omega] at this
  simp only [e, if_neg hq1, if_neg ht0, if_neg hA, Nat.zero_mod, if_true]
  by_cases h : (q - 1) % p = 0
  · rw [if_pos h, if_pos (hq1'.2 h)]; simp
  · rw [if_neg h, if_neg (fun h' => h (hq1'.1 h'))]; simp


/-! ### The ternary polynomial in its first two rows -/

lemma r_ndvd {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hqr : q < r) (hr : r.Prime) :
    ¬ r ∣ p * q := by
  intro h
  rcases (Nat.Prime.dvd_mul hr).1 h with h | h
  · exact absurd (Nat.le_of_dvd hp.pos h) (by omega)
  · exact absurd (Nat.le_of_dvd hq.pos h) (by omega)

/-- Row one of `Φ_pqr`: `a(r + x) = -ψ_pq(r + x) + ψ_pq(x)` for `x < r`. -/
lemma apqr_row_one {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q)
    (hqr : q < r) {x : ℕ} (hx : x < r) :
    (cyclotomic (p * q * r) ℤ).coeff (r + x)
      = - (psi (p * q)).coeff ((r + x) % (p * q)) + (psi (p * q)).coeff (x % (p * q)) := by
  have hne : p ≠ q := by omega
  have h := class_formula (M := p * q) (two_le_mul2 hp hq) hr (r_ndvd hp hq hpq hqr hr) 1 x hx
  rw [mul_one] at h
  rw [h, sum_range_succ, sum_range_one, cyclotomic_coeff_zero ℤ (two_le_mul2 hp hq),
    apq_lt_q hp hq hne (by have := hp.two_le; omega : 1 < q), Nat.sub_zero, Nat.sub_self,
    mul_one, mul_zero, zero_add]
  have : e p 1 = -1 := by
    unfold e
    rw [Nat.mod_eq_of_lt hp.one_lt]
    simp
  rw [this]
  ring


/-! ### The surviving terms -/

section Main

variable {p q r s w t a : ℕ}

/-- The setting of §4A.4: the class `u = 1/w` with `w ≡ 1 (mod pq)`, `φ(pq) w < r`. -/
structure Base (p q r s w : ℕ) : Prop where
  hp : p.Prime
  hq : q.Prime
  hr : r.Prime
  hs : s.Prime
  hp3 : 3 ≤ p
  hpq : p < q
  hqr : q < r
  hms : p * q * r < s
  hw : 2 ≤ w
  hwn : w % (p * q) = 1
  hgw : (p * q).totient * w < r
  hsw : (s * w) % (p * q * r) = 1

/-- The hypotheses of Theorem 4A.4c. -/
structure Hyp (p q r s w t a : ℕ) : Prop extends Base p q r s w where
  ht1 : 1 ≤ t
  htp : t < p
  hpt : ¬ p ∣ q + t
  ha : a < p
  hra : (r + q + t) % (p * q) = a

lemma eq_of_cast {m A B : ℕ} (hA : A < m) (hB : B < m) (h : (A : ZMod m) = (B : ZMod m)) :
    A = B := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rwa [Nat.mod_eq_of_lt hA, Nat.mod_eq_of_lt hB] at h

namespace Base

variable (H : Base p q r s w)
include H

lemma totient_eq : (p * q).totient = (p - 1) * (q - 1) := by
  rw [Nat.totient_mul ((Nat.coprime_primes H.hp H.hq).2 (by have := H.hpq; omega)),
    Nat.totient_prime H.hp, Nat.totient_prime H.hq]

lemma n_lt_w : p * q < w := by
  have h1 := Nat.div_add_mod w (p * q)
  rw [H.hwn] at h1
  have h2 : 1 ≤ w / (p * q) := by
    by_contra h
    push_neg at h
    have : w / (p * q) = 0 := Nat.lt_one_iff.mp h
    rw [this, mul_zero] at h1
    have := H.hw; omega
  nlinarith

/-- **The surviving terms.** In the class formula for `Φ_{pqrs}` at `s k + y`, with
`y = (q + p - 1) r + 1`, the factor `ψ_pqr(s l + y)` for `l + (q + p - 1) r + w < pqr` is
`a_pq(l / w + 1)` when `l = w d` with `d + 1 ≤ φ(pq)`, and `0` otherwise. -/
lemma psi_term (l : ℕ) (hl : l + (q + p - 1) * r + w < p * q * r) :
    (psi (p * q * r)).coeff ((s * l + ((q + p - 1) * r + 1)) % (p * q * r))
      = if w ∣ l ∧ l / w + 1 ≤ (p * q).totient
        then (cyclotomic (p * q) ℤ).coeff (l / w + 1) else 0 := by
  have hp := H.hp; have hq := H.hq; have hr := H.hr
  have hpq := H.hpq; have hqr := H.hqr; have hgw := H.hgw; have hw := H.hw
  have hne : p ≠ q := by omega
  set n := p * q with hn
  set g := n.totient with hg
  set C := q + p - 1 with hC
  have hn0 : 0 < n := Nat.mul_pos hp.pos hq.pos
  have hr0 : 0 < r := hr.pos
  set m := n * r with hm
  have hm0 : 0 < m := Nat.mul_pos hn0 hr0
  have hgr : g < r := by
    have : g ≤ g * w := Nat.le_mul_of_pos_right g (by omega)
    omega
  have hgw' : w * g < r := by rw [mul_comm]; exact hgw
  have hp2 := hp.two_le
  have hpq1 : q + p ≤ n := by have := hq.two_le; rw [hn]; nlinarith
  have hCr : C * r + r ≤ m := by
    rw [hm, ← Nat.succ_mul]; exact Nat.mul_le_mul_right r (by omega)
  set z := (s * l + (C * r + 1)) % m with hz
  have hzm : z < m := Nat.mod_lt _ hm0
  -- casts in `ZMod m`
  have hwr : (w : ZMod m) * r = r := by
    have h1 := Nat.div_add_mod w n
    rw [H.hwn] at h1
    have h2 : ((w * r : ℕ) : ZMod m) = ((m * (w / n) + r : ℕ) : ZMod m) := by
      congr 1
      rw [hm]; nth_rewrite 1 [← h1]; ring
    push_cast at h2
    rw [h2, ZMod.natCast_self, zero_mul, zero_add]
  have hsw : (s : ZMod m) * w = 1 := by
    have h := congrArg (fun x : ℕ => (x : ZMod m)) H.hsw
    simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_one] at h
    exact h
  have hzc : (z : ZMod m) = (s : ZMod m) * l + (C * r + 1) := by
    rw [hz, ZMod.natCast_mod]; push_cast; ring
  split_ifs with hc
  · obtain ⟨⟨d, rfl⟩, hd⟩ := hc
    rw [Nat.mul_div_cancel_left d (by omega)] at hd ⊢
    have hzv : z = C * r + (d + 1) := by
      refine eq_of_cast hzm ?_ ?_
      · have : w * d ≤ w * g := Nat.mul_le_mul_left w (by omega)
        omega
      · rw [hzc]; push_cast
        linear_combination (d : ZMod m) * hsw
    rw [hzv, psi_mul_prime_split hn0 hr (r_ndvd hp hq hpq hqr hr) hgr C (by omega),
      psi_pq_coeff hp hq hne, if_pos (by omega), if_neg (by omega)]
    ring
  · set i := z / r with hi
    set e := z % r with he
    have hze : z = i * r + e := by rw [hi, he, mul_comm]; exact (Nat.div_add_mod z r).symm
    have hin : i < n := by rw [hi]; exact (Nat.div_lt_iff_lt_mul hr0).2 hzm
    have her : e < r := Nat.mod_lt _ hr0
    rw [hze, psi_mul_prime_split hn0 hr (r_ndvd hp hq hpq hqr hr) hgr i her]
    by_contra hnz
    have heg : e ≤ g := by
      by_contra h
      rw [coeff_eq_zero_of_natDegree_lt (p := cyclotomic n ℤ) (by rw [natDegree_cyclotomic]; omega),
        zero_mul] at hnz
      exact hnz rfl
    have hiC : i ≤ C := by
      by_contra h
      rw [psi_pq_coeff hp hq hne, if_neg (by omega), if_neg (by omega)] at hnz
      simp at hnz
    have hwe : w * e ≤ w * g := Nat.mul_le_mul_left w heg
    have hir : i * r ≤ C * r := Nat.mul_le_mul_right r hiC
    have hAB : i * r + w * e = l + C * r + w := by
      have hA : i * r + w * e < m := lt_of_le_of_lt (add_le_add hir hwe) (by omega)
      refine eq_of_cast hA (by omega) ?_
      have h1 : ((i * r + w * e : ℕ) : ZMod m) = (w : ZMod m) * (z : ZMod m) := by
        rw [hze]; push_cast
        linear_combination (-(i : ZMod m)) * hwr
      have h2 : (w : ZMod m) * (z : ZMod m) = ((l + C * r + w : ℕ) : ZMod m) := by
        rw [hzc]; push_cast
        linear_combination (l : ZMod m) * hsw + (C : ZMod m) * hwr
      rw [h1, h2]
    have hiC' : i = C := by
      by_contra h
      have : i * r + r ≤ C * r := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right r (by omega)
      omega
    rw [hiC'] at hAB
    have he1 : 1 ≤ e := by
      by_contra h
      have : e = 0 := by omega
      rw [this, mul_zero] at hAB
      omega
    apply hc
    have hl : l = w * (e - 1) := by rw [Nat.mul_sub_one]; omega
    refine ⟨⟨e - 1, hl⟩, ?_⟩
    rw [hl, Nat.mul_div_cancel_left _ (by omega)]
    omega

end Base

namespace Hyp

variable (H : Hyp p q r s w t a)
include H

lemma totient_eq : (p * q).totient = (p - 1) * (q - 1) := H.toBase.totient_eq

lemma n_lt_w : p * q < w := H.toBase.n_lt_w

/-- The bounds used below, in one place. -/
lemma bounds : q ≤ (p * q).totient ∧ q * w + t < r ∧ q + p + 1 ≤ p * q ∧ t < w := by
  have hg := H.totient_eq
  have hp3 := H.hp3
  have hpq := H.hpq
  have hnw := H.n_lt_w
  have hgw := H.hgw
  have htp := H.htp
  have hq5 : 5 ≤ q := by
    have := H.hq.two_le
    rcases Nat.lt_or_ge q 5 with h | h
    · interval_cases q <;> first | omega | exact absurd H.hq (by decide)
    · exact h
  have h2 : 2 * (q - 1) ≤ (p - 1) * (q - 1) := Nat.mul_le_mul_right _ (by omega)
  have hpq' : p < p * q := by nlinarith
  refine ⟨by omega, ?_, by nlinarith, by omega⟩
  have h3 : 2 * (q - 1) * w ≤ (p * q).totient * w := by rw [hg]; exact Nat.mul_le_mul_right _ h2
  have h4 : q * w + w ≤ 2 * (q - 1) * w := by
    have : q + 1 ≤ 2 * (q - 1) := by omega
    nlinarith
  omega

/-- `k - w d` lies in the class of `a - (d + 1)` modulo `pq`. -/
lemma cast_row {d : ℕ} (hd : w * d ≤ r + (q - 1) * w + t) :
    (((r + (q - 1) * w + t - w * d : ℕ)) : ZMod (p * q)) = (a : ZMod (p * q)) - ((d + 1 : ℕ) : ZMod (p * q)) := by
  have hq1 : 1 ≤ q := H.hq.one_lt.le
  have hw1 : (w : ZMod (p * q)) = 1 := by
    rw [← ZMod.natCast_mod, H.hwn, Nat.cast_one]
  have ha : ((r + q + t : ℕ) : ZMod (p * q)) = a := by
    rw [← ZMod.natCast_mod, H.hra]
  rw [eq_sub_iff_add_eq, ← ha, Nat.cast_sub hd]
  push_cast
  rw [hw1, Nat.cast_sub hq1]
  push_cast
  ring

/-- **Theorem 4A.4c, the coefficient.** Under `Hyp`, the coefficient of `Φ_{pqrs}` at
`s (r + (q - 1) w + t) + (q + p - 1) r + 1` is `3`. -/
theorem coeff_eq_three :
    (cyclotomic (p * q * r * s) ℤ).coeff
      (s * (r + (q - 1) * w + t) + ((q + p - 1) * r + 1)) = 3 := by
  obtain ⟨hqg, hqw, hpq1, htw⟩ := H.bounds
  have hp := H.hp; have hq := H.hq; have hr := H.hr; have hs := H.hs
  have hpq := H.hpq; have hqr := H.hqr; have hgw := H.hgw; have hw := H.hw
  have htp := H.htp; have ha := H.ha
  have hp2 := hp.two_le
  have hne : p ≠ q := by omega
  have hn2 : 2 ≤ p * q := two_le_mul2 hp hq
  set n := p * q with hn
  set g := n.totient with hg
  set k := r + (q - 1) * w + t with hk
  have hgr : g < r := by
    have : g ≤ g * w := Nat.le_mul_of_pos_right g (by omega)
    omega
  have hgw' : w * g < r := by rw [mul_comm]; exact hgw
  have hqw' : (q - 1) * w + w ≤ q * w := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right w (by omega)
  have hrm : (q + p - 1) * r + 1 < n * r := by
    have : (q + p - 1) * r + r ≤ n * r := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right r (by omega)
    have := hr.pos
    omega
  have hys : (q + p - 1) * r + 1 < s := lt_trans hrm H.hms
  have hsdiv : ¬ s ∣ n * r := fun h => absurd (Nat.le_of_dvd (Nat.mul_pos (by omega) hr.pos) h)
    (not_le.2 H.hms)
  have hkB : k + (q + p - 1) * r + w < n * r := by
    have : (q + p - 1) * r + 2 * r ≤ n * r := by
      rw [← add_mul]; exact Nat.mul_le_mul_right r (by omega)
    omega
  rw [class_formula (two_le_mul3 hp hq hr) hs hsdiv k _ hys]
  -- reflect the sum and read off the surviving terms
  rw [← sum_range_reflect]
  have hC : ∑ j ∈ range (k + 1), (cyclotomic (n * r) ℤ).coeff (k + 1 - 1 - j)
        * (psi (n * r)).coeff ((s * (k - (k + 1 - 1 - j)) + ((q + p - 1) * r + 1)) % (n * r))
      = ∑ d ∈ range g, (cyclotomic (n * r) ℤ).coeff (k - w * d)
          * (cyclotomic n ℤ).coeff (d + 1) := by
    have h1 : ∀ l ∈ range (k + 1), (cyclotomic (n * r) ℤ).coeff (k + 1 - 1 - l)
        * (psi (n * r)).coeff ((s * (k - (k + 1 - 1 - l)) + ((q + p - 1) * r + 1)) % (n * r))
        = if w ∣ l ∧ l / w + 1 ≤ g then
            (cyclotomic (n * r) ℤ).coeff (k - l) * (cyclotomic n ℤ).coeff (l / w + 1) else 0 := by
      intro l hl
      have hlk : l ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hl)
      rw [show k + 1 - 1 - l = k - l by omega, show k - (k - l) = l by omega,
        H.toBase.psi_term l (by rw [← hn]; omega)]
      split_ifs <;> ring
    rw [sum_congr rfl h1, ← sum_filter]
    have hinj : Set.InjOn (fun d => w * d) (range g : Set ℕ) := fun x _ y _ h =>
      Nat.eq_of_mul_eq_mul_left (by omega) h
    have hset : (range (k + 1)).filter (fun l => w ∣ l ∧ l / w + 1 ≤ g)
        = (range g).image (fun d => w * d) := by
      ext l
      simp only [mem_filter, mem_range, mem_image]
      constructor
      · rintro ⟨-, ⟨d, rfl⟩, hd⟩
        rw [Nat.mul_div_cancel_left d (by omega)] at hd
        exact ⟨d, by omega, rfl⟩
      · rintro ⟨d, hd, rfl⟩
        have : w * d < w * g := Nat.mul_lt_mul_of_pos_left hd (by omega)
        refine ⟨by omega, ⟨d, rfl⟩, ?_⟩
        rw [Nat.mul_div_cancel_left d (by omega)]
        omega
    rw [hset, sum_image hinj]
    refine sum_congr rfl fun d _ => ?_
    rw [Nat.mul_div_cancel_left d (by omega)]
  rw [hC]
  have hwd : ∀ d, d < g → w * d ≤ k := fun d hd => by
    have : w * d < w * g := Nat.mul_lt_mul_of_pos_left hd (by omega)
    omega
  have hΨ : ∀ d, d < g → (psi n).coeff ((k - w * d) % n) = Ψ n (a - ((d + 1 : ℕ) : ZMod n)) := by
    intro d hd
    rw [Ψ, ← H.cast_row (hwd d hd), ZMod.val_natCast]
  -- the rows
  have hrow1 : ∀ d, d < q → (cyclotomic (n * r) ℤ).coeff (k - w * d)
      = - Ψ n (a - ((d + 1 : ℕ) : ZMod n)) + (psi n).coeff (q + t - 1 - d) := by
    intro d hd
    have hdw : (q - 1 - d) * w + d * w = (q - 1) * w := by rw [← add_mul]; congr 1; omega
    have hx : (q - 1 - d) * w + t < r := by
      have : (q - 1 - d) * w ≤ (q - 1) * w := Nat.mul_le_mul_right w (by omega)
      omega
    have hkx : k - w * d = r + ((q - 1 - d) * w + t) := by
      rw [mul_comm w d]; omega
    rw [hkx, apqr_row_one hp hq hr hpq hqr hx, ← hkx, hΨ d (by omega)]
    congr 2
    have hmod : (q - 1 - d) * w + t ≡ (q - 1 - d) * 1 + t [MOD n] :=
      Nat.ModEq.add_right t (Nat.ModEq.mul_left _ (by rw [Nat.ModEq, H.hwn, Nat.mod_eq_of_lt (by omega)]))
    rw [hmod, mul_one, Nat.mod_eq_of_lt (by omega)]
    omega
  have hrow2 : ∀ d, q ≤ d → d < g → (cyclotomic (n * r) ℤ).coeff (k - w * d)
      = - Ψ n (a - ((d + 1 : ℕ) : ZMod n)) := by
    intro d hd1 hd2
    have : w * q ≤ w * d := Nat.mul_le_mul_left w hd1
    rw [apqr_lt_r hp hq hr hpq hqr (by rw [mul_comm w q] at this; omega), hΨ d hd2]
  have hsum : ∑ d ∈ range g, (cyclotomic (n * r) ℤ).coeff (k - w * d) * (cyclotomic n ℤ).coeff (d + 1)
      = ∑ d ∈ range q, (cyclotomic n ℤ).coeff (d + 1) * (psi n).coeff (q + t - 1 - d)
        - ∑ d ∈ range g, (cyclotomic n ℤ).coeff (d + 1) * Ψ n (a - ((d + 1 : ℕ) : ZMod n)) := by
    rw [← sum_range_add_sum_Ico _ hqg, ← sum_range_add_sum_Ico _ hqg]
    have e1 : ∑ d ∈ range q, (cyclotomic (n * r) ℤ).coeff (k - w * d) * (cyclotomic n ℤ).coeff (d + 1)
        = ∑ d ∈ range q, (cyclotomic n ℤ).coeff (d + 1) * (psi n).coeff (q + t - 1 - d)
          - ∑ d ∈ range q, (cyclotomic n ℤ).coeff (d + 1) * Ψ n (a - ((d + 1 : ℕ) : ZMod n)) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun d hd => ?_
      rw [hrow1 d (mem_range.1 hd)]; ring
    have e2 : ∑ d ∈ Ico q g, (cyclotomic (n * r) ℤ).coeff (k - w * d) * (cyclotomic n ℤ).coeff (d + 1)
        = - ∑ d ∈ Ico q g, (cyclotomic n ℤ).coeff (d + 1) * Ψ n (a - ((d + 1 : ℕ) : ZMod n)) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun d hd => ?_
      rw [mem_Ico] at hd
      rw [hrow2 d hd.1 hd.2]; ring
    rw [e1, e2]; ring
  have hcyc := cyclic hn2 (a : ZMod n)
  rw [sum_range_succ', cyclotomic_coeff_zero ℤ hn2, one_mul, Nat.cast_zero, sub_zero, Ψ,
    ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : a < n), psi_pq_coeff hp hq hne,
    if_neg (by have := H.ha; omega), if_pos H.ha] at hcyc
  have hfirst := first_sum hp hq hpq H.ht1 H.htp H.hpt
  rw [hsum, hfirst]
  linarith

end Hyp

namespace Base

variable (H : Base p q r s w)
include H

/-- **Proposition 4A.4e with `e₀ = 1`, `D = g - 1`.** With `g = φ(pq)`, `c₀ < w` and
`K + q + p + 1 ≤ pq`, the coefficient of `Φ_pqrs` at `s k + (q + p - 1) r + 1`,
`k = K r + (g - 1) w + c₀`, equals the coefficient of `Φ_pqr` at `k + 1`. -/
theorem coeff_band {K c0 : ℕ} (hc0 : c0 < w) (hK : K + q + p + 1 ≤ p * q) :
    (cyclotomic (p * q * r * s) ℤ).coeff
        (s * (K * r + ((p * q).totient - 1) * w + c0) + ((q + p - 1) * r + 1))
      = (cyclotomic (p * q * r) ℤ).coeff (K * r + ((p * q).totient - 1) * w + c0 + 1) := by
  have hp := H.hp; have hq := H.hq; have hr := H.hr; have hs := H.hs
  have hpq := H.hpq; have hqr := H.hqr; have hgw := H.hgw; have hw := H.hw
  have hnw := H.n_lt_w
  have hp2 := hp.two_le
  have hne : p ≠ q := by omega
  have hn2 : 2 ≤ p * q := two_le_mul2 hp hq
  set n := p * q with hn
  set g := n.totient with hg
  have hg1 : 1 ≤ g := Nat.totient_pos.2 (by omega)
  set k := K * r + (g - 1) * w + c0 with hk
  have hgr : g < r := by
    have : g ≤ g * w := Nat.le_mul_of_pos_right g (by omega)
    omega
  have hgw1 : (g - 1) * w + w = g * w := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hg1]
  have hcr : (g - 1) * w + c0 + 1 < r := by omega
  have hwr : w < r := by
    have : w ≤ g * w := Nat.le_mul_of_pos_left w hg1
    omega
  have hkB : k + (q + p - 1) * r + w < n * r := by
    have : K * r + (q + p - 1) * r + 2 * r ≤ n * r := by
      rw [← add_mul, ← add_mul]; exact Nat.mul_le_mul_right r (by omega)
    omega
  have hrm : (q + p - 1) * r + 1 < n * r := by
    have : (q + p - 1) * r + r ≤ n * r := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right r (by omega)
    have := hr.pos
    omega
  have hys : (q + p - 1) * r + 1 < s := lt_trans hrm H.hms
  have hsdiv : ¬ s ∣ n * r := fun h => absurd (Nat.le_of_dvd (Nat.mul_pos (by omega) hr.pos) h)
    (not_le.2 H.hms)
  have hrdiv := r_ndvd hp hq hpq hqr hr
  rw [class_formula (two_le_mul3 hp hq hr) hs hsdiv k _ hys, ← sum_range_reflect]
  have hC : ∑ j ∈ range (k + 1), (cyclotomic (n * r) ℤ).coeff (k + 1 - 1 - j)
        * (psi (n * r)).coeff ((s * (k - (k + 1 - 1 - j)) + ((q + p - 1) * r + 1)) % (n * r))
      = ∑ d ∈ range g, (cyclotomic (n * r) ℤ).coeff (k - w * d)
          * (cyclotomic n ℤ).coeff (d + 1) := by
    have h1 : ∀ l ∈ range (k + 1), (cyclotomic (n * r) ℤ).coeff (k + 1 - 1 - l)
        * (psi (n * r)).coeff ((s * (k - (k + 1 - 1 - l)) + ((q + p - 1) * r + 1)) % (n * r))
        = if w ∣ l ∧ l / w + 1 ≤ g then
            (cyclotomic (n * r) ℤ).coeff (k - l) * (cyclotomic n ℤ).coeff (l / w + 1) else 0 := by
      intro l hl
      have hlk : l ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hl)
      rw [show k + 1 - 1 - l = k - l by omega, show k - (k - l) = l by omega,
        H.psi_term l (by rw [← hn]; omega)]
      split_ifs <;> ring
    rw [sum_congr rfl h1, ← sum_filter]
    have hinj : Set.InjOn (fun d => w * d) (range g : Set ℕ) := fun x _ y _ h =>
      Nat.eq_of_mul_eq_mul_left (by omega) h
    have hset : (range (k + 1)).filter (fun l => w ∣ l ∧ l / w + 1 ≤ g)
        = (range g).image (fun d => w * d) := by
      ext l
      simp only [mem_filter, mem_range, mem_image]
      constructor
      · rintro ⟨-, ⟨d, rfl⟩, hd⟩
        rw [Nat.mul_div_cancel_left d (by omega)] at hd
        exact ⟨d, by omega, rfl⟩
      · rintro ⟨d, hd, rfl⟩
        have : w * d ≤ (g - 1) * w := by rw [mul_comm]; exact Nat.mul_le_mul_right w (by omega)
        refine ⟨by omega, ⟨d, rfl⟩, ?_⟩
        rw [Nat.mul_div_cancel_left d (by omega)]
        omega
    rw [hset, sum_image hinj]
    refine sum_congr rfl fun d _ => ?_
    rw [Nat.mul_div_cancel_left d (by omega)]
  rw [hC]
  -- the band formula
  have hw1 : (w : ZMod n) = 1 := by rw [← ZMod.natCast_mod, H.hwn, Nat.cast_one]
  set c : ℕ → ZMod n := fun j => ((r * (K - j) + ((g - 1) * w + c0 + 1) : ℕ) : ZMod n) with hcdef
  have hband : ∀ x, x < r → (cyclotomic (n * r) ℤ).coeff (r * K + x)
      = - ∑ j ∈ range (K + 1), (cyclotomic n ℤ).coeff j * Ψ n ((r * (K - j) + x : ℕ) : ZMod n) := by
    intro x hx
    rw [class_formula hn2 hr hrdiv K x hx]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [Ψ, ZMod.val_natCast]
  have hterm : ∀ d, d < g → (cyclotomic (n * r) ℤ).coeff (k - w * d)
      = - ∑ j ∈ range (K + 1), (cyclotomic n ℤ).coeff j * Ψ n (c j - ((d + 1 : ℕ) : ZMod n)) := by
    intro d hd
    have hdw : (g - 1 - d) * w + d * w = (g - 1) * w := by rw [← add_mul]; congr 1; omega
    have hx : (g - 1 - d) * w + c0 < r := by
      have : (g - 1 - d) * w ≤ (g - 1) * w := Nat.mul_le_mul_right w (by omega)
      omega
    have hkx : k - w * d = r * K + ((g - 1 - d) * w + c0) := by
      rw [mul_comm w d, mul_comm r K]; omega
    rw [hkx, hband _ hx]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    congr 2
    rw [hcdef]
    simp only
    rw [eq_sub_iff_add_eq]
    push_cast
    rw [Nat.cast_sub (by omega : d ≤ g - 1), Nat.cast_sub hg1, hw1]
    push_cast
    ring
  have hlast : (cyclotomic (n * r) ℤ).coeff (k + 1)
      = - ∑ j ∈ range (K + 1), (cyclotomic n ℤ).coeff j * Ψ n (c j) := by
    rw [show k + 1 = r * K + ((g - 1) * w + c0 + 1) by rw [hk]; ring, hband _ hcr]
  rw [hlast, sum_congr rfl fun d hd => by rw [hterm d (mem_range.1 hd)]]
  simp only [neg_mul, sum_neg_distrib, neg_neg, sum_mul]
  rw [sum_comm]
  have hcyc : ∀ j, ∑ d ∈ range g, (cyclotomic n ℤ).coeff (d + 1) * Ψ n (c j - ((d + 1 : ℕ) : ZMod n))
      = - Ψ n (c j) := by
    intro j
    have h := cyclic hn2 (c j)
    rw [sum_range_succ', cyclotomic_coeff_zero ℤ hn2, one_mul, Nat.cast_zero, sub_zero] at h
    linarith
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [show -((cyclotomic n ℤ).coeff j * Ψ n (c j)) = (cyclotomic n ℤ).coeff j * (-Ψ n (c j)) by ring,
    ← hcyc j, mul_sum]
  refine sum_congr rfl fun d _ => ?_
  ring

/-- **Corollary 4A.4f, `s w ≡ 1`.** Every coefficient of `Φ_pqr` of absolute value at least `2`
is a coefficient of `Φ_pqrs` (through `coeff_band`), so `A(pqr) ≤ A(pqrs)`. -/
theorem height_le (l0 : ℕ) :
    ∃ N, |(cyclotomic (p * q * r) ℤ).coeff l0| ≤ |(cyclotomic (p * q * r * s) ℤ).coeff N| := by
  have hp := H.hp; have hq := H.hq; have hr := H.hr; have hs := H.hs
  have hpq := H.hpq; have hqr := H.hqr; have hgw := H.hgw; have hw := H.hw
  have hnw := H.n_lt_w
  have hp2 := hp.two_le
  have hne : p ≠ q := by omega
  have hn2 : 2 ≤ p * q := two_le_mul2 hp hq
  have hm2 : 2 ≤ p * q * r := two_le_mul3 hp hq hr
  by_cases hsmall : |(cyclotomic (p * q * r) ℤ).coeff l0| ≤ 1
  · refine ⟨0, ?_⟩
    rw [cyclotomic_coeff_zero ℤ (by have := H.hms; nlinarith)]
    simpa using hsmall
  push_neg at hsmall
  have hgpq : (p - 1) * (q - 1) + p + q = p * q + 1 := by
    zify [hp.one_lt.le, hq.one_lt.le]; ring
  have htot := H.totient_eq
  set n := p * q with hn
  set g := n.totient with hg
  have hg1 : 1 ≤ g := Nat.totient_pos.2 (by omega)
  have hgr : g < r := by
    have : g ≤ g * w := Nat.le_mul_of_pos_right g (by omega)
    omega
  have hrdiv := r_ndvd hp hq hpq hqr hr
  have hrow0 : ∀ x, x < r → |(cyclotomic (n * r) ℤ).coeff x| ≤ 1 := by
    intro x hx
    rw [apqr_lt_r hp hq hr hpq hqr hx, psi_pq_coeff hp hq hne]
    split_ifs <;> simp
  set K := l0 / r with hKdef
  set κ := l0 % r with hκdef
  have hl0 : l0 = r * K + κ := (Nat.div_add_mod l0 r).symm
  have hκr : κ < r := Nat.mod_lt _ hr.pos
  have hK1 : 1 ≤ K := by
    by_contra h
    have : K = 0 := Nat.lt_one_iff.mp (not_le.mp h)
    rw [hl0, this, mul_zero, zero_add] at hsmall
    exact absurd (hrow0 κ hκr) (not_le.2 hsmall)
  have hφm : (n * r).totient = g * (r - 1) := by
    rw [Nat.totient_mul ((Nat.Prime.coprime_iff_not_dvd hr).2 hrdiv).symm, Nat.totient_prime hr]
  have hK2 : K + 2 ≤ g := by
    by_contra h
    have hKg : g - 1 ≤ K := by omega
    have hl0g : (g - 1) * r ≤ l0 := by
      rw [hl0]; have := Nat.mul_le_mul_right r hKg; rw [mul_comm r K]; omega
    by_cases hbig : (n * r).totient < l0
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_cyclotomic]; exact hbig)] at hsmall
      simp at hsmall
    · push_neg at hbig
      rw [← Quinary.Column.cyclotomic_coeff_symm hm2 hbig] at hsmall
      have h1 : (g - 1) * r + r = g * r := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hg1]
      have h2 : g * (r - 1) + g = g * r := by
        rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hr.one_lt.le]
      exact absurd (hrow0 _ (by rw [hφm] at hbig ⊢; omega)) (not_le.2 hsmall)
  have hK : K + q + p + 1 ≤ n := by omega
  -- move `κ` into `[(g - 1) w + 1, g w)` within its class modulo `n`
  set A := (g - 1) * w + 1 with hA
  set c0 := (κ + n - A % n) % n with hc0
  have hc0n : c0 < n := Nat.mod_lt _ (by omega)
  have hgw1 : (g - 1) * w + w = g * w := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hg1]
  have hAc : A + c0 < r := by omega
  have hcast : ((A + c0 : ℕ) : ZMod n) = (κ : ZMod n) := by
    have hAn : A % n ≤ κ + n := by have := Nat.mod_lt A (by omega : 0 < n); omega
    rw [Nat.cast_add, hc0, ZMod.natCast_mod, Nat.cast_sub hAn, ZMod.natCast_mod]
    push_cast
    rw [ZMod.natCast_self]
    ring
  have hper : (cyclotomic (n * r) ℤ).coeff (r * K + κ)
      = (cyclotomic (n * r) ℤ).coeff (r * K + (A + c0)) := by
    rw [class_formula hn2 hr hrdiv K κ hκr, class_formula hn2 hr hrdiv K _ hAc]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    congr 2
    rw [← ZMod.natCast_eq_natCast_iff']
    push_cast
    have hcast' : (A : ZMod n) + c0 = κ := by exact_mod_cast hcast
    rw [hcast']
  refine ⟨s * (K * r + (g - 1) * w + c0) + ((q + p - 1) * r + 1), le_of_eq ?_⟩
  rw [H.coeff_band (by omega) hK, hl0, hper]
  congr 2
  rw [hA]; ring

end Base

/-- **The class `s w ≡ -1`.** It is reflected to a prime `s' ≡ -s (mod pqr)`, which is in the
setting `Base`, and the coefficients of `Φ_pqrs` are those of `Φ_pqrs'` up to sign. -/
lemma exists_reflect (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hp3 : 3 ≤ p) (hpq : p < q) (hqr : q < r) (hms : p * q * r < s) (hw : 2 ≤ w)
    (hwn : w % (p * q) = 1) (hgw : (p * q).totient * w < r)
    (h1 : (s * w) % (p * q * r) = p * q * r - 1) :
    ∃ s', Base p q r s' w ∧ ∀ N, ∃ N', (cyclotomic (p * q * r * s) ℤ).coeff N'
      = - (cyclotomic (p * q * r * s') ℤ).coeff N := by
  set m := p * q * r with hm
  have hm2 : 2 ≤ m := two_le_mul3 hp hq hr
  have hcop : Nat.Coprime s m := (Nat.Prime.coprime_iff_not_dvd hs).2
    (fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega))
  have hcopZ : IsCoprime (-(s : ℤ)) (m : ℤ) := (Nat.isCoprime_iff_coprime.2 hcop).neg_left
  obtain ⟨s', hs'm, hs', hmodZ⟩ := Nat.forall_exists_prime_gt_and_zmodEq m
    (by omega : m ≠ 0) hcopZ
  have hmod : (s' : ZMod m) = -(s : ZMod m) := by
    have := (ZMod.intCast_eq_intCast_iff _ _ m).2 hmodZ
    push_cast at this
    exact this
  have hsw1 : (s * w : ZMod m) = -1 := by
    have h := congrArg (fun x : ℕ => (x : ZMod m)) h1
    simp only [ZMod.natCast_mod] at h
    push_cast at h
    rw [h, Nat.cast_sub (by omega), ZMod.natCast_self]
    simp
  have h1' : (s' * w) % m = 1 := by
    have : ((s' * w : ℕ) : ZMod m) = ((1 : ℕ) : ZMod m) := by
      push_cast
      rw [hmod]
      linear_combination (-1 : ZMod m) * hsw1
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega : 1 < m)] at this
    exact this
  refine ⟨s', Base.mk hp hq hr hs' hp3 hpq hqr hs'm hw hwn hgw h1', fun N => ?_⟩
  have hdiv : ∀ {x : ℕ}, m < x → ¬ x ∣ m := fun hxm h =>
    absurd (Nat.le_of_dvd (by omega) h) (by omega)
  have hsum : (s' + s) % m = 0 := by
    apply Nat.mod_eq_zero_of_dvd
    have h := Int.ModEq.dvd hmodZ.symm
    rw [sub_neg_eq_add] at h
    exact_mod_cast h
  exact KaplanReflect.exists_coeff_reflect hm2 hs' hs (hdiv hs'm) (hdiv hms) hsum hs'm hms N

/-- **Theorem 4A.4c.** Let `3 ≤ p < q < r < s` be primes, `w ≥ 2` with `w ≡ 1 (mod pq)` and
`φ(pq) w < r`, and `pqr < s` with `s w ≡ ±1 (mod pqr)`. If `r ≡ a - q - t (mod pq)` with
`a < p`, `1 ≤ t < p` and `p ∤ q + t`, then `Φ_{pqrs}` has a coefficient `±3`. -/
theorem three_le_height (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hp3 : 3 ≤ p) (hpq : p < q) (hqr : q < r) (hms : p * q * r < s) (hw : 2 ≤ w)
    (hwn : w % (p * q) = 1) (hgw : (p * q).totient * w < r)
    (hsw : (s * w) % (p * q * r) = 1 ∨ (s * w) % (p * q * r) = p * q * r - 1)
    (ht1 : 1 ≤ t) (htp : t < p) (hpt : ¬ p ∣ q + t) (ha : a < p)
    (hra : (r + q + t) % (p * q) = a) :
    ∃ N, 3 ≤ |(cyclotomic (p * q * r * s) ℤ).coeff N| := by
  rcases hsw with h1 | h1
  · exact ⟨_, by rw [(Hyp.mk (Base.mk hp hq hr hs hp3 hpq hqr hms hw hwn hgw h1) ht1 htp
      hpt ha hra).coeff_eq_three]; norm_num⟩
  · obtain ⟨s', B', hrefl⟩ := exists_reflect hp hq hr hs hp3 hpq hqr hms hw hwn hgw h1
    obtain ⟨N', hN'⟩ := hrefl (s' * (r + (q - 1) * w + t) + ((q + p - 1) * r + 1))
    refine ⟨N', ?_⟩
    rw [hN', (Hyp.mk B' ht1 htp hpt ha hra).coeff_eq_three]
    norm_num

/-- **Corollary 4A.4f.** In the setting of §4A.4 with `s w ≡ ±1 (mod pqr)`, every coefficient
of `Φ_pqr` is matched in absolute value by a coefficient of `Φ_pqrs`: `A(pqr) ≤ A(pqrs)`. -/
theorem height_le_height (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hp3 : 3 ≤ p) (hpq : p < q) (hqr : q < r) (hms : p * q * r < s) (hw : 2 ≤ w)
    (hwn : w % (p * q) = 1) (hgw : (p * q).totient * w < r)
    (hsw : (s * w) % (p * q * r) = 1 ∨ (s * w) % (p * q * r) = p * q * r - 1) (l : ℕ) :
    ∃ N, |(cyclotomic (p * q * r) ℤ).coeff l| ≤ |(cyclotomic (p * q * r * s) ℤ).coeff N| := by
  rcases hsw with h1 | h1
  · exact (Base.mk hp hq hr hs hp3 hpq hqr hms hw hwn hgw h1).height_le l
  · obtain ⟨s', B', hrefl⟩ := exists_reflect hp hq hr hs hp3 hpq hqr hms hw hwn hgw h1
    obtain ⟨N, hN⟩ := B'.height_le l
    obtain ⟨N', hN'⟩ := hrefl N
    exact ⟨N', by rw [hN', abs_neg]; exact hN⟩

end Main

end Quinary.Window
