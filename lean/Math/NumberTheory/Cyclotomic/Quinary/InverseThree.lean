import Math.NumberTheory.Cyclotomic.Quinary.InverseOther

/-!
# The inverses of three and four, every `q`

For `d = 3` the condition `3p < 2q` of `not_flat_inv_step` can be dropped. Below it
(`q ≤ 2p`) one short window always has value `±2`, read off the residues of `p` and `q`
modulo `3`:
* `p ≡ q ≡ 1`: the window `(1, q]` holds the two positive terms `p` and `q`;
* `p ≡ q ≡ 2`: the window `[0, q]` holds `p` and `q`;
* `p ≡ 2`, `q ≡ 1`: the window `(1, 2p]` holds `q` and `2p`;
* `p ≡ 1`, `q ≡ 2`: the window `(0, 2p + 1]` holds the negative terms `q + 1` and `2p + 1`.
-/

open Polynomial Finset

namespace Quinary

namespace InvVar

open InvSample

section Three

variable {p q r s : ℕ} [Fact p.Prime]

lemma J_of_nat {d X c v m m' : ℕ} (hd : ((d : ℕ) : ZMod p) ≠ 0) (hv : v < p)
    (h : X + p * m = c + v * d + p * m') : J p d X c = v := by
  apply J_eq hd hv
  have := congrArg (fun n : ℕ => (n : ZMod p)) h
  push_cast at this
  rw [ZMod.natCast_self] at this
  linear_combination this

lemma three_ne (hp5 : 5 ≤ p) : ((3 : ℕ) : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h; have := Nat.le_of_dvd (by norm_num) h; omega

/-- `p ≡ q ≡ 1 (mod 3)`. -/
lemma three_A (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hp5 : 5 ≤ p) {P Q : ℕ}
    (hP : p = 3 * P + 1) (hQ : q = 3 * Q + 1) (hq2 : q ≤ 2 * p) : Wn p q 3 q Q = 2 := by
  have hd := three_ne hp5
  unfold Wn
  rw [window_three hp hq hpq (by omega) hd (by omega) (by omega), if_pos (le_refl _),
    if_neg (by omega), Nat.sub_self]
  have h1 : J p 3 q 0 = Q - P := J_of_nat (m := 0) (m' := 1) hd (by omega) (by
    rw [hQ, hP, Nat.sub_mul]; have : P * 3 ≤ Q * 3 := by omega
    omega)
  have h2 : J p 3 q 1 = Q := J_of_nat (m := 0) (m' := 0) hd (by omega) (by omega)
  have h3 : J p 3 0 0 = 0 := J_of_nat (m := 0) (m' := 0) hd (by omega) (by omega)
  have h4 : J p 3 0 1 = P := J_of_nat (m := 1) (m' := 0) hd (by omega) (by omega)
  unfold A
  rw [h1, h2, h3, h4, if_pos (by omega), if_neg (by omega), if_pos (by omega),
    if_neg (by omega)]
  norm_num

/-- `p ≡ q ≡ 2 (mod 3)`. -/
lemma three_B (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hp5 : 5 ≤ p) {P Q : ℕ}
    (hP : p = 3 * P + 2) (hQ : q = 3 * Q + 2) (hq2 : q ≤ 2 * p) : Wn p q 3 q p = 2 := by
  have hd := three_ne hp5
  unfold Wn
  rw [window_three hp hq hpq (by omega) hd (le_refl _) (by omega), if_pos (le_refl _),
    if_neg (by omega), Nat.sub_self]
  have h1 : J p 3 q 0 = Q - P := J_of_nat (m := 0) (m' := 1) hd (by omega) (by
    rw [Nat.sub_mul]; have : P * 3 ≤ Q * 3 := by omega
    omega)
  have h2 : J p 3 q 1 = Q + P + 1 := J_of_nat (m := 1) (m' := 0) hd (by omega) (by omega)
  have h3 : J p 3 0 0 = 0 := J_of_nat (m := 0) (m' := 0) hd (by omega) (by omega)
  have h4 : J p 3 0 1 = 2 * P + 1 := J_of_nat (m := 2) (m' := 0) hd (by omega) (by omega)
  unfold A
  rw [h1, h2, h3, h4, if_pos (by omega), if_neg (by omega), if_pos (by omega),
    if_neg (by omega)]
  norm_num

/-- `p ≡ 2`, `q ≡ 1 (mod 3)`. -/
lemma three_C (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hp5 : 5 ≤ p) {P Q : ℕ}
    (hP : p = 3 * P + 2) (hQ : q = 3 * Q + 1) (hq2 : q ≤ 2 * p) :
    Wn p q 3 (2 * p) (2 * P + 1) = 2 := by
  have hd := three_ne hp5
  unfold Wn
  rw [window_three hp hq hpq (by omega) hd (by omega) (by omega), if_pos hq2,
    if_neg (by omega)]
  have h1 : J p 3 (2 * p) 0 = 0 := J_of_nat (m := 0) (m' := 2) hd (by omega) (by ring)
  have h2 : J p 3 (2 * p) 1 = 2 * P + 1 :=
    J_of_nat (m := 0) (m' := 0) hd (by omega) (by omega)
  have h3 : J p 3 (2 * p - q) 0 = 2 * P + 1 - Q :=
    J_of_nat (m := 0) (m' := 0) hd (by omega) (by omega)
  have h4 : J p 3 (2 * p - q) 1 = 4 * P + 2 - Q :=
    J_of_nat (m := 2) (m' := 0) hd (by omega) (by omega)
  unfold A
  rw [h1, h2, h3, h4, if_pos (by omega), if_neg (by omega), if_pos (by omega),
    if_neg (by omega)]
  norm_num

/-- `p ≡ 1`, `q ≡ 2 (mod 3)`. -/
lemma three_D (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hp5 : 5 ≤ p) {P Q : ℕ}
    (hP : p = 3 * P + 1) (hQ : q = 3 * Q + 2) (hq2 : q ≤ 2 * p) (hpq1 : p + 1 < q) :
    Wn p q 3 (2 * p + 1) (2 * P + 1) = -2 := by
  have hd := three_ne hp5
  unfold Wn
  rw [window_three hp hq hpq (by omega) hd (by omega) (by omega), if_pos (by omega),
    if_neg (by omega)]
  have h1 : J p 3 (2 * p + 1) 0 = 2 * P + 1 :=
    J_of_nat (m := 0) (m' := 0) hd (by omega) (by omega)
  have h2 : J p 3 (2 * p + 1) 1 = 0 := J_of_nat (m := 0) (m' := 2) hd (by omega) (by ring)
  have h3 : J p 3 (2 * p + 1 - q) 0 = 4 * P + 1 - Q :=
    J_of_nat (m := 2) (m' := 0) hd (by omega) (by omega)
  have h4 : J p 3 (2 * p + 1 - q) 1 = 2 * P - Q :=
    J_of_nat (m := 0) (m' := 0) hd (by omega) (by omega)
  unfold A
  rw [h1, h2, h3, h4, if_neg (by omega), if_pos (by omega), if_neg (by omega),
    if_pos (by omega)]
  norm_num

/-- **The inverse of three.** For primes `5 ≤ p < q < r < s` and `t` with `3 q < r` and
`3 · deg ψ_pqrs + 1 < pqrs`: if `3 t ≡ ±1 (mod pqrs)`, then `Φ_pqrst` is not flat. Every `q`. -/
theorem not_flat_inv_three {t : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (ht : t.Prime) (hpq : p < q) (hqr : q < r) (hrs : r < s) (hp5 : 5 ≤ p)
    (hdr : 3 * q < r) (hE : 3 * (psi (p * q * r * s)).natDegree + 1 < p * q * r * s)
    (hdt : (3 * t) % (p * q * r * s) = 1 ∨ (3 * t) % (p * q * r * s) = p * q * r * s - 1) :
    ¬ ∀ x, |(cyclotomic (p * q * r * s * t) ℤ).coeff x| ≤ 1 := by
  by_cases hbig : 3 * p < 2 * q
  · exact not_flat_inv_step hp hq hr hs ht hpq hqr hrs (by norm_num) (by omega) hbig hdr hE hdt
  have hW : ∀ k z : ℕ, z < p → k + 3 * z < 3 * q → k < r → ∀ w : ℤ, (w = 2 ∨ w = -2) →
      Wn p q 3 k (p - z) = w → ¬ ∀ x, |(cyclotomic (p * q * r * s * t) ℤ).coeff x| ≤ 1 :=
    fun k z h1 h2 h3 w hw hWn =>
      not_flat_of_Wn hp hq hr hs ht hpq hqr hrs (by norm_num) (by omega) hE hdt h1 h2 h3 hw hWn
  have hpo := (Nat.Prime.eq_two_or_odd hp).resolve_left (by omega)
  have hqo := (Nat.Prime.eq_two_or_odd hq).resolve_left (by omega)
  have hp3 : p % 3 ≠ 0 := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).1 (Nat.dvd_of_mod_eq_zero h); omega
  have hq3 : q % 3 ≠ 0 := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hq).1 (Nat.dvd_of_mod_eq_zero h); omega
  have hq2 : q ≤ 2 * p := by omega
  have hpq1 : p + 1 < q := by omega
  obtain ⟨P, hP⟩ : ∃ P, p = 3 * P + p % 3 := ⟨p / 3, by omega⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, q = 3 * Q + q % 3 := ⟨q / 3, by omega⟩
  rcases (show p % 3 = 1 ∨ p % 3 = 2 by omega) with h1 | h1 <;>
    rcases (show q % 3 = 1 ∨ q % 3 = 2 by omega) with h2 | h2 <;>
    rw [h1] at hP <;> rw [h2] at hQ
  · have := three_A hp hq hpq hp5 hP hQ hq2
    exact hW q (p - Q) (by omega) (by omega) hqr 2 (Or.inl rfl)
      (by rw [show p - (p - Q) = Q by omega]; exact this)
  · have := three_D hp hq hpq hp5 hP hQ hq2 hpq1
    exact hW (2 * p + 1) (p - (2 * P + 1)) (by omega) (by omega) (by omega) (-2) (Or.inr rfl)
      (by rw [show p - (p - (2 * P + 1)) = 2 * P + 1 by omega]; exact this)
  · have := three_C hp hq hpq hp5 hP hQ hq2
    exact hW (2 * p) (p - (2 * P + 1)) (by omega) (by omega) (by omega) 2 (Or.inl rfl)
      (by rw [show p - (p - (2 * P + 1)) = 2 * P + 1 by omega]; exact this)
  · have := three_B hp hq hpq hp5 hP hQ hq2
    exact hW q 0 (by omega) (by omega) hqr 2 (Or.inl rfl)
      (by rw [Nat.sub_zero]; exact this)

end Three

/-! ### The inverse of four -/

section Four

variable {p q r s : ℕ} [Fact p.Prime]

lemma four_ne (hp5 : 5 ≤ p) : ((4 : ℕ) : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h; have := Nat.le_of_dvd (by norm_num) h; omega

/-- `p ≡ q ≡ 1 (mod 4)`: positive terms `p`, `q`. -/
lemma four_A (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hp5 : 5 ≤ p) {P Q : ℕ}
    (hP : p = 4 * P + 1) (hQ : q = 4 * Q + 1) (hq2 : q < 2 * p) : Wn p q 4 q Q = 2 := by
  have hd := four_ne hp5
  unfold Wn
  rw [window_three hp hq hpq (by omega) hd (by omega) (by omega), if_pos (le_refl _),
    if_neg (by omega), Nat.sub_self]
  have h1 : J p 4 q 0 = Q - P := J_of_nat (m := 0) (m' := 1) hd (by omega) (by
    rw [Nat.sub_mul]; have : P * 4 ≤ Q * 4 := by omega
    omega)
  have h2 : J p 4 q 1 = Q := J_of_nat (m := 0) (m' := 0) hd (by omega) (by omega)
  have h3 : J p 4 0 0 = 0 := J_of_nat (m := 0) (m' := 0) hd (by omega) (by omega)
  have h4 : J p 4 0 1 = P := J_of_nat (m := 1) (m' := 0) hd (by omega) (by omega)
  unfold A
  rw [h1, h2, h3, h4, if_pos (by omega), if_neg (by omega), if_pos (by omega),
    if_neg (by omega)]
  norm_num

/-- `p ≡ q ≡ 3 (mod 4)`: positive terms `p`, `q`. -/
lemma four_B (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hp5 : 5 ≤ p) {P Q : ℕ}
    (hP : p = 4 * P + 3) (hQ : q = 4 * Q + 3) (hq2 : q < 2 * p) : Wn p q 4 q p = 2 := by
  have hd := four_ne hp5
  unfold Wn
  rw [window_three hp hq hpq (by omega) hd (le_refl _) (by omega), if_pos (le_refl _),
    if_neg (by omega), Nat.sub_self]
  have h1 : J p 4 q 0 = Q - P := J_of_nat (m := 0) (m' := 1) hd (by omega) (by
    rw [Nat.sub_mul]; have : P * 4 ≤ Q * 4 := by omega
    omega)
  have h2 : J p 4 q 1 = Q + 2 * P + 2 := J_of_nat (m := 2) (m' := 0) hd (by omega) (by omega)
  have h3 : J p 4 0 0 = 0 := J_of_nat (m := 0) (m' := 0) hd (by omega) (by omega)
  have h4 : J p 4 0 1 = 3 * P + 2 := J_of_nat (m := 3) (m' := 0) hd (by omega) (by omega)
  unfold A
  rw [h1, h2, h3, h4, if_pos (by omega), if_neg (by omega), if_pos (by omega),
    if_neg (by omega)]
  norm_num

/-- `p ≡ 1`, `q ≡ 3 (mod 4)`, `2q ≤ 3p - 5`: negative terms `q + 1`, `3p + 1`, `2q + p + 1`
and the positive term `q + p` in `(0, 2q + p + 1]`. -/
lemma four_C (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hp5 : 5 ≤ p) {P Q : ℕ}
    (hP : p = 4 * P + 1) (hQ : q = 4 * Q + 3) (hq2 : 2 * q + 5 ≤ 3 * p) :
    Wn p q 4 (2 * q + p + 1) (2 * Q + P + 2) = -2 := by
  have hd := four_ne hp5
  unfold Wn
  rw [window_three hp hq hpq (by omega) hd (by omega) (by omega), if_pos (by omega),
    if_pos (by omega), show 2 * q + p + 1 - q = q + p + 1 by omega,
    show 2 * q + p + 1 - 2 * q = p + 1 by omega]
  have h1 : J p 4 (2 * q + p + 1) 0 = 2 * Q + P + 2 :=
    J_of_nat (m := 0) (m' := 0) hd (by omega) (by omega)
  have h2 : J p 4 (2 * q + p + 1) 1 = 2 * Q - 2 * P + 1 :=
    J_of_nat (m := 0) (m' := 3) hd (by omega) (by omega)
  have h3 : J p 4 (q + p + 1) 0 = Q + 1 := J_of_nat (m := 0) (m' := 1) hd (by omega) (by omega)
  have h4 : J p 4 (q + p + 1) 1 = Q + P + 1 :=
    J_of_nat (m := 0) (m' := 0) hd (by omega) (by omega)
  have h5 : J p 4 (p + 1) 0 = 3 * P + 1 := J_of_nat (m := 2) (m' := 0) hd (by omega) (by omega)
  have h6 : J p 4 (p + 1) 1 = 0 := J_of_nat (m := 0) (m' := 1) hd (by omega) (by omega)
  unfold A
  rw [h1, h2, h3, h4, h5, h6, if_neg (by omega), if_pos (by omega), if_pos (by omega),
    if_pos (by omega), if_neg (by omega), if_pos (by omega)]
  norm_num

/-- `p ≡ 1`, `q ≡ 3 (mod 4)`, `5p + 1 < 4q`: positive terms `2p`, `2q` in `(p + 1, 2q]`. -/
lemma four_D (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hp5 : 5 ≤ p) {P Q : ℕ}
    (hP : p = 4 * P + 1) (hQ : q = 4 * Q + 3) (hq2 : q < 2 * p) (hq3 : 5 * p + 1 < 4 * q) :
    Wn p q 4 (2 * q) (2 * Q + 1 - P) = 2 := by
  have hd := four_ne hp5
  unfold Wn
  rw [window_three hp hq hpq (by omega) hd (by omega) (by omega), if_pos (by omega),
    if_pos (le_refl _), show 2 * q - q = q by omega, Nat.sub_self]
  have h1 : J p 4 (2 * q) 0 = 2 * Q - 2 * P + 1 :=
    J_of_nat (m := 0) (m' := 2) hd (by omega) (by omega)
  have h2 : J p 4 (2 * q) 1 = 2 * Q + 1 - P := J_of_nat (m := 0) (m' := 1) hd (by omega) (by omega)
  have h3 : J p 4 q 0 = Q + P + 1 := J_of_nat (m := 1) (m' := 0) hd (by omega) (by omega)
  have h4 : J p 4 q 1 = Q + 2 * P + 1 := J_of_nat (m := 2) (m' := 0) hd (by omega) (by omega)
  have h5 : J p 4 0 0 = 0 := J_of_nat (m := 0) (m' := 0) hd (by omega) (by omega)
  have h6 : J p 4 0 1 = P := J_of_nat (m := 1) (m' := 0) hd (by omega) (by omega)
  unfold A
  rw [h1, h2, h3, h4, h5, h6, if_pos (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_pos (by omega), if_neg (by omega)]
  norm_num

/-- `p ≡ 3`, `q ≡ 1 (mod 4)`, `2q < 3p + 1`: positive terms `q`, `3p`, `2q + p` and the negative
term `q + p + 1` in `(1, 2q + p]`. -/
lemma four_E (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hp5 : 5 ≤ p) {P Q : ℕ}
    (hP : p = 4 * P + 3) (hQ : q = 4 * Q + 1) (hq2 : 2 * q < 3 * p + 1) :
    Wn p q 4 (2 * q + p) (2 * Q + P + 1) = 2 := by
  have hd := four_ne hp5
  unfold Wn
  rw [window_three hp hq hpq (by omega) hd (by omega) (by omega), if_pos (by omega),
    if_pos (by omega), show 2 * q + p - q = q + p by omega,
    show 2 * q + p - 2 * q = p by omega]
  have h1 : J p 4 (2 * q + p) 0 = 2 * Q - 2 * P - 1 :=
    J_of_nat (m := 0) (m' := 3) hd (by omega) (by omega)
  have h2 : J p 4 (2 * q + p) 1 = 2 * Q + P + 1 :=
    J_of_nat (m := 0) (m' := 0) hd (by omega) (by omega)
  have h3 : J p 4 (q + p) 0 = Q + P + 1 := J_of_nat (m := 0) (m' := 0) hd (by omega) (by omega)
  have h4 : J p 4 (q + p) 1 = Q := J_of_nat (m := 0) (m' := 1) hd (by omega) (by omega)
  have h5 : J p 4 p 0 = 0 := J_of_nat (m := 0) (m' := 1) hd (by omega) (by omega)
  have h6 : J p 4 p 1 = 3 * P + 2 := J_of_nat (m := 2) (m' := 0) hd (by omega) (by omega)
  unfold A
  rw [h1, h2, h3, h4, h5, h6, if_pos (by omega), if_neg (by omega), if_pos (by omega),
    if_pos (by omega), if_pos (by omega), if_neg (by omega)]
  norm_num

/-- `p ≡ 3`, `q ≡ 1 (mod 4)`, `5p < 4q`, `q < 2p - 1`: negative terms `2p + 1`, `2q + 1` in
`(p, 2q + 1]`. -/
lemma four_F (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hp5 : 5 ≤ p) {P Q : ℕ}
    (hP : p = 4 * P + 3) (hQ : q = 4 * Q + 1) (hq2 : q + 1 < 2 * p) (hq3 : 5 * p < 4 * q) :
    Wn p q 4 (2 * q + 1) (2 * Q - P) = -2 := by
  have hd := four_ne hp5
  unfold Wn
  rw [window_three hp hq hpq (by omega) hd (by omega) (by omega), if_pos (by omega),
    if_pos (by omega), show 2 * q + 1 - q = q + 1 by omega,
    show 2 * q + 1 - 2 * q = 1 by omega]
  have h1 : J p 4 (2 * q + 1) 0 = 2 * Q - P := J_of_nat (m := 0) (m' := 1) hd (by omega) (by omega)
  have h2 : J p 4 (2 * q + 1) 1 = 2 * Q - 2 * P - 1 :=
    J_of_nat (m := 0) (m' := 2) hd (by omega) (by omega)
  have h3 : J p 4 (q + 1) 0 = Q + 2 * P + 2 := J_of_nat (m := 2) (m' := 0) hd (by omega) (by omega)
  have h4 : J p 4 (q + 1) 1 = Q + P + 1 := J_of_nat (m := 1) (m' := 0) hd (by omega) (by omega)
  have h5 : J p 4 1 0 = P + 1 := J_of_nat (m := 1) (m' := 0) hd (by omega) (by omega)
  have h6 : J p 4 1 1 = 0 := J_of_nat (m := 0) (m' := 0) hd (by omega) (by omega)
  unfold A
  rw [h1, h2, h3, h4, h5, h6, if_neg (by omega), if_pos (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  norm_num

/-- **The inverse of four.** For primes `7 ≤ p < q < r < s` and `t` with `4 q < r` and
`4 · deg ψ_pqrs + 1 < pqrs`: if `4 t ≡ ±1 (mod pqrs)`, then `Φ_pqrst` is not flat. Every `q`. -/
theorem not_flat_inv_four {t : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (ht : t.Prime) (hpq : p < q) (hqr : q < r) (hrs : r < s) (hp7 : 7 ≤ p)
    (hdr : 4 * q < r) (hE : 4 * (psi (p * q * r * s)).natDegree + 1 < p * q * r * s)
    (hdt : (4 * t) % (p * q * r * s) = 1 ∨ (4 * t) % (p * q * r * s) = p * q * r * s - 1) :
    ¬ ∀ x, |(cyclotomic (p * q * r * s * t) ℤ).coeff x| ≤ 1 := by
  by_cases hbig : 4 * p < 2 * q
  · exact not_flat_inv_step hp hq hr hs ht hpq hqr hrs (by norm_num) (by omega) hbig hdr hE hdt
  by_cases hm : q = 2 * p - 1
  · refine not_flat_inv_row_one hp hq hr hs ht hpq hqr hrs (d := 4) (by norm_num) (by omega)
      (Or.inr ?_) hdr (by omega) hdt
    rw [hm, show 2 * p - 1 = (p - 1) + p * 1 by omega, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]
  have hW : ∀ k z : ℕ, z < p → k + 4 * z < 4 * q → k < r → ∀ w : ℤ, (w = 2 ∨ w = -2) →
      Wn p q 4 k (p - z) = w → ¬ ∀ x, |(cyclotomic (p * q * r * s * t) ℤ).coeff x| ≤ 1 :=
    fun k z h1 h2 h3 w hw hWn =>
      not_flat_of_Wn hp hq hr hs ht hpq hqr hrs (by norm_num) (by omega) hE hdt h1 h2 h3 hw hWn
  have hpo := (Nat.Prime.eq_two_or_odd hp).resolve_left (by omega)
  have hqo := (Nat.Prime.eq_two_or_odd hq).resolve_left (by omega)
  have hq2 : q < 2 * p := by omega
  obtain ⟨P, hP⟩ : ∃ P, p = 4 * P + p % 4 := ⟨p / 4, by omega⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, q = 4 * Q + q % 4 := ⟨q / 4, by omega⟩
  rcases (show p % 4 = 1 ∨ p % 4 = 3 by omega) with h1 | h1 <;>
    rcases (show q % 4 = 1 ∨ q % 4 = 3 by omega) with h2 | h2 <;>
    rw [h1] at hP <;> rw [h2] at hQ
  · have := four_A hp hq hpq (by omega) hP hQ hq2
    exact hW q (p - Q) (by omega) (by omega) hqr 2 (Or.inl rfl)
      (by rw [show p - (p - Q) = Q by omega]; exact this)
  · by_cases hc : 2 * q + 5 ≤ 3 * p
    · have := four_C hp hq hpq (by omega) hP hQ hc
      exact hW (2 * q + p + 1) (p - (2 * Q + P + 2)) (by omega) (by omega) (by omega) (-2)
        (Or.inr rfl) (by rw [show p - (p - (2 * Q + P + 2)) = 2 * Q + P + 2 by omega]; exact this)
    · have := four_D hp hq hpq (by omega) hP hQ hq2 (by omega)
      exact hW (2 * q) (p - (2 * Q + 1 - P)) (by omega) (by omega) (by omega) 2 (Or.inl rfl)
        (by rw [show p - (p - (2 * Q + 1 - P)) = 2 * Q + 1 - P by omega]; exact this)
  · by_cases hc : 2 * q < 3 * p + 1
    · have := four_E hp hq hpq (by omega) hP hQ hc
      exact hW (2 * q + p) (p - (2 * Q + P + 1)) (by omega) (by omega) (by omega) 2 (Or.inl rfl)
        (by rw [show p - (p - (2 * Q + P + 1)) = 2 * Q + P + 1 by omega]; exact this)
    · have := four_F hp hq hpq (by omega) hP hQ (by omega) (by omega)
      exact hW (2 * q + 1) (p - (2 * Q - P)) (by omega) (by omega) (by omega) (-2) (Or.inr rfl)
        (by rw [show p - (p - (2 * Q - P)) = 2 * Q - P by omega]; exact this)
  · have := four_B hp hq hpq (by omega) hP hQ hq2
    exact hW q 0 (by omega) (by omega) hqr 2 (Or.inl rfl) (by rw [Nat.sub_zero]; exact this)

end Four

end InvVar

end Quinary
