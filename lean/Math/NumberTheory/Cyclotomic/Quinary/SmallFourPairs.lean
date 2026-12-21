import Math.NumberTheory.Cyclotomic.Quinary.SmallFourFirst

/-!
# No nearby pair of centers in the lower half

Assume `PrefixFlat p q r s` and `5 ≤ p`. Put `H = (p - 1) q`. This file proves

* `no_close_pair`: for `1 ≤ j`, `2 j ≤ p - 1` and `1 ≤ k` the centers `j r` and `k s` are
  farther than `H` apart.

The proof takes a closest pair with the least `j`, evaluates two prefix coefficients at
the pair (`Pair.d_small`, `Pair.two_d`), and then a third at the three centers
`2 j r`, `j r + k s`, `2 k s` (`triple_contra`).
-/

open Polynomial Finset

namespace Quinary.SmallFour

open ElderSix

/-! ### Double sums with two or three terms -/

lemma sum2_two (f : ℕ → ℕ → ℤ) {P a0 b0 a1 b1 : ℕ} (ha0 : a0 < P) (hb0 : b0 < P)
    (ha1 : a1 < P) (hb1 : b1 < P) (hne : ¬ (a1 = a0 ∧ b1 = b0))
    (h : ∀ α β, α < P → β < P → ¬ (α = a0 ∧ β = b0) → ¬ (α = a1 ∧ β = b1) → f α β = 0) :
    ∑ α ∈ range P, ∑ β ∈ range P, f α β = f a0 b0 + f a1 b1 := by
  rw [sum2_peel f ha0 hb0,
    sum2_eq_single (fun α β => if α = a0 ∧ β = b0 then 0 else f α β) ha1 hb1]
  · rw [if_neg hne]
  · intro α β hα hβ h1
    by_cases h0 : α = a0 ∧ β = b0
    · rw [if_pos h0]
    · rw [if_neg h0]
      exact h α β hα hβ h0 h1

lemma sum2_three (f : ℕ → ℕ → ℤ) {P a0 b0 a1 b1 a2 b2 : ℕ} (ha0 : a0 < P) (hb0 : b0 < P)
    (ha1 : a1 < P) (hb1 : b1 < P) (ha2 : a2 < P) (hb2 : b2 < P)
    (h10 : ¬ (a1 = a0 ∧ b1 = b0)) (h20 : ¬ (a2 = a0 ∧ b2 = b0)) (h21 : ¬ (a2 = a1 ∧ b2 = b1))
    (h : ∀ α β, α < P → β < P → ¬ (α = a0 ∧ β = b0) → ¬ (α = a1 ∧ β = b1) →
      ¬ (α = a2 ∧ β = b2) → f α β = 0) :
    ∑ α ∈ range P, ∑ β ∈ range P, f α β = f a0 b0 + f a1 b1 + f a2 b2 := by
  rw [sum2_peel f ha0 hb0,
    sum2_two (fun α β => if α = a0 ∧ β = b0 then 0 else f α β) ha1 hb1 ha2 hb2 h21]
  · rw [if_neg h10, if_neg h20, add_assoc]
  · intro α β hα hβ h1 h2
    by_cases h0 : α = a0 ∧ β = b0
    · rw [if_pos h0]
    · rw [if_neg h0]
      exact h α β hα hβ h0 h1 h2

variable {p q r s : ℕ}

/-! ### Prefix coefficients with two or three contributing centers -/

lemma U_term_zero (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {i y c : ℕ}
    (h : y < c ∨ c + i + (p - 1) * (q - 1) < y) :
    (if c ≤ y then G p q r s i (y - c) else 0) = 0 := by
  rcases h with h | h
  · rw [if_neg (by omega)]
  · rw [if_pos (by omega)]
    exact G_high hp hq hpq (by omega)

lemma U_two (B : Base p q r s) {i y a0 b0 a1 b1 : ℕ} (ha0 : a0 < p) (hb0 : b0 < p)
    (ha1 : a1 < p) (hb1 : b1 < p) (hne : ¬ (a1 = a0 ∧ b1 = b0))
    (h0 : a0 * r + b0 * s ≤ y) (h1 : a1 * r + b1 * s ≤ y)
    (hsep : ∀ α β, α < p → β < p → ¬ (α = a0 ∧ β = b0) → ¬ (α = a1 ∧ β = b1) →
      y < α * r + β * s ∨ α * r + β * s + i + (p - 1) * (q - 1) < y) :
    U p q r s i y = G p q r s i (y - (a0 * r + b0 * s)) + G p q r s i (y - (a1 * r + b1 * s)) := by
  rw [U, sum2_two _ ha0 hb0 ha1 hb1 hne, if_pos h0, if_pos h1]
  intro α β hα hβ n0 n1
  exact U_term_zero B.hp B.hq B.pq.ne (hsep α β hα hβ n0 n1)

lemma U_three (B : Base p q r s) {i y a0 b0 a1 b1 a2 b2 : ℕ} (ha0 : a0 < p) (hb0 : b0 < p)
    (ha1 : a1 < p) (hb1 : b1 < p) (ha2 : a2 < p) (hb2 : b2 < p)
    (h10 : ¬ (a1 = a0 ∧ b1 = b0)) (h20 : ¬ (a2 = a0 ∧ b2 = b0)) (h21 : ¬ (a2 = a1 ∧ b2 = b1))
    (h0 : a0 * r + b0 * s ≤ y) (h1 : a1 * r + b1 * s ≤ y) (h2 : a2 * r + b2 * s ≤ y)
    (hsep : ∀ α β, α < p → β < p → ¬ (α = a0 ∧ β = b0) → ¬ (α = a1 ∧ β = b1) →
      ¬ (α = a2 ∧ β = b2) →
      y < α * r + β * s ∨ α * r + β * s + i + (p - 1) * (q - 1) < y) :
    U p q r s i y = G p q r s i (y - (a0 * r + b0 * s)) + G p q r s i (y - (a1 * r + b1 * s))
      + G p q r s i (y - (a2 * r + b2 * s)) := by
  rw [U, sum2_three _ ha0 hb0 ha1 hb1 ha2 hb2 h10 h20 h21, if_pos h0, if_pos h1, if_pos h2]
  intro α β hα hβ n0 n1 n2
  exact U_term_zero B.hp B.hq B.pq.ne (hsep α β hα hβ n0 n1 n2)

/-! ### Short prefixes: the semigroup of `p` and `q` -/

lemma cz_small (hp : p.Prime) (hq : q.Prime) (hlt : p < q) {z : ℕ} (hz : z < p) :
    cz p q z = 1 := by
  have hpn : p ≤ p * q := Nat.le_mul_of_pos_right p hq.pos
  rw [cz, Nat.mod_eq_of_lt (by omega), psi_pq_coeff hp hq hlt.ne, if_neg (by omega), if_pos hz]
  ring

/-- For a prefix shorter than `p`, a center contributes the coefficient of
`Φ_pq · (1 + X + ⋯ + X^{e-1})`. -/
theorem G_small (B : Base p q r s) {e : ℕ} (he1 : 1 ≤ e) (hep : e ≤ p) (x : ℕ) :
    G p q r s (e - 1) x = V p q (x + 1) - V p q (x + 1 - e) := by
  have hlt := B.pq
  have hqr := B.qr
  have hrs := B.rs
  by_cases hx : x ≤ e - 1
  · rw [G, if_pos hx, SmallFour.e, E3, if_neg (by omega : ¬ s ≤ x), sub_zero,
      show x + 1 - e = 0 by omega, V_zero, sub_zero]
    by_cases hx0 : x = 0
    · subst hx0
      rw [if_pos rfl, V_one B.hp B.hq]
    · rw [if_neg hx0, if_neg (by omega),
        V_non B.hp B.hq hlt.ne (by omega)
          (fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega))]
  · rw [G_mid (by omega), T, Wt_of_lt (z := x - r) (by omega), Wt_of_lt (z := x - s) (by omega),
      Wt_of_lt (z := x - r - s) (by omega), Wt, show x - (e - 1) = x + 1 - e by omega]
    have hterm : ∀ j ∈ Ico (x + 1 - e) (x + 1), b p q j * cz p q (x - j) = b p q j := by
      intro j hj
      rw [mem_Ico] at hj
      rw [cz_small B.hp B.hq hlt (by omega), mul_one]
    rw [sum_congr rfl hterm, sum_Ico_eq_sub _ (by omega), V, V]
    ring

/-- `V` takes values at most `1`. -/
lemma V_le_one (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (N : ℕ) : V p q N ≤ 1 := by
  by_cases h : N ≤ (p - 1) * (q - 1) + 1
  · have h1 := V_symm hp hq hpq h
    have h2 := V_nonneg hp hq hpq ((p - 1) * (q - 1) + 1 - N)
    linarith
  · rw [V_ge hp hq hpq (by omega)]

/-- The integers `j q + p a` are in the semigroup. -/
lemma V_rep (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    ∀ j, j < p → ∀ a, V p q (j * q + p * a + 1) = 1 := by
  intro j
  induction j with
  | zero =>
    intro _ a
    rw [zero_mul, zero_add]
    by_cases ha : a < q
    · rw [add_comm]; exact V_mul hp hq hpq ha
    · have h1 := pq_eq hp.pos hq.pos
      have h2 : p * q ≤ p * a := Nat.mul_le_mul_left p (by omega)
      have := hp.two_le
      exact V_ge hp hq hpq (by omega)
  | succ j ih =>
    intro hj a
    have h := V_step' hp hq hpq ((j + 1) * q + p * a)
    have hdiv : ¬ p ∣ (j + 1) * q + p * a := by
      intro hd
      have h1 : p ∣ (j + 1) * q := (Nat.dvd_add_left (Dvd.intro a rfl)).1 hd
      rcases (Nat.Prime.dvd_mul hp).1 h1 with h2 | h2
      · exact absurd (Nat.le_of_dvd (by omega) h2) (by omega)
      · exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).1 h2)
    rw [if_neg (fun hh => hdiv hh.1), add_one_mul,
      show j * q + q + p * a + 1 - q = j * q + p * a + 1 by omega, ih (by omega) a] at h
    rw [add_one_mul]
    linarith

/-- The integers `j q - p a`, `a ≥ 1`, are gaps. -/
lemma V_gap (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    ∀ j, j < p → ∀ N a, 1 ≤ a → N + p * a = j * q → V p q (N + 1) = 0 := by
  intro j
  induction j with
  | zero =>
    intro _ N a ha h
    have : p ≤ p * a := Nat.le_mul_of_pos_right p (by omega)
    have := hp.pos
    omega
  | succ j ih =>
    intro hj N a ha hN
    have h := V_step' hp hq hpq N
    have hdiv : ¬ p ∣ N := by
      intro hd
      have h1 : p ∣ (j + 1) * q := by
        rw [← hN]; exact Nat.dvd_add hd (Dvd.intro a rfl)
      rcases (Nat.Prime.dvd_mul hp).1 h1 with h2 | h2
      · exact absurd (Nat.le_of_dvd (by omega) h2) (by omega)
      · exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).1 h2)
    rw [if_neg (fun hh => hdiv hh.1)] at h
    rw [add_one_mul] at hN
    by_cases hNq : q ≤ N
    · have h2 := ih (by omega) (N - q) a ha (by omega)
      rw [show N - q + 1 = N + 1 - q by omega] at h2
      linarith
    · rw [show N + 1 - q = 0 by omega, V_zero] at h
      linarith

/-! ### Residues modulo `p` -/

lemma cast_p_sub {k : ℕ} (hk : k ≤ p) : ((p - k : ℕ) : ZMod p) = - (k : ZMod p) := by
  rw [Nat.cast_sub hk, ZMod.natCast_self, zero_sub]

lemma V_rep_mod (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {j N : ℕ} (hj : j < p)
    (hle : j * q ≤ N) (hmod : (N : ZMod p) = (j : ZMod p) * (q : ZMod p)) :
    V p q (N + 1) = 1 := by
  have h1 : ((j * q : ℕ) : ZMod p) = ((N : ℕ) : ZMod p) := by rw [hmod]; push_cast; ring
  have h2 := (Nat.modEq_iff_dvd' hle).1 ((ZMod.natCast_eq_natCast_iff _ _ _).1 h1)
  obtain ⟨a, ha⟩ := h2
  rw [show N = j * q + p * a by omega]
  exact V_rep hp hq hpq j hj a

lemma V_gap_mod (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {j x e : ℕ} (hj : j < p)
    (hlt : x < j * q + e)
    (hmod : (x : ZMod p) = (j : ZMod p) * (q : ZMod p) + (e : ZMod p)) :
    V p q (x + 1 - e) = 0 := by
  by_cases hxe : x < e
  · rw [show x + 1 - e = 0 by omega, V_zero]
  · have h0 : ((x - e : ℕ) : ZMod p) = ((j * q : ℕ) : ZMod p) := by
      rw [Nat.cast_sub (by omega), hmod]; push_cast; ring
    have h2 := (Nat.modEq_iff_dvd' (by omega : x - e ≤ j * q)).1
      ((ZMod.natCast_eq_natCast_iff _ _ _).1 h0)
    obtain ⟨a, ha⟩ := h2
    have ha1 : 1 ≤ a := by
      rcases Nat.eq_zero_or_pos a with rfl | h
      · rw [mul_zero] at ha; omega
      · exact h
    rw [show x + 1 - e = x - e + 1 by omega]
    exact V_gap hp hq hpq j hj (x - e) a ha1 (by omega)

lemma V_small (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {x : ℕ} (hx : x < q)
    (hmod : (x : ZMod p) ≠ 0) : V p q (x + 1) = 0 :=
  V_non hp hq hpq hx (fun h => hmod ((ZMod.natCast_eq_zero_iff _ _).2 h))

lemma V_small_sub (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {x e : ℕ} (hx : x < q)
    (hmod : (x : ZMod p) ≠ (e : ZMod p)) : V p q (x + 1 - e) = 0 := by
  by_cases hxe : x < e
  · rw [show x + 1 - e = 0 by omega, V_zero]
  · rw [show x + 1 - e = x - e + 1 by omega]
    refine V_non hp hq hpq (by omega) (fun h => hmod ?_)
    have h0 := (ZMod.natCast_eq_zero_iff _ _).2 h
    rw [Nat.cast_sub (by omega)] at h0
    linear_combination h0

/-! ### An isolated pair of centers -/

/-- Two centers `u < u + d` with `d ≤ H = (p - 1) q`, all other centers farther than `H`
from `u`. -/
structure Pair (p q r s a0 b0 a1 b1 u d : ℕ) : Prop where
  ha0 : a0 < p
  hb0 : b0 < p
  ha1 : a1 < p
  hb1 : b1 < p
  hu : a0 * r + b0 * s = u
  hud : a1 * r + b1 * s = u + d
  hd1 : 1 ≤ d
  hdH : d ≤ (p - 1) * q
  hy : u + (p - 1) * q ≤ p * r
  hsep : ∀ α β, α < p → β < p → ¬ (α = a0 ∧ β = b0) → ¬ (α = a1 ∧ β = b1) →
    α * r + β * s + (p - 1) * q < u ∨ u + (p - 1) * q < α * r + β * s

lemma g_add (p : ℕ) {q : ℕ} (hq : 1 ≤ q) : (p - 1) * (q - 1) + (p - 1) = (p - 1) * q := by
  obtain ⟨c, rfl⟩ : ∃ c, q = c + 1 := ⟨q - 1, by omega⟩
  rw [Nat.add_sub_cancel, Nat.mul_succ]

variable {a0 b0 a1 b1 u d : ℕ}

lemma Pair.U_eval (P : Pair p q r s a0 b0 a1 b1 u d) (B : Base p q r s) {i Y : ℕ}
    (hdY : d ≤ Y) (hYH : Y ≤ (p - 1) * q)
    (hi : i + (p - 1) * (q - 1) ≤ Y + (p - 1) * q) :
    U p q r s i (u + Y) = G p q r s i Y + G p q r s i (Y - d) := by
  have hu := P.hu
  have hud := P.hud
  have hd1 := P.hd1
  have hne : ¬ (a1 = a0 ∧ b1 = b0) := by
    rintro ⟨rfl, rfl⟩
    omega
  rw [U_two B P.ha0 P.hb0 P.ha1 P.hb1 hne (by omega) (by omega), hu, hud,
    show u + Y - u = Y by omega, show u + Y - (u + d) = Y - d by omega]
  intro α β hα hβ n0 n1
  rcases P.hsep α β hα hβ n0 n1 with h | h
  · right; omega
  · left; omega

lemma Pair.Wt_nonpos (P : Pair p q r s a0 b0 a1 b1 u d) (B : Base p q r s)
    (hPF : PrefixFlat p q r s) (hrH : (p - 1) * q < r) {j : ℕ} (hj1 : 1 ≤ j) :
    Wt p q d j ≤ 0 := by
  have hdH := P.hdH
  have hrs := B.rs
  have hg := g_add p B.hq.pos
  by_cases hjd : j ≤ d
  · have h := P.U_eval B (i := d - j) (Y := d) le_rfl hdH (by omega)
    rw [Nat.sub_self, G_zero B.hs.pos, G_mid (by omega), show d - (d - j) = j by omega, T,
      show d - r - s = 0 by omega, show d - r = 0 by omega, show d - s = 0 by omega,
      Wt_of_lt (z := 0) (d := j) (by omega)] at h
    have h2 := hPF (d - j) (u + d) (by omega) (by have := P.hy; omega)
    rw [h, abs_le] at h2
    linarith [h2.2]
  · rw [Wt_of_lt (by omega)]

/-- The distance of an isolated pair is less than `q` and prime to `p`. -/
lemma Pair.d_small (P : Pair p q r s a0 b0 a1 b1 u d) (B : Base p q r s)
    (hPF : PrefixFlat p q r s) (hrH : (p - 1) * q < r) : d < q ∧ ¬ p ∣ d :=
  binary_obs B.hp B.hq B.pq P.hd1 P.hdH (fun _ hj1 _ => P.Wt_nonpos B hPF hrH hj1)

/-- **The distance of an isolated pair is `q/2` modulo `p`.** -/
theorem Pair.two_d (P : Pair p q r s a0 b0 a1 b1 u d) (B : Base p q r s)
    (hPF : PrefixFlat p q r s) (hrH : (p - 1) * q < r) :
    (2 : ZMod p) * (d : ZMod p) = (q : ZMod p) := by
  haveI := Fact.mk B.hp
  obtain ⟨hdq, hpd⟩ := P.d_small B hPF hrH
  have hp3 := B.p3
  have hlt := B.pq
  have hd1 := P.hd1
  have hy := P.hy
  have hg := g_add p B.hq.pos
  have hq0 : (q : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    have := (Nat.prime_dvd_prime_iff_eq B.hp B.hq).1 h
    omega
  have hd0 : (d : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact hpd
  have hpdiv : ∀ m, 1 ≤ m → m < p → ¬ p ∣ m * q := by
    intro m hm1 hmp h
    rcases (Nat.Prime.dvd_mul B.hp).1 h with h2 | h2
    · exact absurd (Nat.le_of_dvd (by omega) h2) (by omega)
    · have := (Nat.prime_dvd_prime_iff_eq B.hp B.hq).1 h2
      omega
  -- `κ` with `κ q ≡ d`
  obtain ⟨κ, hκp, hκq⟩ : ∃ κ, κ < p ∧ (κ : ZMod p) * (q : ZMod p) = (d : ZMod p) := by
    refine ⟨((d : ZMod p) * (q : ZMod p)⁻¹).val, ZMod.val_lt _, ?_⟩
    rw [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hq0, mul_one]
  have hκ0 : 1 ≤ κ := by
    rcases Nat.eq_zero_or_pos κ with rfl | h
    · rw [Nat.cast_zero, zero_mul] at hκq
      exact absurd hκq.symm hd0
    · exact h
  have hodd : p % 2 = 1 := (B.hp.eq_two_or_odd).resolve_left (by omega)
  by_contra hne
  have h2κ : 2 * κ ≠ p + 1 := by
    intro h
    apply hne
    have h1 : ((2 * κ : ℕ) : ZMod p) = ((p + 1 : ℕ) : ZMod p) := by rw [h]
    push_cast at h1
    rw [ZMod.natCast_self, zero_add] at h1
    rw [← hκq, ← mul_assoc, h1, one_mul]
  have hpm1 : ((p - 1 : ℕ) : ZMod p) = -1 := by
    rw [cast_p_sub (by omega), Nat.cast_one]
  rcases Nat.lt_or_ge (2 * κ) p with hrow | hrow
  · -- `2 κ < p`: `y = κ q`, `e ≡ (κ + 1) q`
    have he : (((κ + 1) * q % p : ℕ) : ZMod p) = ((κ : ZMod p) + 1) * (q : ZMod p) := by
      rw [ZMod.natCast_mod]; push_cast; ring
    have hep : (κ + 1) * q % p < p := Nat.mod_lt _ B.hp.pos
    have he1 : 1 ≤ (κ + 1) * q % p := by
      rcases Nat.eq_zero_or_pos ((κ + 1) * q % p) with h | h
      · exact absurd (Nat.dvd_of_mod_eq_zero h) (hpdiv (κ + 1) (by omega) (by omega))
      · exact h
    generalize (κ + 1) * q % p = e at he hep he1
    have hq1 : q ≤ κ * q := Nat.le_mul_of_pos_left q hκ0
    have hq2 : κ * q ≤ (p - 1) * q := Nat.mul_le_mul_right q (by omega)
    have hq3 : κ * q ≤ (p - (κ + 1)) * q := Nat.mul_le_mul_right q (by omega)
    have hU := P.U_eval B (i := e - 1) (Y := κ * q) (by omega) hq2 (by omega)
    have v1 : V p q (κ * q + 1) = 1 :=
      V_rep_mod B.hp B.hq hlt.ne hκp le_rfl (by push_cast; ring)
    have v2 : V p q (κ * q + 1 - e) = 0 :=
      V_gap_mod B.hp B.hq hlt.ne (j := p - 1) (by omega) (by omega)
        (by rw [hpm1, he]; push_cast; ring)
    have v3 : V p q (κ * q - d + 1) = 1 :=
      V_rep_mod B.hp B.hq hlt.ne (j := 0) (by omega) (by omega)
        (by rw [Nat.cast_sub (by omega)]; push_cast; linear_combination hκq)
    have v4 : V p q (κ * q - d + 1 - e) = 0 :=
      V_gap_mod B.hp B.hq hlt.ne (j := p - (κ + 1)) (by omega) (by omega)
        (by rw [Nat.cast_sub (by omega), cast_p_sub (by omega), he]; push_cast
            linear_combination hκq)
    rw [G_small B he1 hep.le, G_small B he1 hep.le, v1, v2, v3, v4] at hU
    have h2 := hPF (e - 1) (u + κ * q) (by omega) (by omega)
    rw [hU] at h2
    norm_num at h2
  · -- `2 κ > p + 1`: `y = (p - κ) q + d`, `e ≡ (p - κ + 1) q`
    have hk : ((p - κ : ℕ) : ZMod p) = - (κ : ZMod p) := cast_p_sub hκp.le
    have he : (((p - κ + 1) * q % p : ℕ) : ZMod p) = (1 - (κ : ZMod p)) * (q : ZMod p) := by
      rw [ZMod.natCast_mod]; push_cast; rw [hk]; ring
    have hep : (p - κ + 1) * q % p < p := Nat.mod_lt _ B.hp.pos
    have he1 : 1 ≤ (p - κ + 1) * q % p := by
      rcases Nat.eq_zero_or_pos ((p - κ + 1) * q % p) with h | h
      · exact absurd (Nat.dvd_of_mod_eq_zero h) (hpdiv (p - κ + 1) (by omega) (by omega))
      · exact h
    generalize (p - κ + 1) * q % p = e at he hep he1
    have hq1 : (p - κ + 1) * q ≤ (p - 1) * q := Nat.mul_le_mul_right q (by omega)
    have hq2 : (p - κ + 1) * q ≤ (κ - 1) * q := Nat.mul_le_mul_right q (by omega)
    rw [add_one_mul] at hq1 hq2
    have hq3 : q ≤ (p - κ) * q := Nat.le_mul_of_pos_left q (by omega)
    have hU := P.U_eval B (i := e - 1) (Y := (p - κ) * q + d) (by omega) (by omega) (by omega)
    have v1 : V p q ((p - κ) * q + d + 1) = 1 :=
      V_rep_mod B.hp B.hq hlt.ne (j := 0) (by omega) (by omega)
        (by push_cast; rw [hk]; linear_combination (-1 : ZMod p) * hκq)
    have v2 : V p q ((p - κ) * q + d + 1 - e) = 0 :=
      V_gap_mod B.hp B.hq hlt.ne (j := κ - 1) (by omega) (by omega)
        (by rw [Nat.cast_sub hκ0, he]; push_cast; rw [hk]
            linear_combination (-1 : ZMod p) * hκq)
    have v3 : V p q ((p - κ) * q + 1) = 1 :=
      V_rep_mod B.hp B.hq hlt.ne (j := p - κ) (by omega) le_rfl (by push_cast; ring)
    have v4 : V p q ((p - κ) * q + 1 - e) = 0 :=
      V_gap_mod B.hp B.hq hlt.ne (j := p - 1) (by omega) (by omega)
        (by rw [hpm1, he]; push_cast; rw [hk]; ring)
    rw [Nat.add_sub_cancel, G_small B he1 hep.le, G_small B he1 hep.le, v1, v2, v3, v4] at hU
    have h2 := hPF (e - 1) (u + ((p - κ) * q + d)) (by omega) (by omega)
    rw [hU] at h2
    norm_num at h2

/-! ### Three centers in arithmetic progression -/

/-- Three centers `w, w + d, w + 2d` with `d < q`, `2 d ≡ q (mod p)`, alone near the target,
contradict flat prefixes. -/
theorem triple_contra (B : Base p q r s) (hPF : PrefixFlat p q r s) (hp5 : 5 ≤ p)
    {a0 b0 a1 b1 a2 b2 w d : ℕ} (ha0 : a0 < p) (hb0 : b0 < p) (ha1 : a1 < p) (hb1 : b1 < p)
    (ha2 : a2 < p) (hb2 : b2 < p) (h0 : a0 * r + b0 * s = w) (h1 : a1 * r + b1 * s = w + d)
    (h2 : a2 * r + b2 * s = w + 2 * d) (hd1 : 1 ≤ d) (hdq : d < q) (hpd : ¬ p ∣ d)
    (h2d : (2 : ZMod p) * (d : ZMod p) = (q : ZMod p)) (hy : w + 2 * q ≤ p * r)
    (hsep : ∀ α β, α < p → β < p → ¬ (α = a0 ∧ β = b0) → ¬ (α = a1 ∧ β = b1) →
      ¬ (α = a2 ∧ β = b2) → ∀ t, w + 2 * d ≤ t → t < w + 2 * q →
      t < α * r + β * s ∨ α * r + β * s + (p - 1) * q ≤ t) : False := by
  haveI := Fact.mk B.hp
  have hlt := B.pq
  have hg := g_add p B.hq.pos
  have hd0 : (d : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact hpd
  obtain ⟨Y, hYq, hY2, hY⟩ : ∃ Y, q ≤ Y ∧ 2 * d ≤ Y ∧ (Y = q ∨ Y = 2 * d) := by
    rcases Nat.le_total (2 * d) q with h | h
    · exact ⟨q, le_rfl, h, Or.inl rfl⟩
    · exact ⟨2 * d, h, le_rfl, Or.inr rfl⟩
  have hYc : (Y : ZMod p) = (q : ZMod p) := by
    rcases hY with rfl | rfl
    · rfl
    · push_cast; exact h2d
  have he : ((2 * q % p : ℕ) : ZMod p) = 2 * (q : ZMod p) := by
    rw [ZMod.natCast_mod]; push_cast; ring
  have hep : 2 * q % p < p := Nat.mod_lt _ B.hp.pos
  have he1 : 1 ≤ 2 * q % p := by
    rcases Nat.eq_zero_or_pos (2 * q % p) with h | h
    · rcases (Nat.Prime.dvd_mul B.hp).1 (Nat.dvd_of_mod_eq_zero h) with h3 | h3
      · exact absurd (Nat.le_of_dvd (by omega) h3) (by omega)
      · have := (Nat.prime_dvd_prime_iff_eq B.hp B.hq).1 h3
        omega
    · exact h
  generalize 2 * q % p = e at he hep he1
  have hq1 : 2 * q ≤ (p - 1) * q := Nat.mul_le_mul_right q (by omega)
  have hq2 : 1 * q ≤ (p - 2) * q := Nat.mul_le_mul_right q (by omega)
  rw [one_mul] at hq2
  have hpm1 : ((p - 1 : ℕ) : ZMod p) = -1 := by
    rw [cast_p_sub (by omega), Nat.cast_one]
  have hpm2 : ((p - 2 : ℕ) : ZMod p) = -2 := by
    rw [cast_p_sub (by omega)]; push_cast; ring
  have hw1 : w + 2 * d ≤ w + Y := by omega
  have hw2 : w + Y < w + 2 * q := by omega
  have hsep' : ∀ α β, α < p → β < p → ¬ (α = a0 ∧ β = b0) → ¬ (α = a1 ∧ β = b1) →
      ¬ (α = a2 ∧ β = b2) →
      w + Y < α * r + β * s ∨ α * r + β * s + (e - 1) + (p - 1) * (q - 1) < w + Y := by
    intro α β hα hβ n0 n1 n2
    have h := hsep α β hα hβ n0 n1 n2 (w + Y) hw1 hw2
    clear n0 n1 n2 hsep
    rcases h with h | h
    · left; exact h
    · right; omega
  have hc0 : a0 * r + b0 * s ≤ w + Y := by omega
  have hc1 : a1 * r + b1 * s ≤ w + Y := by omega
  have hc2 : a2 * r + b2 * s ≤ w + Y := by omega
  have hi : e - 1 < w + Y := by omega
  have hyy : w + Y ≤ p * r := by omega
  have hr0 : w + Y - w = Y := by omega
  have hr1 : w + Y - (w + d) = Y - d := by omega
  have hr2 : w + Y - (w + 2 * d) = Y - 2 * d := by omega
  have h10 : ¬ (a1 = a0 ∧ b1 = b0) := by rintro ⟨rfl, rfl⟩; omega
  have h20 : ¬ (a2 = a0 ∧ b2 = b0) := by rintro ⟨rfl, rfl⟩; omega
  have h21 : ¬ (a2 = a1 ∧ b2 = b1) := by rintro ⟨rfl, rfl⟩; omega
  have hU := U_three B (i := e - 1) (y := w + Y) ha0 hb0 ha1 hb1 ha2 hb2 h10 h20 h21
    hc0 hc1 hc2 hsep'
  clear h10 h20 h21 hsep hsep'
  rw [h0, h1, h2, hr0, hr1, hr2, G_small B he1 hep.le, G_small B he1 hep.le,
    G_small B he1 hep.le] at hU
  have hmid : ((Y - d : ℕ) : ZMod p) = (d : ZMod p) := by
    rw [Nat.cast_sub (by omega), hYc]
    linear_combination (-1 : ZMod p) * h2d
  have v1 : V p q (Y + 1) = 1 :=
    V_rep_mod B.hp B.hq hlt.ne (j := 1) (by omega) (by omega) (by rw [hYc]; push_cast; ring)
  have v2 : V p q (Y + 1 - e) = 0 :=
    V_gap_mod B.hp B.hq hlt.ne (j := p - 1) (by omega) (by omega)
      (by rw [hpm1, he, hYc]; ring)
  have v3 : V p q (Y - d + 1) = 0 :=
    V_small B.hp B.hq hlt.ne (by omega) (by rw [hmid]; exact hd0)
  have v4 : V p q (Y - d + 1 - e) = 0 := by
    refine V_small_sub B.hp B.hq hlt.ne (by omega) ?_
    rw [hmid, he]
    intro h
    have h3 : (3 : ZMod p) * (d : ZMod p) = 0 := by
      linear_combination (-1 : ZMod p) * h + 2 * h2d
    rcases mul_eq_zero.1 h3 with h4 | h4
    · have h5 : ((3 : ℕ) : ZMod p) = 0 := by exact_mod_cast h4
      have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).1 h5)
      omega
    · exact hd0 h4
  have v5 : V p q (Y - 2 * d + 1) = 1 :=
    V_rep_mod B.hp B.hq hlt.ne (j := 0) (by omega) (by omega)
      (by rw [Nat.cast_sub hY2, hYc]; push_cast; linear_combination (-1 : ZMod p) * h2d)
  have v6 : V p q (Y - 2 * d + 1 - e) = 0 :=
    V_gap_mod B.hp B.hq hlt.ne (j := p - 2) (by omega) (by omega)
      (by rw [Nat.cast_sub hY2, hYc, hpm2, he]; push_cast
          linear_combination (-1 : ZMod p) * h2d)
  rw [v1, v2, v3, v4, v5, v6] at hU
  have h3 := hPF (e - 1) (w + Y) hi hyy
  rw [hU] at h3
  norm_num at h3

/-! ### Arithmetic of the centers near a closest pair -/

lemma pair_sep {r s H ℓ k α β u : ℕ} (hHr : H < r) (hrs : r < s) (hℓ1 : 1 ≤ ℓ) (hk1 : 1 ≤ k)
    (hc1 : k * s ≤ ℓ * r + H) (hc2 : ℓ * r ≤ k * s + H)
    (M1 : ∀ j' k', 1 ≤ j' → j' < ℓ → 1 ≤ k' → j' * r + H < k' * s ∨ k' * s + H < j' * r)
    (M2 : ∀ k', 1 ≤ k' → k' < k → ℓ * r + H < k' * s ∨ k' * s + H < ℓ * r)
    (n0 : ¬ (α = ℓ ∧ β = 0)) (n1 : ¬ (α = 0 ∧ β = k))
    (hu1 : u ≤ ℓ * r) (hu2 : u ≤ k * s) (hu : u = ℓ * r ∨ u = k * s) :
    α * r + β * s + H < u ∨ u + H < α * r + β * s := by
  have hℓr : r ≤ ℓ * r := Nat.le_mul_of_pos_left r hℓ1
  have hks : s ≤ k * s := Nat.le_mul_of_pos_left s hk1
  rcases Nat.eq_zero_or_pos α with rfl | hα
  · rcases Nat.lt_or_ge β k with hβ | hβ
    · have h1 : (β + 1) * s ≤ k * s := Nat.mul_le_mul_right s hβ
      rw [add_one_mul] at h1
      rcases Nat.eq_zero_or_pos β with rfl | hβ0
      · left; omega
      · rcases M2 β hβ0 hβ with h | h
        · omega
        · left; omega
    · have hβk : k + 1 ≤ β := by
        by_contra h
        exact n1 ⟨rfl, by omega⟩
      have h1 : (k + 1) * s ≤ β * s := Nat.mul_le_mul_right s hβk
      rw [add_one_mul] at h1
      right; omega
  · rcases Nat.lt_trichotomy α ℓ with hαℓ | hαℓ | hαℓ
    · have h1 : (α + 1) * r ≤ ℓ * r := Nat.mul_le_mul_right r hαℓ
      rw [add_one_mul] at h1
      have h0 : r ≤ α * r := Nat.le_mul_of_pos_left r hα
      rcases Nat.lt_or_ge β k with hβ | hβ
      · have e1 : (k - β) * s = k * s - β * s := Nat.sub_mul k β s
        have h2 : (β + 1) * s ≤ k * s := Nat.mul_le_mul_right s hβ
        rw [add_one_mul] at h2
        have A := M1 α (k - β) hα hαℓ (by omega)
        rw [e1] at A
        rcases Nat.eq_zero_or_pos β with hβ0 | hβ0
        · subst hβ0
          rw [zero_mul] at *
          omega
        · have e2 : (ℓ - α) * r = ℓ * r - α * r := Nat.sub_mul ℓ α r
          have C := M1 (ℓ - α) β (by omega) (by omega) hβ0
          rw [e2] at C
          omega
      · have h2 : k * s ≤ β * s := Nat.mul_le_mul_right s hβ
        right; omega
    · subst hαℓ
      have hβ0 : 1 ≤ β := by
        by_contra h
        exact n0 ⟨rfl, by omega⟩
      have : s ≤ β * s := Nat.le_mul_of_pos_left s hβ0
      right; omega
    · have h1 : (ℓ + 1) * r ≤ α * r := Nat.mul_le_mul_right r hαℓ
      rw [add_one_mul] at h1
      right; omega

lemma triple_sep {r s H ℓ k α β t : ℕ} (hHr : H < r) (hrs : r < s)
    (M1 : ∀ j' k', 1 ≤ j' → j' < ℓ → 1 ≤ k' → j' * r + H < k' * s ∨ k' * s + H < j' * r)
    (n0 : ¬ (α = 2 * ℓ ∧ β = 0)) (n1 : ¬ (α = ℓ ∧ β = k)) (n2 : ¬ (α = 0 ∧ β = 2 * k))
    (ht1 : ℓ * r + k * s ≤ t) (ht2 : 2 * (ℓ * r) ≤ t) (ht3 : 2 * (k * s) ≤ t)
    (ht4 : t ≤ ℓ * r + k * s + H) (ht5 : t < 2 * (ℓ * r) + r) (ht6 : t < 2 * (k * s) + s) :
    t < α * r + β * s ∨ α * r + β * s + H ≤ t := by
  rcases Nat.eq_zero_or_pos α with rfl | hα
  · rcases Nat.lt_or_ge β (2 * k) with hβ | hβ
    · have h1 : (β + 1) * s ≤ 2 * k * s := Nat.mul_le_mul_right s hβ
      rw [add_one_mul, mul_assoc] at h1
      right; omega
    · have hβk : 2 * k + 1 ≤ β := by
        by_contra h
        exact n2 ⟨rfl, by omega⟩
      have h1 : (2 * k + 1) * s ≤ β * s := Nat.mul_le_mul_right s hβk
      rw [add_one_mul, mul_assoc] at h1
      left; omega
  · rcases Nat.lt_trichotomy α ℓ with hαℓ | hαℓ | hαℓ
    · have h1 : (α + 1) * r ≤ ℓ * r := Nat.mul_le_mul_right r hαℓ
      rw [add_one_mul] at h1
      rcases Nat.lt_or_ge k β with hβ | hβ
      · have e1 : (ℓ - α) * r = ℓ * r - α * r := Nat.sub_mul ℓ α r
        have e2 : (β - k) * s = β * s - k * s := Nat.sub_mul β k s
        have h2 : k * s ≤ β * s := Nat.mul_le_mul_right s hβ.le
        have A := M1 (ℓ - α) (β - k) (by omega) (by omega) (by omega)
        rw [e1, e2] at A
        omega
      · have h2 : β * s ≤ k * s := Nat.mul_le_mul_right s hβ
        right; omega
    · subst hαℓ
      rcases Nat.lt_or_ge β k with hβ | hβ
      · have h1 : (β + 1) * s ≤ k * s := Nat.mul_le_mul_right s hβ
        rw [add_one_mul] at h1
        right; omega
      · have hβk : k + 1 ≤ β := by
          by_contra h
          exact n1 ⟨rfl, by omega⟩
        have h1 : (k + 1) * s ≤ β * s := Nat.mul_le_mul_right s hβk
        rw [add_one_mul] at h1
        left; omega
    · have h1 : (ℓ + 1) * r ≤ α * r := Nat.mul_le_mul_right r hαℓ
      rw [add_one_mul] at h1
      rcases Nat.lt_or_ge α (2 * ℓ) with hα2 | hα2
      · rcases Nat.lt_or_ge β k with hβ | hβ
        · have e1 : (α - ℓ) * r = α * r - ℓ * r := Nat.sub_mul α ℓ r
          have e2 : (k - β) * s = k * s - β * s := Nat.sub_mul k β s
          have h2 : β * s ≤ k * s := Nat.mul_le_mul_right s hβ.le
          have A := M1 (α - ℓ) (k - β) (by omega) (by omega) (by omega)
          rw [e1, e2] at A
          omega
        · have h2 : k * s ≤ β * s := Nat.mul_le_mul_right s hβ
          left; omega
      · rcases Nat.eq_or_lt_of_le hα2 with hα3 | hα3
        · subst hα3
          have hβ0 : 1 ≤ β := by
            by_contra h
            exact n0 ⟨rfl, by omega⟩
          have h2 : s ≤ β * s := Nat.le_mul_of_pos_left s hβ0
          rw [mul_assoc 2 ℓ r]
          left; omega
        · have h2 : (2 * ℓ + 1) * r ≤ α * r := Nat.mul_le_mul_right r hα3
          rw [add_one_mul, mul_assoc] at h2
          left; omega

/-! ### The closest pair with the least first index -/

theorem pair_contra (B : Base p q r s) (hPF : PrefixFlat p q r s) (hp5 : 5 ≤ p) {ℓ k : ℕ}
    (hℓ1 : 1 ≤ ℓ) (hℓ2 : 2 * ℓ ≤ p - 1) (hk1 : 1 ≤ k)
    (hc1 : k * s ≤ ℓ * r + (p - 1) * q) (hc2 : ℓ * r ≤ k * s + (p - 1) * q)
    (M1 : ∀ j' k', 1 ≤ j' → j' < ℓ → 1 ≤ k' →
      j' * r + (p - 1) * q < k' * s ∨ k' * s + (p - 1) * q < j' * r)
    (M2 : ∀ k', 1 ≤ k' → k' < k →
      ℓ * r + (p - 1) * q < k' * s ∨ k' * s + (p - 1) * q < ℓ * r) : False := by
  have hrH := r_gt B hPF
  have hrs := B.rs
  have hlt := B.pq
  have hqr := B.qr
  have hkℓ : k ≤ ℓ := by
    by_contra h
    have h1 : (ℓ + 1) * s ≤ k * s := Nat.mul_le_mul_right s (by omega)
    have h2 : ℓ * r ≤ ℓ * s := Nat.mul_le_mul_left ℓ hrs.le
    rw [add_one_mul] at h1
    omega
  have hne : ℓ * r ≠ k * s := by
    intro h
    rcases (Nat.Prime.dvd_mul B.hs).1 (Dvd.intro_left k h.symm) with h1 | h1
    · exact absurd (Nat.le_of_dvd (by omega) h1) (by omega)
    · have := (Nat.prime_dvd_prime_iff_eq B.hs B.hr).1 h1
      omega
  have hℓp : (ℓ + 1) * r ≤ p * r := Nat.mul_le_mul_right r (by omega)
  have h2ℓp : (2 * ℓ + 1) * r ≤ p * r := Nat.mul_le_mul_right r (by omega)
  rw [add_one_mul] at hℓp
  rw [add_one_mul, mul_assoc] at h2ℓp
  have hq1 : 2 * q ≤ (p - 1) * q := Nat.mul_le_mul_right q (by omega)
  rcases Nat.lt_or_ge (ℓ * r) (k * s) with hord | hord
  · -- `ℓ r < k s`
    have P : Pair p q r s ℓ 0 0 k (ℓ * r) (k * s - ℓ * r) :=
      { ha0 := by omega
        hb0 := by omega
        ha1 := by omega
        hb1 := by omega
        hu := by rw [zero_mul, add_zero]
        hud := by rw [zero_mul, zero_add]; omega
        hd1 := by omega
        hdH := by omega
        hy := by omega
        hsep := fun α β _ _ n0 n1 =>
          pair_sep hrH hrs hℓ1 hk1 hc1 hc2 M1 M2 n0 n1 le_rfl hord.le (Or.inl rfl) }
    obtain ⟨hdq, hpd⟩ := P.d_small B hPF hrH
    have h2d := P.two_d B hPF hrH
    refine triple_contra B hPF hp5 (a0 := 2 * ℓ) (b0 := 0) (a1 := ℓ) (b1 := k) (a2 := 0)
      (b2 := 2 * k) (w := 2 * (ℓ * r)) (d := k * s - ℓ * r) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by rw [zero_mul, add_zero, mul_assoc]) (by omega)
      (by rw [zero_mul, zero_add, mul_assoc]; omega) (by omega) hdq hpd h2d (by omega) ?_
    intro α β _ _ n0 n1 n2 t ht1 ht2
    refine triple_sep hrH hrs M1 n0 n1 n2 ?_ ?_ ?_ ?_ ?_ ?_ <;> clear n0 n1 n2 M1 M2 <;> omega
  · -- `k s < ℓ r`
    have P : Pair p q r s 0 k ℓ 0 (k * s) (ℓ * r - k * s) :=
      { ha0 := by omega
        hb0 := by omega
        ha1 := by omega
        hb1 := by omega
        hu := by rw [zero_mul, zero_add]
        hud := by rw [zero_mul, add_zero]; omega
        hd1 := by omega
        hdH := by omega
        hy := by omega
        hsep := fun α β _ _ n0 n1 =>
          pair_sep hrH hrs hℓ1 hk1 hc1 hc2 M1 M2 n1 n0 hord le_rfl (Or.inr rfl) }
    obtain ⟨hdq, hpd⟩ := P.d_small B hPF hrH
    have h2d := P.two_d B hPF hrH
    refine triple_contra B hPF hp5 (a0 := 0) (b0 := 2 * k) (a1 := ℓ) (b1 := k) (a2 := 2 * ℓ)
      (b2 := 0) (w := 2 * (k * s)) (d := ℓ * r - k * s) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by rw [zero_mul, zero_add, mul_assoc]) (by omega)
      (by rw [zero_mul, add_zero, mul_assoc]; omega) (by omega) hdq hpd h2d (by omega) ?_
    intro α β _ _ n0 n1 n2 t ht1 ht2
    refine triple_sep hrH hrs M1 n2 n1 n0 ?_ ?_ ?_ ?_ ?_ ?_ <;> clear n0 n1 n2 M1 M2 <;> omega

/-- **No nearby pair in the lower half.** With flat prefixes and `p ≥ 5`, the centers `j r`
and `k s` with `1 ≤ j ≤ (p - 1)/2`, `k ≥ 1` are farther than `(p - 1) q` apart. -/
theorem no_close_pair (B : Base p q r s) (hPF : PrefixFlat p q r s) (hp5 : 5 ≤ p) :
    ∀ j, 1 ≤ j → 2 * j ≤ p - 1 → ∀ k, 1 ≤ k →
      j * r + (p - 1) * q < k * s ∨ k * s + (p - 1) * q < j * r := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ihj =>
    intro hj1 hj2 k
    induction k using Nat.strong_induction_on with
    | _ k ihk =>
      intro hk1
      by_contra hc
      rw [not_or, not_lt, not_lt] at hc
      exact pair_contra B hPF hp5 hj1 hj2 hk1 hc.1 hc.2
        (fun j' k' h1 h2 h3 => ihj j' h2 h1 (by omega) k' h3)
        (fun k' h1 h2 => ihk k' h2 h1)

end Quinary.SmallFour
