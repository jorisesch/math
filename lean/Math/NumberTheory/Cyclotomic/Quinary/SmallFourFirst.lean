import Math.NumberTheory.Cyclotomic.Quinary.SmallFourTails

/-!
# First consequences of flat prefixes

Assume all prefix coefficients `U_i(y)`, `i < y ≤ p r`, of the base `pqrs` are in `{-1, 0, 1}`
(`PrefixFlat`). This file proves

* `binary_obs`: if `W_y(d) ≤ 0` for all `1 ≤ d ≤ g` and `1 ≤ y ≤ (p - 1) q`, then `y < q` and
  `p ∤ y`;
* `r_gt`: `r > (p - 1) q`;
* `U_at_s`, `Wt_nonpos`: `W_{s - c r}(d) ≤ 0` for every `c` with `c r ≤ s`;
* `p_ndvd`: `p ∤ s - c r` for `1 ≤ c`, `c r < s` (when `s < p r`).
-/

open Polynomial Finset

namespace Quinary.SmallFour

open ElderSix

/-! ### Double sums with few terms -/

lemma sum2_eq_single (f : ℕ → ℕ → ℤ) {P a b : ℕ} (ha : a < P) (hb : b < P)
    (h : ∀ α β, α < P → β < P → ¬ (α = a ∧ β = b) → f α β = 0) :
    ∑ α ∈ range P, ∑ β ∈ range P, f α β = f a b := by
  rw [sum_eq_single_of_mem a (mem_range.2 ha), sum_eq_single_of_mem b (mem_range.2 hb)]
  · intro β hβ hne
    exact h a β ha (mem_range.1 hβ) (fun hh => hne hh.2)
  · intro α hα hne
    exact sum_eq_zero fun β hβ => h α β (mem_range.1 hα) (mem_range.1 hβ) (fun hh => hne hh.1)

/-- Take one term out of a double sum. -/
lemma sum2_peel (f : ℕ → ℕ → ℤ) {P a b : ℕ} (ha : a < P) (hb : b < P) :
    ∑ α ∈ range P, ∑ β ∈ range P, f α β
      = f a b + ∑ α ∈ range P, ∑ β ∈ range P, (if α = a ∧ β = b then 0 else f α β) := by
  have h := sum2_eq_single (fun α β => if α = a ∧ β = b then f α β else 0) ha hb
    (by intro α β _ _ hne; rw [if_neg hne])
  simp only [and_self, if_true] at h
  rw [← h, ← sum_add_distrib]
  refine sum_congr rfl fun α _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun β _ => ?_
  split_ifs <;> simp

/-! ### The contribution of one center -/

variable {p q r s : ℕ}

lemma G_zero (hs : 0 < s) (i : ℕ) : G p q r s i 0 = 1 := by
  rw [G, if_pos (Nat.zero_le i), e, E3, if_pos rfl, if_neg (by omega), sub_zero]

lemma G_low {i x : ℕ} (hxi : x ≤ i) (h0 : x ≠ 0) (hr : x ≠ r) (hs : x ≠ s) (hrs : x ≠ r + s) :
    G p q r s i x = 0 := by
  rw [G, if_pos hxi, e, E3, if_neg h0, if_neg hr]
  by_cases h : s ≤ x
  · rw [if_pos h, E3, if_neg (by omega), if_neg (by omega), sub_zero]
  · rw [if_neg h, sub_zero]

lemma G_high (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {i x : ℕ}
    (h : i + (p - 1) * (q - 1) < x) : G p q r s i x = 0 := by
  rw [G, if_neg (by omega), T, Wt_of_gt hp hq hpq (by omega), Wt_of_gt hp hq hpq (by omega),
    Wt_of_gt hp hq hpq (by omega), Wt_of_gt hp hq hpq (by omega)]
  ring

lemma G_mid {i x : ℕ} (h : i < x) : G p q r s i x = T p q r s x (x - i) := by
  rw [G, if_neg (by omega)]

/-! ### The binary observation -/

/-- `Wt_eq_W` without the bound `d ≤ z + 1`. -/
lemma Wt_eq_W' (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {z d : ℕ} (hz : 0 < z)
    (hn : ¬ p * q ∣ z) (hdg : d ≤ (p - 1) * (q - 1) + 1) :
    Wt p q z d = W p q (z % (p * q)) d := by
  by_cases hd : d ≤ z + 1
  · exact Wt_eq_W hp hq hpq hz hn hd hdg
  · have hpq' := pq_eq hp.pos hq.pos
    have hp2 := hp.two_le
    have hq2 := hq.two_le
    have hzn : z < p * q := by omega
    have h1 := Wt_eq_W hp hq hpq hz hn (le_refl (z + 1)) (by omega)
    rw [Wt_of_lt (by omega)] at h1
    rw [Wt_of_lt (by omega), Nat.mod_eq_of_lt hzn] at *
    rw [W] at h1 ⊢
    rw [← sum_range_add_sum_Ico _ (show z + 1 ≤ d by omega),
      sum_eq_zero (s := Ico (z + 1) d) (fun j hj => by
        rw [mem_Ico] at hj
        rw [κ, if_neg (by omega), if_neg (by omega), sub_zero, mul_zero]), add_zero]
    exact h1

/-- A residue prime to `pq` that is farther than `q` from `0` and from `pq` has a place with
value `1`. -/
lemma exists_W_one (hp : p.Prime) (hq : q.Prime) (hlt : p < q) {R : ℕ}
    (hpR : ¬ p ∣ R) (hqR : ¬ q ∣ R) (h1 : q < R) (h2 : R + q < p * q) :
    ∃ d, 1 ≤ d ∧ d ≤ (p - 1) * (q - 1) ∧ W p q R d = 1 := by
  have hn := pq_eq hp.pos hq.pos
  have hp2 := hp.two_le
  have hRn : R < p * q := by omega
  rcases gap_or hp hq hlt.ne hRn hpR hqR with hV | hV
  · have hW := W_large_pos hp hq hlt hRn hpR hqR hV h1
    have hdm := Nat.mul_div_le (R - q) p
    exact ⟨1 + p * ((R - q) / p), by omega, by omega, hW⟩
  · have hzn : p * q - R < p * q := by omega
    have hpz : ¬ p ∣ p * q - R := by
      intro h
      have h3 : p ∣ p * q - R + R := by
        rw [Nat.sub_add_cancel hRn.le]; exact Dvd.intro q rfl
      exact hpR ((Nat.dvd_add_right h).1 h3)
    have hqz : ¬ q ∣ p * q - R := by
      intro h
      have h3 : q ∣ p * q - R + R := by
        rw [Nat.sub_add_cancel hRn.le]; exact Dvd.intro_left p rfl
      exact hqR ((Nat.dvd_add_right h).1 h3)
    have hW := W_large_pos hp hq hlt hzn hpz hqz hV (by omega)
    have hdm := Nat.mul_div_le (p * q - R - q) p
    have hrefl := W_reflect hp hq hlt.ne (z := p * q - R)
      (d := 1 + p * ((p * q - R - q) / p)) (by omega) hzn (by omega)
    rw [show p * q - (p * q - R) = R by omega, hW] at hrefl
    exact ⟨(p - 1) * (q - 1) + 1 - (1 + p * ((p * q - R - q) / p)), by omega, by omega, hrefl⟩

lemma lam_of_dvd_left (hp : p.Prime) (hq : q.Prime) {y : ℕ} (hpy : p ∣ y) (hn : ¬ p * q ∣ y) :
    (p : ℤ) - 1 ≤ lam p q y := by
  rw [lam, if_pos hpy, if_neg hn]
  have : (0 : ℤ) ≤ q := Int.natCast_nonneg q
  split_ifs <;> linarith

lemma lam_of_dvd_right (hp : p.Prime) (hq : q.Prime) {y : ℕ} (hqy : q ∣ y) (hn : ¬ p * q ∣ y) :
    (q : ℤ) - 1 ≤ lam p q y := by
  rw [lam, if_pos hqy, if_neg hn]
  have : (0 : ℤ) ≤ p := Int.natCast_nonneg p
  split_ifs <;> linarith

lemma lam_unit {y : ℕ} (hpy : ¬ p ∣ y) (hqy : ¬ q ∣ y) : lam p q y = -1 := by
  rw [lam, if_neg hpy, if_neg hqy, if_neg (fun h => hpy (dvd_trans (Dvd.intro q rfl) h))]
  ring

/-- **Binary observation.** -/
theorem binary_obs (hp : p.Prime) (hq : q.Prime) (hlt : p < q) {y : ℕ} (hy1 : 1 ≤ y)
    (hyH : y ≤ (p - 1) * q)
    (hW : ∀ d, 1 ≤ d → d ≤ (p - 1) * (q - 1) → Wt p q y d ≤ 0) : y < q ∧ ¬ p ∣ y := by
  have hH : (p - 1) * q = p * q - q := Nat.sub_one_mul p q
  have hqn : q ≤ p * q := Nat.le_mul_of_pos_left q hp.pos
  have hq0 := hq.pos
  have hyn : y < p * q := by omega
  have hn : ¬ p * q ∣ y := fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega)
  have hsum : lam p q y ≤ 0 := by
    rw [← sum_Wt hp hq hlt.ne (by omega : 0 < y)]
    refine sum_nonpos fun d hd => ?_
    rw [mem_Ico] at hd
    exact hW d hd.1 (by omega)
  have hpy : ¬ p ∣ y := by
    intro h
    have := lam_of_dvd_left hp hq h hn
    have : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
    linarith
  have hqy : ¬ q ∣ y := by
    intro h
    have := lam_of_dvd_right hp hq h hn
    have : (2 : ℤ) ≤ q := by exact_mod_cast hq.two_le
    linarith
  refine ⟨?_, hpy⟩
  by_contra hc
  have h1 : q < y := by
    rcases Nat.lt_or_ge q y with h | h
    · exact h
    · exact absurd (by rw [show y = q by omega] : q ∣ y) hqy
  have h2 : y + q < p * q := by
    rcases Nat.lt_or_ge (y + q) (p * q) with h | h
    · exact h
    · exfalso
      apply hqy
      rw [show y = (p - 1) * q by omega]
      exact Dvd.intro_left _ rfl
  obtain ⟨d, hd1, hdg, hWd⟩ := exists_W_one hp hq hlt hpy hqy h1 h2
  have h3 := Wt_eq_W' hp hq hlt.ne (z := y) (d := d) (by omega) hn (by omega)
  rw [Nat.mod_eq_of_lt hyn, hWd] at h3
  have := hW d hd1 hdg
  omega

/-! ### Consequences of flat prefixes -/

lemma not_shortTwo (B : Base p q r s) (hPF : PrefixFlat p q r s) {y : ℕ} (hys : y < s)
    (hy : y ≤ p * r) : ¬ ShortTwo (p * q * r) y := by
  intro h
  have hym : y < p * q * r := by
    have h1 : p * r < p * q * r := by
      rw [mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left
        (lt_of_lt_of_le (by have := B.hr.pos; omega : r < 2 * r)
          (Nat.mul_le_mul_right r B.hq.two_le)) B.hp.pos
    omega
  obtain ⟨k, c, hc0, hkc, h2⟩ := Transfer.ShortTwo.lift B.m'_ge B.hs B.sdiv hys hym h
  rw [short_eq B hc0 (by omega), abs_neg] at h2
  have := hPF (c - 1) (k + c) (by omega) (by omega)
  omega

/-- With flat prefixes, `r` is within `q` of a multiple of `pq`. -/
lemma near_of_prefixFlat (B : Base p q r s) (hPF : PrefixFlat p q r s) :
    r % (p * q) < q ∨ p * q - r % (p * q) < q := by
  have hq2 := B.hq.two_le
  have hp3 := B.p3
  have hlt := B.pq
  have hrs := B.rs
  have hRn : r % (p * q) < p * q := Nat.mod_lt r (Nat.mul_pos B.hp.pos B.hq.pos)
  by_contra hc
  rw [not_or] at hc
  rcases exists_short B.hp B.hq B.hr B.p3 B.pq B.qr (by omega) (by omega) with h | ⟨_, h⟩
  · exact not_shortTwo B hPF hrs (Nat.le_mul_of_pos_left r B.hp.pos) h
  · omega

theorem r_gt (B : Base p q r s) (hPF : PrefixFlat p q r s) : (p - 1) * q < r := by
  have e : (p - 1) * q = p * q - q := Nat.sub_one_mul p q
  have hqr := B.qr
  have := B.hq.pos
  have : q ≤ p * q := Nat.le_mul_of_pos_left q B.hp.pos
  rcases Nat.lt_or_ge r (p * q) with hlt | hge
  · have h := near_of_prefixFlat B hPF
    rw [Nat.mod_eq_of_lt hlt] at h
    omega
  · omega

lemma g_lt_r (B : Base p q r s) (hPF : PrefixFlat p q r s) : (p - 1) * (q - 1) < r := by
  have h := r_gt B hPF
  have : (p - 1) * (q - 1) ≤ (p - 1) * q := Nat.mul_le_mul_left _ (Nat.sub_le q 1)
  omega

/-- The prefix coefficients at degree `s`. -/
theorem U_at_s (B : Base p q r s) (hrg : (p - 1) * (q - 1) < r) {c x d : ℕ}
    (hx : x + c * r = s) (hcp : c < p) (hd1 : 1 ≤ d) (hdg : d ≤ (p - 1) * (q - 1))
    (hdx : d ≤ x) : U p q r s (x - d) s = 1 + Wt p q x d - Wt p q (x - r) d := by
  have hp3 := B.p3
  have hrs := B.rs
  have hr0 := B.hr.pos
  have hs0 := B.hs.pos
  rw [U, sum2_peel _ (a := 0) (b := 1) (by omega) (by omega),
    sum2_peel _ (a := c) (b := 0) (by omega) (by omega)]
  have hrest : ∑ α ∈ range p, ∑ β ∈ range p,
      (if α = c ∧ β = 0 then 0 else if α = 0 ∧ β = 1 then 0 else
        if α * r + β * s ≤ s then G p q r s (x - d) (s - (α * r + β * s)) else 0) = 0 := by
    refine sum_eq_zero fun α _ => sum_eq_zero fun β _ => ?_
    by_cases h1 : α = c ∧ β = 0
    · rw [if_pos h1]
    rw [if_neg h1]
    by_cases h2 : α = 0 ∧ β = 1
    · rw [if_pos h2]
    rw [if_neg h2]
    by_cases h3 : α * r + β * s ≤ s
    · rw [if_pos h3]
      have hβ : β = 0 := by
        by_contra hβ
        have h4 : s ≤ β * s := Nat.le_mul_of_pos_left s (Nat.pos_of_ne_zero hβ)
        have h5 : β = 1 := by
          by_contra hβ1
          have : 2 * s ≤ β * s := Nat.mul_le_mul_right s (by omega)
          omega
        have h6 : α = 0 := by
          by_contra hα
          have : r ≤ α * r := Nat.le_mul_of_pos_left r (Nat.pos_of_ne_zero hα)
          subst h5
          omega
        exact h2 ⟨h6, h5⟩
      subst hβ
      rw [zero_mul, add_zero] at h3 ⊢
      have hαc : α ≠ c := fun h => h1 ⟨h, rfl⟩
      rcases Nat.lt_or_ge α c with hlt | hge
      · have h4 : (α + 1) * r ≤ c * r := Nat.mul_le_mul_right r (by omega)
        rw [add_one_mul] at h4
        exact G_high B.hp B.hq B.pq.ne (by omega)
      · have h4 : (c + 1) * r ≤ α * r := Nat.mul_le_mul_right r (by omega)
        rw [add_one_mul] at h4
        have hndvd : ∀ k, k * r ≠ s := by
          intro k hk
          rcases (Nat.dvd_prime B.hs).1 (Dvd.intro_left k hk) with h | h <;> omega
        refine G_low (by omega) ?_ ?_ ?_ ?_
        · intro h
          exact hndvd α (by omega)
        · intro h
          exact hndvd (α + 1) (by rw [add_one_mul]; omega)
        · intro h
          have : 0 < α * r := Nat.mul_pos (by omega) hr0
          omega
        · omega
    · rw [if_neg h3]
  rw [hrest, add_zero, if_pos (by omega : 0 * r + 1 * s ≤ s),
    if_neg (by omega : ¬ (c = 0 ∧ 0 = 1)), if_pos (by omega : c * r + 0 * s ≤ s),
    show s - (0 * r + 1 * s) = 0 by omega, G_zero hs0,
    show s - (c * r + 0 * s) = x by omega, G_mid (by omega), show x - (x - d) = d by omega, T,
    show x - s = 0 by omega, show x - r - s = 0 by omega, Wt_of_lt (z := 0) (by omega)]
  ring

lemma Wt_step (B : Base p q r s) (hPF : PrefixFlat p q r s) (hsp : s < p * r) {c x d : ℕ}
    (hx : x + c * r = s) (hd1 : 1 ≤ d) (hdg : d ≤ (p - 1) * (q - 1)) :
    Wt p q x d ≤ Wt p q (x - r) d := by
  by_cases hdx : d ≤ x
  · have hcp : c < p := by
      by_contra hc
      have : p * r ≤ c * r := Nat.mul_le_mul_right r (by omega)
      omega
    have h := U_at_s B (g_lt_r B hPF) hx hcp hd1 hdg hdx
    have h2 := hPF (x - d) s (by omega) hsp.le
    rw [h, abs_le] at h2
    linarith [h2.2]
  · rw [Wt_of_lt (by omega), Wt_of_lt (by omega)]

/-- `W_{s - c r}(d) ≤ 0` for every `c` with `c r ≤ s`. -/
theorem Wt_nonpos (B : Base p q r s) (hPF : PrefixFlat p q r s) (hsp : s < p * r) :
    ∀ x c, x + c * r = s → ∀ d, 1 ≤ d → d ≤ (p - 1) * (q - 1) → Wt p q x d ≤ 0 := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro c hx d hd1 hdg
    have h1 := Wt_step B hPF hsp hx hd1 hdg
    by_cases hxr : x ≤ r
    · rw [show x - r = 0 by omega, Wt_of_lt (z := 0) (d := d) (by omega)] at h1
      exact h1
    · have h2 := ih (x - r) (by have := B.hr.pos; omega) (c + 1)
        (by rw [add_one_mul]; omega) d hd1 hdg
      linarith

/-- **The first multiple of `p`.** With flat prefixes and `s < p r`, no `s - c r` with
`1 ≤ c`, `c r < s` is divisible by `p`. -/
theorem p_ndvd (B : Base p q r s) (hPF : PrefixFlat p q r s) (hsp : s < p * r) {c : ℕ}
    (hc1 : 1 ≤ c) (hcs : c * r < s) : ¬ p ∣ s - c * r := by
  intro hpx
  have hp3 := B.p3
  have hlt := B.pq
  have hqr := B.qr
  have hrg := g_lt_r B hPF
  have hx : s - c * r + c * r = s := by omega
  have hW := Wt_nonpos B hPF hsp _ _ hx
  have hsum : lam p q (s - c * r) ≤ 0 := by
    rw [← sum_Wt B.hp B.hq hlt.ne (by omega : 0 < s - c * r)]
    refine sum_nonpos fun d hd => ?_
    rw [mem_Ico] at hd
    exact hW d hd.1 (by omega)
  by_cases hn : p * q ∣ s - c * r
  · -- the exceptional case
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    have e1 : (c' + 1) * r = c' * r + r := add_one_mul c' r
    have hx' : s - (c' + 1) * r + r + c' * r = s := by omega
    have hprx : ¬ p ∣ s - (c' + 1) * r + r := by
      intro h
      have := (Nat.prime_dvd_prime_iff_eq B.hp B.hr).1 ((Nat.dvd_add_right hpx).1 h)
      omega
    have hqrx : ¬ q ∣ s - (c' + 1) * r + r := by
      intro h
      have := (Nat.prime_dvd_prime_iff_eq B.hq B.hr).1
        ((Nat.dvd_add_right (dvd_trans (Dvd.intro_left p rfl) hn)).1 h)
      omega
    have hsum' := sum_Wt B.hp B.hq hlt.ne (z := s - (c' + 1) * r + r) (by have := B.hr.pos; omega)
    rw [lam_unit hprx hqrx] at hsum'
    have hle : ∑ d ∈ Ico 1 ((p - 1) * (q - 1) + 1), Wt p q (s - (c' + 1) * r + r) d
        ≤ ∑ d ∈ Ico 1 ((p - 1) * (q - 1) + 1), (-1 : ℤ) := by
      refine sum_le_sum fun d hd => ?_
      rw [mem_Ico] at hd
      have h1 := Wt_step B hPF hsp hx' hd.1 (by omega)
      rw [Nat.add_sub_cancel, Wt_dvd B.hp B.hq hlt.ne (by omega) hn hd.1 (by omega)] at h1
      exact h1
    rw [hsum', sum_const, Nat.card_Ico, Nat.add_sub_cancel, nsmul_eq_mul] at hle
    have hg : 2 ≤ (p - 1) * (q - 1) := by
      have : 2 * 1 ≤ (p - 1) * (q - 1) := Nat.mul_le_mul (by omega) (by omega)
      omega
    have : (2 : ℤ) ≤ (((p - 1) * (q - 1) : ℕ) : ℤ) := by exact_mod_cast hg
    linarith
  · have := lam_of_dvd_left B.hp B.hq hpx hn
    have : (2 : ℤ) ≤ p := by exact_mod_cast B.hp.two_le
    linarith

end Quinary.SmallFour
