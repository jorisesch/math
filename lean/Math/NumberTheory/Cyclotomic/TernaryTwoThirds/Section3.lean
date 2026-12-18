import Mathlib

/-! # Section 3 of Juran–Moree–Riekert–Schmitz–Völlmecke, abstract form.
b x = [x] ∈ [0, q); e x ∈ [0, p) with ρ·b x ≡ K − e x (mod q) and e affine mod p. -/

structure DtS3 where
  p : ℕ
  q : ℕ
  P : ℕ
  Q : ℕ
  R : ℕ
  j : ℤ
  b : ℤ → ℕ
  e : ℤ → ℕ
  ρ : ℤ
  K : ℤ
  c : ℤ
  t : ℤ
  hp2 : 2 ≤ p
  hpq : p < q
  hb : ∀ x, b x < q
  he : ∀ x, e x < p
  hbez : P * p + Q * q = p * q + 1
  hc1 : 1 ≤ p - Q
  hc2 : p - Q ≤ R
  hc3 : 2 * R < p
  hc4 : Q ≤ p - 1
  h9 : 3 * R < p
  hρ : IsCoprime ρ (q : ℤ)
  hbe : ∀ x, (q : ℤ) ∣ ρ * b x - (K - e x)
  hea : ∀ x, (p : ℤ) ∣ e x - (c - x * t)
  hRt : (p : ℤ) ∣ R * t - q
  ht : IsCoprime t (p : ℤ)
  hp7 : 7 ≤ p
  hpodd : p % 2 = 1

namespace DtS3
variable (C : DtS3)

def C11 (v : ℤ) : Prop := 0 ≤ v ∧ v < C.Q ∧ C.b (v - C.R) < C.P ∧ C.j ≤ C.b (v - C.R) * C.p + v * C.q
def C21 (v : ℤ) : Prop := 0 ≤ v ∧ v < C.Q ∧ C.b v < C.P ∧ C.b v * C.p + v * C.q < C.j
def C12 (v : ℤ) : Prop := C.Q ≤ v ∧ v < C.p ∧ C.P ≤ C.b v ∧ C.j ≤ C.b v * C.p + v * C.q - C.p * C.q
def C22 (v : ℤ) : Prop :=
  C.Q ≤ v ∧ v < C.p ∧ C.P ≤ C.b (v - C.R) ∧ C.b (v - C.R) * C.p + v * C.q - C.p * C.q < C.j

def S (v : ℤ) : Prop := (C.C11 v ∧ C.C21 v) ∨ (C.C12 v ∧ C.C22 v)
def Pp (v : ℤ) : Prop := (C.C11 v ∧ C.P ≤ C.b v) ∨ (C.C12 v ∧ C.b (v - C.R) < C.P)
def Pm (v : ℤ) : Prop := (C.C21 v ∧ C.P ≤ C.b (v - C.R)) ∨ (C.C22 v ∧ C.b v < C.P)
def Pl (v : ℤ) : Prop := C.Pp v ∨ C.Pm v
def Nn (v : ℤ) : Prop := 0 ≤ v ∧ v < C.p ∧ ¬ C.S v ∧ ¬ C.Pl v

/-- h(v) = [v] − [v − r*] and d(v) = e(v − r*) − e(v). -/
def h (v : ℤ) : ℤ := (C.b v : ℤ) - C.b (v - C.R)
def d (v : ℤ) : ℤ := (C.e (v - C.R) : ℤ) - C.e v

lemma hQ : C.Q < C.p := by have := C.hc1; have := C.hp2; omega

lemma d_cases (v : ℤ) : C.d v = (C.q % C.p : ℤ) ∨ C.d v = (C.q % C.p : ℤ) - C.p := by
  have h1 := C.hea v
  have h2 := C.hea (v - C.R)
  have h3 := C.hRt
  have hdiv : (C.p : ℤ) ∣ C.d v - C.q := by
    have := dvd_add (dvd_sub h2 h1) h3
    unfold d
    rw [show (C.e (v - C.R) : ℤ) - C.e v - C.q
      = ((C.e (v - C.R) : ℤ) - (C.c - (v - C.R) * C.t)) - ((C.e v : ℤ) - (C.c - v * C.t))
        + (C.R * C.t - C.q) by ring]
    exact this
  have hp0 : (0 : ℤ) < C.p := by have := C.hp2; omega
  have hm : (C.q : ℤ) % C.p = C.q - C.p * (C.q / C.p) := by
    have := Int.emod_add_mul_ediv (C.q : ℤ) C.p; linarith
  have hm0 := Int.emod_nonneg (C.q : ℤ) hp0.ne'
  have hm1 := Int.emod_lt_of_pos (C.q : ℤ) hp0
  obtain ⟨s, hs⟩ := hdiv
  have he1 := C.he v; have he2 := C.he (v - C.R)
  have hdb : -(C.p : ℤ) < C.d v ∧ C.d v < C.p := by unfold d; constructor <;> omega
  -- d = q + p s = q%p + p (q/p + s)
  set u := C.q / (C.p : ℤ) + s
  have hdu : C.d v = (C.q : ℤ) % C.p + C.p * u := by simp only [u]; rw [hm]; linarith
  have : u = 0 ∨ u = -1 := by
    rcases le_or_gt u (-2) with h | h
    · have : (C.p : ℤ) * u ≤ -2 * C.p := by nlinarith
      omega
    rcases le_or_gt 1 u with h' | h'
    · have : (C.p : ℤ) ≤ C.p * u := by nlinarith
      omega
    omega
  rcases this with h | h
  · left; rw [hdu, h]; ring
  · right; rw [hdu, h]; ring

/-- ρ h(v) ≡ d(v) (mod q). -/
lemma h_cong (v : ℤ) : (C.q : ℤ) ∣ C.ρ * C.h v - C.d v := by
  have := dvd_sub (C.hbe v) (C.hbe (v - C.R))
  unfold h d
  rw [show C.ρ * ((C.b v : ℤ) - C.b (v - C.R)) - ((C.e (v - C.R) : ℤ) - C.e v)
    = (C.ρ * C.b v - (C.K - C.e v)) - (C.ρ * C.b (v - C.R) - (C.K - C.e (v - C.R))) by ring]
  exact this

/-- Corollary 3.17 / the key equivalence: h(v1) ≡ h(v2) (mod q) iff d(v1) = d(v2). -/
lemma h_cong_iff (v1 v2 : ℤ) : (C.q : ℤ) ∣ C.h v1 - C.h v2 ↔ C.d v1 = C.d v2 := by
  have c1 := C.h_cong v1
  have c2 := C.h_cong v2
  have hq0 : (0 : ℤ) < C.q := by have := C.hpq; have := C.hp2; omega
  constructor
  · intro hdiv
    have h3 : (C.q : ℤ) ∣ C.d v1 - C.d v2 := by
      have := dvd_sub (dvd_sub (dvd_mul_of_dvd_right hdiv C.ρ) c1) (dvd_neg.2 c2)
      rw [show C.ρ * (C.h v1 - C.h v2) - (C.ρ * C.h v1 - C.d v1) - -(C.ρ * C.h v2 - C.d v2)
        = C.d v1 - C.d v2 by ring] at this
      exact this
    rcases C.d_cases v1 with a | a <;> rcases C.d_cases v2 with b | b
    · rw [a, b]
    · exfalso; rw [a, b] at h3
      have : (C.q : ℤ) ∣ C.p := by rw [show (C.q % C.p : ℤ) - (C.q % C.p - C.p) = C.p by ring] at h3; exact h3
      have := Int.le_of_dvd (by have := C.hp2; omega) this
      have := C.hpq; omega
    · exfalso; rw [a, b] at h3
      have : (C.q : ℤ) ∣ C.p := by
        rw [show (C.q % C.p : ℤ) - C.p - (C.q % C.p) = -C.p by ring] at h3; exact dvd_neg.1 h3
      have := Int.le_of_dvd (by have := C.hp2; omega) this
      have := C.hpq; omega
    · rw [a, b]
  · intro hd
    have : (C.q : ℤ) ∣ C.ρ * (C.h v1 - C.h v2) := by
      have := dvd_sub c1 c2
      rw [show C.ρ * C.h v1 - C.d v1 - (C.ρ * C.h v2 - C.d v2) = C.ρ * (C.h v1 - C.h v2) + (C.d v2 - C.d v1)
        by ring, hd, sub_self, add_zero] at this
      exact this
    exact C.hρ.symm.dvd_of_dvd_mul_left this

lemma bez : (C.P : ℤ) * C.p + C.Q * C.q = C.p * C.q + 1 := by exact_mod_cast C.hbez

lemma P_pos : 1 ≤ C.P := by
  by_contra h; push_neg at h
  have : C.P = 0 := by omega
  have h1 := C.hbez; rw [this, zero_mul, zero_add] at h1
  have := C.hQ
  have : C.Q * C.q < C.p * C.q := Nat.mul_lt_mul_of_pos_right C.hQ (by have := C.hpq; omega)
  omega

/-- Lemma 3.12, core: C21(v) and C11(v1) force v < v1 + (p − Q). -/
lemma l312 {v v1 : ℤ} (h1 : C.C21 v) (h2 : C.C11 v1) : v < v1 + (C.p - C.Q) := by
  obtain ⟨_, _, a1, a2⟩ := h1
  obtain ⟨_, _, b1, b2⟩ := h2
  have hb := C.bez
  have hQ := C.hQ
  by_contra hc; push_neg at hc
  have hq0 : (0 : ℤ) ≤ C.q := by positivity
  have hp0 : (0 : ℤ) ≤ C.p := by positivity
  have k1 : ((C.p : ℤ) - C.Q) * C.q ≤ (v - v1) * C.q :=
    mul_le_mul_of_nonneg_right (by push_cast at hc ⊢; omega) hq0
  have k2 : (C.b (v1 - C.R) : ℤ) * C.p ≤ ((C.P : ℤ) - 1) * C.p :=
    mul_le_mul_of_nonneg_right (by push_cast at b1 ⊢; omega) hp0
  have k3 : (0 : ℤ) ≤ (C.b v : ℤ) * C.p := by positivity
  have := C.hp2
  push_cast at *
  nlinarith

/-- Lemma 3.14, core: C11(v) and C21(v1) force v1 < v + R. -/
lemma l314 {v v1 : ℤ} (h1 : C.C11 v) (h2 : C.C21 v1) : v1 < v + C.R := by
  obtain ⟨_, _, a1, a2⟩ := h1
  obtain ⟨_, _, b1, b2⟩ := h2
  have hb := C.bez
  have hQ := C.hQ
  have hc2 := C.hc2
  by_contra hc; push_neg at hc
  have hq0 : (0 : ℤ) ≤ C.q := by positivity
  have hp0 : (0 : ℤ) ≤ C.p := by positivity
  have k1 : ((C.p : ℤ) - C.Q) * C.q ≤ (v1 - v) * C.q :=
    mul_le_mul_of_nonneg_right (by push_cast at hc ⊢; omega) hq0
  have k2 : (C.b (v - C.R) : ℤ) * C.p ≤ ((C.P : ℤ) - 1) * C.p :=
    mul_le_mul_of_nonneg_right (by push_cast at a1 ⊢; omega) hp0
  have k3 : (0 : ℤ) ≤ (C.b v1 : ℤ) * C.p := by positivity
  have := C.hp2
  push_cast at *
  nlinarith

/-- Lemma 3.9. -/
lemma l39 {v : ℤ} (h : C.S v) (hv : v < C.Q) : C.b v < C.b (v - C.R) ∧ C.b (v - C.R) < C.P := by
  rcases h with ⟨⟨_, _, a1, a2⟩, ⟨_, _, b1, b2⟩⟩ | ⟨⟨h1, _⟩, _⟩
  · refine ⟨?_, a1⟩
    have : (C.b v : ℤ) * C.p < C.b (v - C.R) * C.p := by linarith
    have := lt_of_mul_lt_mul_right this (by positivity)
    exact_mod_cast this
  · omega

/-- Lemma 3.10. -/
lemma l310 {v : ℤ} (h : C.S v) (hv : C.Q ≤ v) : C.P ≤ C.b (v - C.R) ∧ C.b (v - C.R) < C.b v := by
  rcases h with ⟨⟨_, h1, _⟩, _⟩ | ⟨⟨_, _, a1, a2⟩, ⟨_, _, b1, b2⟩⟩
  · omega
  · refine ⟨b1, ?_⟩
    have : (C.b (v - C.R) : ℤ) * C.p < C.b v * C.p := by linarith
    have := lt_of_mul_lt_mul_right this (by positivity)
    exact_mod_cast this

lemma S_range {v : ℤ} (h : C.S v) : 0 ≤ v ∧ v < C.p := by
  have := C.hQ
  rcases h with ⟨⟨a, b, _⟩, _⟩ | ⟨⟨a, b, _⟩, _⟩ <;> constructor <;> omega

/-- Lemma 3.18: a low and a high special integer have different d. -/
lemma l318 {v w : ℤ} (hv : C.S v) (hvl : v < C.Q) (hw : C.S w) (hwh : C.Q ≤ w) : C.d v ≠ C.d w := by
  intro hd
  have h1 := C.l39 hv hvl
  have h2 := C.l310 hw hwh
  have hdiv := (C.h_cong_iff w v).2 hd.symm
  have hbw := C.hb w
  unfold h at hdiv
  set X : ℤ := (C.b w : ℤ) - C.b (w - C.R) - ((C.b v : ℤ) - C.b (v - C.R))
  have hX0 : 0 < X := by simp only [X]; push_cast; omega
  have hX1 : X < C.q := by simp only [X]; push_cast; omega
  have := Int.le_of_dvd hX0 hdiv
  omega

lemma e_periodic (x : ℤ) : C.e (x + C.p) = C.e x := by
  have h1 := C.hea x
  have h2 := C.hea (x + C.p)
  have h3 : (C.p : ℤ) ∣ (C.e (x + C.p) : ℤ) - C.e x := by
    have := dvd_sub h2 h1
    rw [show (C.e (x + C.p) : ℤ) - (C.c - (x + C.p) * C.t) - ((C.e x : ℤ) - (C.c - x * C.t))
      = ((C.e (x + C.p) : ℤ) - C.e x) + C.p * C.t by ring] at this
    exact (dvd_add_left (dvd_mul_right _ _)).1 this
  have a1 := C.he x; have a2 := C.he (x + C.p)
  obtain ⟨k, hk⟩ := h3
  have hp0 : (0 : ℤ) < C.p := by have := C.hp2; omega
  have : k = 0 := by
    rcases lt_trichotomy k 0 with h | h | h
    · have : (C.p : ℤ) * k ≤ -C.p := by nlinarith
      omega
    · exact h
    · have : (C.p : ℤ) ≤ C.p * k := by nlinarith
      omega
  rw [this, mul_zero] at hk; omega

lemma b_eq_of_e_eq {x y : ℤ} (h : C.e x = C.e y) : C.b x = C.b y := by
  have h1 := dvd_sub (C.hbe x) (C.hbe y)
  rw [show C.ρ * C.b x - (C.K - C.e x) - (C.ρ * C.b y - (C.K - C.e y))
    = C.ρ * ((C.b x : ℤ) - C.b y) + ((C.e x : ℤ) - C.e y) by ring, h, sub_self, add_zero] at h1
  have h2 := C.hρ.symm.dvd_of_dvd_mul_left h1
  have a1 := C.hb x; have a2 := C.hb y
  obtain ⟨k, hk⟩ := h2
  have hq0 : (0 : ℤ) < C.q := by have := C.hpq; have := C.hp2; omega
  have : k = 0 := by
    rcases lt_trichotomy k 0 with h | h | h
    · have : (C.q : ℤ) * k ≤ -C.q := by nlinarith
      omega
    · exact h
    · have : (C.q : ℤ) ≤ C.q * k := by nlinarith
      omega
  rw [this, mul_zero] at hk; omega

lemma b_periodic (x : ℤ) : C.b (x + C.p) = C.b x := C.b_eq_of_e_eq (C.e_periodic x)

lemma b_sub_p (x : ℤ) : C.b (x - C.p) = C.b x := by
  have := C.b_periodic (x - C.p); rw [sub_add_cancel] at this; exact this.symm

lemma e_shift (x : ℤ) : (C.e (x - C.R) : ℤ) = C.e x + C.d x := by unfold d; ring

lemma d_char (x : ℤ) : C.d x = (C.q % C.p : ℤ) ↔ (C.e x : ℤ) + C.q % C.p < C.p := by
  have a1 := C.he (x - C.R)
  have hp0 : (0 : ℤ) < C.p := by have := C.hp2; omega
  have := C.e_shift x
  rcases C.d_cases x with h | h
  · rw [h]; simp only [true_iff]; push_cast at a1; omega
  · rw [h]; constructor
    · intro h'; omega
    · intro h'; push_cast at a1; omega

/-- affine relation: e(x1) + e(x2) ≡ e(x3) + e(x4) (mod p) when x1 + x2 = x3 + x4. -/
lemma e_affine {x1 x2 x3 x4 : ℤ} (hx : x1 + x2 = x3 + x4) :
    (C.p : ℤ) ∣ ((C.e x1 : ℤ) + C.e x2) - (C.e x3 + C.e x4) := by
  have := dvd_sub (dvd_add (C.hea x1) (C.hea x2)) (dvd_add (C.hea x3) (C.hea x4))
  rw [show (C.e x1 : ℤ) - (C.c - x1 * C.t) + ((C.e x2 : ℤ) - (C.c - x2 * C.t))
      - ((C.e x3 : ℤ) - (C.c - x3 * C.t) + ((C.e x4 : ℤ) - (C.c - x4 * C.t)))
      = ((C.e x1 : ℤ) + C.e x2) - (C.e x3 + C.e x4) + (x1 + x2 - (x3 + x4)) * C.t by ring,
    hx, sub_self, zero_mul, add_zero] at this
  exact this

/-- ρ·(b x1 + b x2 − b x3 − b x4) ≡ e x3 + e x4 − e x1 − e x2 (mod q). -/
lemma b4_cong (x1 x2 x3 x4 : ℤ) :
    (C.q : ℤ) ∣ C.ρ * ((C.b x1 : ℤ) + C.b x2 - C.b x3 - C.b x4)
      - (((C.e x3 : ℤ) + C.e x4) - (C.e x1 + C.e x2)) := by
  have := dvd_sub (dvd_add (C.hbe x1) (C.hbe x2)) (dvd_add (C.hbe x3) (C.hbe x4))
  rw [show C.ρ * C.b x1 - (C.K - C.e x1) + (C.ρ * C.b x2 - (C.K - C.e x2))
      - (C.ρ * C.b x3 - (C.K - C.e x3) + (C.ρ * C.b x4 - (C.K - C.e x4)))
      = C.ρ * ((C.b x1 : ℤ) + C.b x2 - C.b x3 - C.b x4)
        - (((C.e x3 : ℤ) + C.e x4) - (C.e x1 + C.e x2)) by ring] at this
  exact this

lemma d_two {x y z : ℤ} (h1 : C.d x ≠ C.d y) (h2 : C.d y ≠ C.d z) : C.d x = C.d z := by
  have hp0 : (0 : ℤ) < C.p := by have := C.hp2; omega
  rcases C.d_cases x with a | a <;> rcases C.d_cases y with b | b <;> rcases C.d_cases z with c | c <;>
    simp_all <;> omega

lemma low_of_sub {v : ℤ} (hv : C.Q ≤ v) (hv' : v < C.p) : 0 ≤ v - C.R ∧ v - C.R < C.Q := by
  have := C.hc1; have := C.hc2; have := C.hc3; have := C.hc4; constructor <;> omega

lemma not_dvd_of_pos_lt {X : ℤ} (h0 : 0 < X) (h1 : X < C.q) : ¬ (C.q : ℤ) ∣ X := by
  intro h; have := Int.le_of_dvd h0 h; omega

/-- Lemma 3.20. -/
lemma l320 {v' v1 : ℤ} (hv' : C.S v' ∨ C.Pm v') (hh : C.Q ≤ v') (hw : C.Pl (v' - C.R))
    (hv1 : C.S v1) (hv1l : v1 < C.Q) :
    C.Pp (v' - C.R) ∧ C.d (v' - C.R) ≠ C.d v1 := by
  have hQ := C.hQ
  -- C22(v')
  have c22 : C.C22 v' := by
    rcases hv' with (⟨⟨_, h, _⟩, _⟩ | ⟨_, h⟩) | (⟨⟨_, h, _⟩, _⟩ | ⟨h, _⟩)
    · omega
    · exact h
    · omega
    · exact h
  obtain ⟨_, hvp, a1, a2⟩ := c22
  have hwl := C.low_of_sub hh hvp
  have hPp : C.Pp (v' - C.R) := by
    rcases hw with h | h
    · exact h
    · exfalso
      rcases h with ⟨⟨_, _, h, _⟩, _⟩ | ⟨⟨h, _⟩, _⟩
      · omega
      · omega
  refine ⟨hPp, ?_⟩
  rcases hPp with ⟨⟨_, _, b1, b2⟩, _⟩ | ⟨⟨h, _⟩, _⟩
  swap; · omega
  intro hd
  have hdiv := (C.h_cong_iff (v' - C.R) v1).2 hd
  have l39 := C.l39 hv1 hv1l
  unfold h at hdiv
  set X : ℤ := (C.b (v' - C.R) : ℤ) - C.b (v' - C.R - C.R) - ((C.b v1 : ℤ) - C.b (v1 - C.R))
  have hX0 : 0 < X := by simp only [X]; push_cast; omega
  have hb := C.bez
  have hc2 := C.hc2
  have key : (C.p : ℤ) * ((C.b (v' - C.R) : ℤ) - C.b (v' - C.R - C.R)) < (C.p - C.R) * C.q := by
    push_cast at *; nlinarith
  have hp0 : (0 : ℤ) ≤ C.p := by positivity
  have k2 : (C.p : ℤ) * ((C.b (v1 - C.R) : ℤ) - C.b v1) ≤ C.p * ((C.P : ℤ) - 1) :=
    mul_le_mul_of_nonneg_left (by push_cast; omega) hp0
  have k3 : ((C.p : ℤ) - C.R) * C.q ≤ (C.Q : ℤ) * C.q :=
    mul_le_mul_of_nonneg_right (by push_cast; omega) (by positivity)
  have hX1 : (C.p : ℤ) * X < C.p * C.q := by
    simp only [X]; have := C.hp2; push_cast at *; nlinarith
  have hX2 : X < C.q := lt_of_mul_lt_mul_left hX1 hp0
  exact C.not_dvd_of_pos_lt hX0 hX2 hdiv

/-- Lemma 3.21. -/
lemma l321 {v' v1 : ℤ} (hv' : C.S v') (hh : C.Q ≤ v') (hw : C.S (v' - C.R) ∨ C.Pl (v' - C.R))
    (hv1 : C.S v1) (hv1l : v1 < C.Q) :
    C.Pp (v' - C.R) ∧ C.h v' = C.h (v' - C.R) := by
  have hQ := C.hQ
  have hvp := (C.S_range hv').2
  have hwl := C.low_of_sub hh hvp
  have l310 := C.l310 hv' hh
  have hPl : C.Pl (v' - C.R) := by
    rcases hw with h | h
    · exfalso
      rcases h with ⟨_, ⟨_, _, h, _⟩⟩ | ⟨⟨h, _⟩, _⟩
      · omega
      · omega
    · exact h
  obtain ⟨hPp, hd⟩ := C.l320 (Or.inl hv') hh hPl hv1 hv1l
  refine ⟨hPp, ?_⟩
  have hd2 : C.d v' ≠ C.d v1 := fun e => C.l318 hv1 hv1l hv' hh e.symm
  have hdd : C.d v' = C.d (v' - C.R) := C.d_two hd2 (Ne.symm hd)
  have hdiv := (C.h_cong_iff v' (v' - C.R)).2 hdd
  rcases hPp with ⟨⟨_, _, b1, _⟩, _⟩ | ⟨⟨h, _⟩, _⟩
  swap; · omega
  have hb1 := C.hb v'
  have hb2 := C.hb (v' - C.R)
  unfold h at hdiv ⊢
  obtain ⟨k, hk⟩ := hdiv
  have hq0 : (0 : ℤ) < C.q := by have := C.hpq; have := C.hp2; omega
  have : k = 0 := by
    rcases lt_trichotomy k 0 with h | h | h
    · have : (C.q : ℤ) * k ≤ -C.q := by nlinarith
      push_cast at *; omega
    · exact h
    · have : (C.q : ℤ) ≤ C.q * k := by nlinarith
      push_cast at *; omega
  rw [this, mul_zero] at hk; linarith

/-- Lemma 3.22. -/
lemma l322 {v' v1 : ℤ} (hv' : C.S v' ∨ C.Pp v') (hh : C.Q ≤ v') (hw : C.Pl (v' + C.R - C.p))
    (hv1 : C.S v1) (hv1l : v1 < C.Q) :
    C.Pm (v' + C.R - C.p) ∧ C.d (v' + C.R - C.p) ≠ C.d v1 := by
  have hQ := C.hQ
  have c12 : C.C12 v' := by
    rcases hv' with (⟨⟨_, h, _⟩, _⟩ | ⟨h, _⟩) | (⟨⟨_, h, _⟩, _⟩ | ⟨h, _⟩)
    · omega
    · exact h
    · omega
    · exact h
  obtain ⟨_, hvp, a1, a2⟩ := c12
  have hwR : v' + C.R - C.p - C.R = v' - C.p := by ring
  have hbw : C.b (v' + C.R - C.p - C.R) = C.b v' := by rw [hwR, C.b_sub_p]
  have hPm : C.Pm (v' + C.R - C.p) := by
    rcases hw with h | h
    · exfalso
      rcases h with ⟨⟨_, _, h, _⟩, _⟩ | ⟨⟨_, h, _⟩, _⟩
      · rw [hbw] at h; omega
      · have := C.hc2; have := C.hc3; omega
    · exact h
  refine ⟨hPm, ?_⟩
  rcases hPm with ⟨⟨_, _, b1, b2⟩, _⟩ | ⟨⟨_, h, _⟩, _⟩
  swap; · have := C.hc2; have := C.hc3; omega
  intro hd
  have hdiv := (C.h_cong_iff (v' + C.R - C.p) v1).2 hd
  have l39 := C.l39 hv1 hv1l
  unfold h at hdiv
  rw [hbw] at hdiv
  -- both h-values lie in [−q+1, −1], so they are equal
  have hb1 := C.hb v'
  have hb2 := C.hb (v' + C.R - C.p)
  have hb3 := C.hb (v1 - C.R)
  obtain ⟨k, hk⟩ := hdiv
  have hq0 : (0 : ℤ) < C.q := by have := C.hpq; have := C.hp2; omega
  have hk0 : k = 0 := by
    rcases lt_trichotomy k 0 with h | h | h
    · have : (C.q : ℤ) * k ≤ -C.q := by nlinarith
      push_cast at *; omega
    · exact h
    · have : (C.q : ℤ) ≤ C.q * k := by nlinarith
      push_cast at *; omega
  rw [hk0, mul_zero] at hk
  -- p(b v' − b w) > R q but p(b(v1−R) − b v1) ≤ p(P−1) < R q
  have hb := C.bez
  have hc2 := C.hc2
  have key : (C.R : ℤ) * C.q < C.p * ((C.b v' : ℤ) - C.b (v' + C.R - C.p)) := by
    push_cast at *; nlinarith
  have hp0 : (0 : ℤ) ≤ C.p := by positivity
  have k2 : (C.p : ℤ) * ((C.b (v1 - C.R) : ℤ) - C.b v1) ≤ C.p * ((C.P : ℤ) - 1) :=
    mul_le_mul_of_nonneg_left (by push_cast; omega) hp0
  have k3 : ((C.p : ℤ) - C.Q) * C.q ≤ (C.R : ℤ) * C.q :=
    mul_le_mul_of_nonneg_right (by push_cast; omega) (by positivity)
  have e : (C.b v' : ℤ) - C.b (v' + C.R - C.p) = C.b (v1 - C.R) - C.b v1 := by linarith
  rw [e] at key
  push_cast at *; nlinarith

/-- Lemma 3.23 (needs a high special v). -/
lemma l323 (hRQ : C.R + C.Q = C.p) {v' u v : ℤ} (hh : C.Q ≤ v') (hvp : v' < C.p) (hPl : C.Pl v')
    (hw : C.S (v' + C.R - C.p)) (hu : C.S u) (hul : u < C.Q) (hv : C.S v) (hvh : C.Q ≤ v) :
    C.d u = C.d v' := by
  have hQ := C.hQ
  have hwR : v' + C.R - C.p - C.R = v' - C.p := by ring
  have hbw : C.b (v' + C.R - C.p - C.R) = C.b v' := by rw [hwR, C.b_sub_p]
  -- w is low and special, so C11(w)
  have c11 : C.C11 (v' + C.R - C.p) := by
    have := C.hc2; have := C.hc3
    rcases hw with ⟨h, _⟩ | ⟨⟨h, _⟩, _⟩
    · exact h
    · omega
  obtain ⟨_, _, a1, a2⟩ := c11
  rw [hbw] at a1 a2
  -- v' ∈ P⁻ with C22
  have c22 : C.C22 v' ∧ C.b v' < C.P := by
    rcases hPl with (⟨⟨_, h, _⟩, _⟩ | ⟨⟨_, _, h, _⟩, _⟩) | (⟨⟨_, h, _⟩, _⟩ | ⟨h1, h2⟩)
    · omega
    · omega
    · omega
    · exact ⟨h1, h2⟩
  obtain ⟨⟨_, _, b1, b2⟩, b3⟩ := c22
  by_contra hne
  have hd1 : C.d v ≠ C.d u := fun e => C.l318 hu hul hv hvh e.symm
  have hdv : C.d v = C.d v' := C.d_two hd1 hne
  have hdiv := (C.h_cong_iff v v').2 hdv
  have l310 := C.l310 hv hvh
  have hbv := C.hb v
  unfold h at hdiv
  obtain ⟨k, hk⟩ := hdiv
  have hq0 : (0 : ℤ) < C.q := by have := C.hpq; have := C.hp2; omega
  have hX0 : 0 < ((C.b v : ℤ) - C.b (v - C.R)) - ((C.b v' : ℤ) - C.b (v' - C.R)) := by
    have := l310.2; omega
  have hX1 : ((C.b v : ℤ) - C.b (v - C.R)) - ((C.b v' : ℤ) - C.b (v' - C.R)) < 2 * C.q := by
    have := C.hb (v' - C.R); omega
  have hk1 : k = 1 := by
    rcases lt_trichotomy k 1 with h | h | h
    · have : k ≤ 0 := by omega
      have : (C.q : ℤ) * k ≤ 0 := by nlinarith
      linarith
    · exact h
    · have : (C.q : ℤ) * 2 ≤ C.q * k := by nlinarith
      linarith
  rw [hk1, mul_one] at hk
  -- p h(v') > −R q, and h(v') = h(v) − q ≤ −1 − P
  have hb := C.bez
  have key : -((C.R : ℤ) * C.q) < C.p * ((C.b v' : ℤ) - C.b (v' - C.R)) := by
    push_cast at *; nlinarith
  have e : (C.b v' : ℤ) - C.b (v' - C.R) = (C.b v : ℤ) - C.b (v - C.R) - C.q := by linarith
  rw [e] at key
  have hp0 : (0 : ℤ) ≤ C.p := by positivity
  have k2 : (C.p : ℤ) * ((C.b v : ℤ) - C.b (v - C.R) - C.q) ≤ C.p * (-1 - (C.P : ℤ)) :=
    mul_le_mul_of_nonneg_left (by push_cast at *; omega) hp0
  have hR : (C.R : ℤ) = C.p - C.Q := by omega
  rw [hR] at key
  push_cast at *; nlinarith

/-- f(v) = v − r* mod p. -/
def f (v : ℤ) : ℤ := if C.R ≤ v then v - C.R else v - C.R + C.p

lemma f_range {v : ℤ} (h0 : 0 ≤ v) (h1 : v < C.p) : 0 ≤ C.f v ∧ C.f v < C.p := by
  unfold f; have := C.hc3; split_ifs <;> constructor <;> omega

/-- two low special integers are closer than p − Q. -/
lemma low_close {v w : ℤ} (hv : C.S v) (hvl : v < C.Q) (hw : C.S w) (hwl : w < C.Q) :
    v < w + (C.p - C.Q) ∧ w < v + (C.p - C.Q) := by
  have c1 : C.C11 v ∧ C.C21 v := by
    rcases hv with h | ⟨⟨h, _⟩, _⟩
    · exact h
    · omega
  have c2 : C.C11 w ∧ C.C21 w := by
    rcases hw with h | ⟨⟨h, _⟩, _⟩
    · exact h
    · omega
  exact ⟨C.l312 c1.2 c2.1, C.l312 c2.2 c1.1⟩

/-- Lemma 3.25. -/
lemma l325 {v : ℤ} (hv : C.S v) : ¬ C.S (C.f v) := by
  intro hf
  have hQ := C.hQ; have := C.hc1; have := C.hc2; have := C.hc3; have := C.hc4
  obtain ⟨hv0, hv1⟩ := C.S_range hv
  unfold f at hf
  by_cases hR : C.R ≤ v
  · rw [if_pos hR] at hf
    by_cases hl : v < C.Q
    · -- both low
      have := C.low_close hv hl hf (by omega)
      omega
    · push_neg at hl
      -- v high, v − R low: C22(v) says b(v−R) ≥ P, C21(v−R) says b(v−R) < P
      have h1 := (C.l310 hv hl).1
      rcases hf with ⟨_, ⟨_, _, h2, _⟩⟩ | ⟨⟨h, _⟩, _⟩
      · omega
      · omega
  · push_neg at hR
    rw [if_neg (by omega)] at hf
    have hl : v < C.Q := by omega
    by_cases hl2 : v - C.R + C.p < C.Q
    · have := C.low_close hv hl hf hl2
      omega
    · push_neg at hl2
      -- v low special: C11(v) gives b(v−R) < P; f v high special: C12 gives b(v−R+p) ≥ P
      have h1 := (C.l39 hv hl).2
      have h2 : C.P ≤ C.b (v - C.R + C.p) := by
        rcases hf with ⟨⟨_, h, _⟩, _⟩ | ⟨⟨_, _, h, _⟩, _⟩
        · omega
        · exact h
      rw [C.b_periodic] at h2
      omega

lemma C11_of_low {x : ℤ} (hx : x < C.Q) (h : C.S x ∨ C.Pp x) : C.C11 x := by
  rcases h with (⟨h, _⟩ | ⟨⟨h, _⟩, _⟩) | (⟨h, _⟩ | ⟨⟨h, _⟩, _⟩)
  · exact h
  · omega
  · exact h
  · omega

/-- Lemma 3.28 (v0 any low special integer with g ≤ v0). -/
lemma l328 {v v0 : ℤ} (hv0 : C.S v0) (hv0l : v0 < C.Q) (hv : C.S v) (hvh : C.Q ≤ v)
    (hS0 : C.Pl (v - C.R)) (hg0 : 0 ≤ 2 * v0 + C.R - v) (hg1 : 2 * v0 + C.R - v ≤ v0) :
    ¬ (C.S (2 * v0 + C.R - v) ∨ C.Pp (2 * v0 + C.R - v)) := by
  intro hg
  have hQ := C.hQ
  have hvp := (C.S_range hv).2
  obtain ⟨hPw, hhw⟩ := C.l321 hv hvh (Or.inr hS0) hv0 hv0l
  have hdw := (C.l320 (Or.inl hv) hvh hS0 hv0 hv0l).2
  have hdv : C.d v = C.d (v - C.R) := (C.h_cong_iff v (v - C.R)).1 (by rw [hhw, sub_self]; exact dvd_zero _)
  -- C11(g) and C21(v0)
  obtain ⟨_, _, g1, g2⟩ := C.C11_of_low (by omega) hg
  have hgR : 2 * v0 + C.R - v - C.R = 2 * v0 - v := by ring
  rw [hgR] at g1 g2
  have c21 : C.C21 v0 := by
    rcases hv0 with ⟨_, h⟩ | ⟨⟨h, _⟩, _⟩
    · exact h
    · omega
  obtain ⟨_, _, a1, a2⟩ := c21
  have hb0 : C.b v0 < C.b (2 * v0 - v) := by
    have hq0 : (0 : ℤ) ≤ C.q := by positivity
    have : (2 * v0 + C.R - v) * (C.q : ℤ) ≤ v0 * C.q := mul_le_mul_of_nonneg_right hg1 hq0
    have : (C.b v0 : ℤ) * C.p < C.b (2 * v0 - v) * C.p := by linarith
    have := lt_of_mul_lt_mul_right this (by positivity)
    exact_mod_cast this
  -- E = 0
  have hE : ((C.e v0 : ℤ) + C.e (v0 - C.R)) - (C.e (v - C.R) + C.e (2 * v0 - v)) = 0 := by
    have haff := C.e_affine (x1 := v - C.R) (x2 := 2 * v0 - v) (x3 := v0) (x4 := v0 - C.R) (by ring)
    have s0 := C.e_shift v0
    have s1 := C.e_shift v
    have s2 := C.e_shift (v - C.R)
    have c0 := C.d_char v0
    have c1 := C.d_char v
    have c2 := C.d_char (v - C.R)
    have k0 := C.d_cases v0
    have k1 := C.d_cases v
    have k2 := C.d_cases (v - C.R)
    have e1 := C.he v0; have e2 := C.he (v - C.R); have e3 := C.he (2 * v0 - v); have e4 := C.he v
    have e5 := C.he (v0 - C.R); have e6 := C.he (v - C.R - C.R)
    have hp0 : (0 : ℤ) < C.p := by have := C.hp2; omega
    have hm0 := Int.emod_nonneg (C.q : ℤ) hp0.ne'
    have hm1 := Int.emod_lt_of_pos (C.q : ℤ) hp0
    set qp := (C.q : ℤ) % C.p
    -- the target value lies in [0, p)
    have hrange : 0 ≤ (C.e v0 : ℤ) + C.e (v0 - C.R) - C.e (v - C.R) ∧
        (C.e v0 : ℤ) + C.e (v0 - C.R) - C.e (v - C.R) < C.p := by
      rcases k0 with k0 | k0
      · have hw' : C.d (v - C.R) = qp - C.p := by
          rcases k2 with k2 | k2
          · exact absurd (k2.trans k0.symm) hdw
          · exact k2
        rw [hw'] at hdv
        constructor <;> push_cast at * <;> omega
      · have hw' : C.d (v - C.R) = qp := by
          rcases k2 with k2 | k2
          · exact k2
          · exact absurd (k2.trans k0.symm) hdw
        rw [hw'] at hdv
        constructor <;> push_cast at * <;> omega
    obtain ⟨s, hs⟩ := haff
    have : s = 0 := by
      rcases lt_trichotomy s 0 with h | h | h
      · have : (C.p : ℤ) * s ≤ -C.p := by nlinarith
        push_cast at *; omega
      · exact h
      · have : (C.p : ℤ) ≤ C.p * s := by nlinarith
        push_cast at *; omega
    rw [this, mul_zero] at hs; linarith
  have hX := C.b4_cong (v - C.R) (2 * v0 - v) v0 (v0 - C.R)
  rw [hE, sub_zero] at hX
  have hX2 := C.hρ.symm.dvd_of_dvd_mul_left hX
  have l39 := C.l39 hv0 hv0l
  have l310 := C.l310 hv hvh
  have hX0 : 0 < (C.b (v - C.R) : ℤ) + C.b (2 * v0 - v) - C.b v0 - C.b (v0 - C.R) := by omega
  have hXq := Int.le_of_dvd hX0 hX2
  -- 2 b(v−R) = b v + b(v − 2R) ≤ q − 1 + P − 1
  have hw11 := C.C11_of_low (C.low_of_sub hvh hvp).2 (Or.inr hPw)
  obtain ⟨_, _, w1, _⟩ := hw11
  unfold h at hhw
  have hbv := C.hb v
  have hb := C.bez
  have hP3 : (C.q : ℤ) + 4 ≤ 3 * C.P := by push_cast at *; omega
  have hQ3 : 2 * (C.p : ℤ) + 1 ≤ 3 * C.Q := by
    have := C.h9; have := C.hc2; have := C.hc1; omega
  have hp0 : (0 : ℤ) ≤ C.p := by positivity
  have hq0 : (0 : ℤ) ≤ C.q := by positivity
  have m1 := mul_le_mul_of_nonneg_left hP3 hp0
  have m2 := mul_le_mul_of_nonneg_right hQ3 hq0
  have := C.hp2
  push_cast at *
  nlinarith

lemma S_not_Pp {v : ℤ} (h : C.S v) : ¬ C.Pp v := by
  rintro (⟨⟨_, h1, _⟩, h2⟩ | ⟨⟨h1, _⟩, h2⟩) <;>
  rcases h with ⟨⟨_, a1, _⟩, ⟨_, _, a2, _⟩⟩ | ⟨⟨a1, _⟩, ⟨_, _, a2, _⟩⟩ <;> omega

lemma S_not_Pm {v : ℤ} (h : C.S v) : ¬ C.Pm v := by
  rintro (⟨⟨_, h1, _⟩, h2⟩ | ⟨⟨h1, _⟩, h2⟩) <;>
  rcases h with ⟨⟨_, a1, a3, _⟩, _⟩ | ⟨⟨a1, _, a3, _⟩, _⟩ <;> omega

lemma Pp_not_Pm {v : ℤ} (h : C.Pp v) : ¬ C.Pm v := by
  rintro (⟨⟨_, h1, h3, _⟩, h2⟩ | ⟨⟨h1, _⟩, h2⟩) <;>
  rcases h with ⟨⟨_, a1, _⟩, a2⟩ | ⟨⟨a1, _, a3, _⟩, _⟩ <;> omega

open Classical

/-- the index set [0, p). -/
def I : Finset ℤ := Finset.Ico 0 C.p
noncomputable def SS : Finset ℤ := C.I.filter C.S
noncomputable def NN : Finset ℤ := C.I.filter (fun v => ¬ C.S v ∧ ¬ C.Pl v)
noncomputable def UU : Finset ℤ := C.I.filter (fun v => C.S v ∨ C.Pp v)
noncomputable def LL : Finset ℤ := C.I.filter (fun v => C.S v ∨ C.Pm v)

lemma card_I : (C.I.card : ℤ) = C.p := by
  unfold I; rw [Int.card_Ico]; simp

/-- |S| − |N| = |S ∪ P⁺| + |S ∪ P⁻| − p. -/
lemma SN_eq : (C.SS.card : ℤ) - C.NN.card = C.UU.card + C.LL.card - C.p := by
  have h1 : C.UU ∩ C.LL = C.SS := by
    unfold UU LL SS; rw [← Finset.filter_and]
    apply Finset.filter_congr
    intro v _
    constructor
    · rintro ⟨h | h, h' | h'⟩
      · exact h
      · exact h
      · exact h'
      · exact absurd h' (C.Pp_not_Pm h)
    · intro h; exact ⟨Or.inl h, Or.inl h⟩
  have h2 : C.UU ∪ C.LL = C.I.filter (fun v => ¬ (¬ C.S v ∧ ¬ C.Pl v)) := by
    unfold UU LL; rw [← Finset.filter_or]
    apply Finset.filter_congr
    intro v _; unfold Pl; tauto
  have i1 := Finset.card_union_add_card_inter C.UU C.LL
  have i2 := Finset.card_filter_add_card_filter_not (s := C.I) (fun v => ¬ C.S v ∧ ¬ C.Pl v)
  rw [h1] at i1
  rw [h2] at i1
  have hI := C.card_I
  unfold NN
  push_cast at *
  omega

noncomputable def lowS : Finset ℤ := C.SS.filter (· < C.Q)
noncomputable def highS : Finset ℤ := C.SS.filter (fun v => ¬ v < C.Q)

lemma card_SS_split : C.SS.card = C.lowS.card + C.highS.card :=
  (Finset.card_filter_add_card_filter_not (s := C.SS) (· < C.Q)).symm

lemma mem_lowS {v : ℤ} : v ∈ C.lowS ↔ C.S v ∧ v < C.Q := by
  unfold lowS SS I; simp only [Finset.mem_filter, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨_, h⟩, h'⟩; exact ⟨h, h'⟩
  · rintro ⟨h, h'⟩; exact ⟨⟨C.S_range h, h⟩, h'⟩

lemma mem_highS {v : ℤ} : v ∈ C.highS ↔ C.S v ∧ C.Q ≤ v := by
  unfold highS SS I; simp only [Finset.mem_filter, Finset.mem_Ico, not_lt]
  constructor
  · rintro ⟨⟨_, h⟩, h'⟩; exact ⟨h, h'⟩
  · rintro ⟨h, h'⟩; exact ⟨⟨C.S_range h, h⟩, h'⟩

lemma card_highS : C.highS.card ≤ C.p - C.Q := by
  have : C.highS ⊆ Finset.Ico (C.Q : ℤ) C.p := by
    intro v hv; rw [C.mem_highS] at hv; rw [Finset.mem_Ico]; exact ⟨hv.2, (C.S_range hv.1).2⟩
  have := Finset.card_le_card this
  rw [Int.card_Ico] at this
  have := C.hQ
  omega

lemma card_lowS : C.lowS.card ≤ C.p - C.Q := by
  rcases C.lowS.eq_empty_or_nonempty with h | h
  · rw [h]; simp
  · set m := C.lowS.min' h
    have hm := C.lowS.min'_mem h
    rw [C.mem_lowS] at hm
    have : C.lowS ⊆ Finset.Ico m (m + (C.p - C.Q)) := by
      intro v hv
      have hle := C.lowS.min'_le v hv
      rw [C.mem_lowS] at hv
      rw [Finset.mem_Ico]
      exact ⟨hle, (C.low_close hv.1 hv.2 hm.1 hm.2).1⟩
    have := Finset.card_le_card this
    rw [Int.card_Ico] at this
    have := C.hQ
    omega

/-- the standing hypothesis of the proof: |S ∪ P±| > 2p/3. -/
structure Big : Prop where
  hU : 2 * (C.p : ℤ) < 3 * C.UU.card
  hL : 2 * (C.p : ℤ) < 3 * C.LL.card

lemma SN_big (hB : C.Big) : (C.p : ℤ) < 3 * ((C.SS.card : ℤ) - C.NN.card) := by
  have := C.SN_eq; have := hB.hU; have := hB.hL; linarith

lemma SS_big (hB : C.Big) : (C.p : ℤ) < 3 * C.SS.card := by
  have := C.SN_big hB; have : (0 : ℤ) ≤ C.NN.card := by positivity
  linarith

lemma lowS_nonempty (hB : C.Big) : C.lowS.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]; intro h
  have h1 := C.card_SS_split; rw [h, Finset.card_empty, zero_add] at h1
  have := C.card_highS; have := C.SS_big hB; have := C.hc2; have := C.h9; have := C.hQ
  push_cast at *; omega

lemma highS_nonempty (hB : C.Big) : C.highS.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]; intro h
  have h1 := C.card_SS_split; rw [h, Finset.card_empty, add_zero] at h1
  have := C.card_lowS; have := C.SS_big hB; have := C.hc2; have := C.h9; have := C.hQ
  push_cast at *; omega

/-- f is injective on [0, p). -/
lemma f_inj {v w : ℤ} (hv : 0 ≤ v ∧ v < C.p) (hw : 0 ≤ w ∧ w < C.p) (e : C.f v = C.f w) : v = w := by
  unfold f at e; split_ifs at e <;> omega

/-- |S| − |N| ≤ |S0|, where S0 = {v ∈ S : f v ∈ P}. -/
lemma SN_le_S0 : (C.SS.card : ℤ) - C.NN.card ≤ (C.SS.filter (fun v => C.Pl (C.f v))).card := by
  have hmap : Set.MapsTo C.f (C.SS.filter (fun v => ¬ C.Pl (C.f v)) : Set ℤ) (C.NN : Set ℤ) := by
    intro v hv
    simp only [SS, I, Finset.coe_filter, Finset.mem_filter, Finset.mem_Ico, Set.mem_setOf_eq] at hv
    simp only [NN, I, Finset.coe_filter, Finset.mem_Ico, Set.mem_setOf_eq]
    exact ⟨C.f_range hv.1.1.1 hv.1.1.2, C.l325 hv.1.2, hv.2⟩
  have hinj : Set.InjOn C.f (C.SS.filter (fun v => ¬ C.Pl (C.f v)) : Set ℤ) := by
    intro v hv w hw e
    simp only [SS, I, Finset.coe_filter, Finset.mem_filter, Finset.mem_Ico, Set.mem_setOf_eq] at hv hw
    exact C.f_inj hv.1.1 hw.1.1 e
  have h1 := Finset.card_le_card_of_injOn _ hmap hinj
  have h2 := Finset.card_filter_add_card_filter_not (s := C.SS) (fun v => C.Pl (C.f v))
  push_cast at *
  omega

lemma chainZ : (C.R : ℤ) < C.Q ∧ (C.p : ℤ) ≤ C.Q + C.R ∧ 2 * (C.R : ℤ) < C.p ∧ (C.Q : ℤ) < C.p ∧
    3 * (C.R : ℤ) < C.p ∧ 1 ≤ (C.R : ℤ) := by
  have := C.hc1; have := C.hc2; have := C.hc3; have := C.hc4; have := C.h9; have := C.hQ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

section V0
variable (hB : C.Big)
include hB

/-- v0: the largest low special integer. -/
noncomputable def v0 : ℤ := C.lowS.max' (C.lowS_nonempty hB)

lemma v0_spec : C.S (C.v0 hB) ∧ C.v0 hB < C.Q := C.mem_lowS.1 (C.lowS.max'_mem _)

lemma v0_max {v : ℤ} (hv : C.S v) (hl : v < C.Q) : v ≤ C.v0 hB :=
  C.lowS.le_max' v (C.mem_lowS.2 ⟨hv, hl⟩)

lemma v0_close {v : ℤ} (hv : C.S v) (hl : v < C.Q) : C.v0 hB - (C.p - C.Q) < v := by
  have := (C.low_close (C.v0_spec hB).1 (C.v0_spec hB).2 hv hl).1; push_cast at this; omega

/-- Case 1: v0 < r*. -/
lemma case1 (h1 : C.v0 hB < C.R) : False := by
  obtain ⟨z1, z2, z3, z4, z5, z6⟩ := C.chainZ
  have hmap : Set.MapsTo (fun v : ℤ => if v < C.Q then v else v - C.p + C.R) (C.SS : Set ℤ)
      (Finset.Ico (0 : ℤ) C.R : Set ℤ) := by
    intro v hv
    simp only [SS, I, Finset.coe_filter, Finset.mem_Ico, Set.mem_setOf_eq] at hv
    simp only [Finset.coe_Ico, Set.mem_Ico]
    split_ifs with h
    · have := C.v0_max hB hv.2 h; omega
    · omega
  have hinj : Set.InjOn (fun v : ℤ => if v < C.Q then v else v - C.p + C.R) (C.SS : Set ℤ) := by
    intro v hv w hw e
    simp only [SS, I, Finset.coe_filter, Finset.mem_Ico, Set.mem_setOf_eq] at hv hw
    simp only at e
    split_ifs at e with h h' h'
    · exact e
    · exfalso
      -- v low, w high, w = v − R + p = f v
      have hf : C.f v = w := by
        unfold f; rw [if_neg (by have := C.v0_max hB hv.2 h; omega)]; omega
      exact C.l325 hv.2 (hf ▸ hw.2)
    · exfalso
      have hf : C.f w = v := by
        unfold f; rw [if_neg (by have := C.v0_max hB hw.2 h'; omega)]; omega
      exact C.l325 hw.2 (hf ▸ hv.2)
    · omega
  have hc := Finset.card_le_card_of_injOn _ hmap hinj
  rw [Int.card_Ico] at hc
  have := C.SS_big hB; have := C.h9
  have : (C.SS.card : ℤ) ≤ C.R := by
    have : ((C.R : ℤ) - 0).toNat = C.R := by simp
    rw [this] at hc; exact_mod_cast hc
  omega

/-- Case 3: Q − R ≤ v0. -/
lemma case3 (h3 : (C.Q : ℤ) - C.R ≤ C.v0 hB) : False := by
  obtain ⟨z1, z2, z3, z4, z5, z6⟩ := C.chainZ
  obtain ⟨hv0S, hv0l⟩ := C.v0_spec hB
  set v0 := C.v0 hB
  set H : ℤ → ℤ := fun v => if v < C.Q then v else if v ≤ v0 + C.R then v - C.R else 2 * v0 + C.R - v
  set S0 := C.SS.filter (fun v => C.Pl (C.f v))
  have hcat : ∀ v ∈ S0, (v < C.Q → C.S (H v)) ∧ (C.Q ≤ v → v ≤ v0 + C.R → C.Pp (H v)) ∧
      (C.Q ≤ v → v0 + C.R < v → ¬ (C.S (H v) ∨ C.Pp (H v))) ∧ v0 - C.R < H v ∧ H v ≤ v0 := by
    intro v hv
    simp only [S0, SS, I, Finset.mem_filter, Finset.mem_Ico] at hv
    obtain ⟨⟨⟨hv0', hvp⟩, hvS⟩, hPl⟩ := hv
    have hfv : ∀ h : C.Q ≤ v, C.f v = v - C.R := fun h => by unfold f; rw [if_pos (by omega)]
    refine ⟨fun h => ?_, fun h h' => ?_, fun h h' => ?_, ?_, ?_⟩
    · simp only [H, if_pos h]; exact hvS
    · simp only [H, if_neg (show ¬ v < C.Q by omega), if_pos h']
      rw [hfv h] at hPl
      exact (C.l320 (Or.inl hvS) h hPl hv0S hv0l).1
    · simp only [H, if_neg (show ¬ v < C.Q by omega), if_neg (show ¬ v ≤ v0 + C.R by omega)]
      rw [hfv h] at hPl
      exact C.l328 hv0S hv0l hvS h hPl (by omega) (by omega)
    · simp only [H]; split_ifs with a b
      · have := C.v0_close hB hvS a; omega
      · omega
      · omega
    · simp only [H]; split_ifs with a b
      · exact C.v0_max hB hvS a
      · omega
      · omega
  have hmap : Set.MapsTo H (S0 : Set ℤ) (Finset.Ico (v0 - C.R + 1) (v0 + 1) : Set ℤ) := by
    intro v hv
    have := hcat v hv
    simp only [Finset.coe_Ico, Set.mem_Ico]; omega
  have hinj : Set.InjOn H (S0 : Set ℤ) := by
    intro v hv w hw e
    have cv := hcat v hv; have cw := hcat w hw
    have hv' := hv; have hw' := hw
    simp only [S0, SS, I, Finset.coe_filter, Finset.mem_filter, Finset.mem_Ico, Set.mem_setOf_eq] at hv' hw'
    by_cases a : v < C.Q <;> by_cases b : w < C.Q
    · simp only [H, if_pos a, if_pos b] at e; exact e
    · exfalso
      have hSv := cv.1 a
      by_cases b' : w ≤ v0 + C.R
      · exact C.S_not_Pp hSv (e ▸ cw.2.1 (by omega) b')
      · exact cw.2.2.1 (by omega) (by omega) (Or.inl (e ▸ hSv))
    · exfalso
      have hSw := cw.1 b
      by_cases a' : v ≤ v0 + C.R
      · exact C.S_not_Pp hSw (e ▸ cv.2.1 (by omega) a')
      · exact cv.2.2.1 (by omega) (by omega) (Or.inl (e.symm ▸ hSw))
    · by_cases a' : v ≤ v0 + C.R <;> by_cases b' : w ≤ v0 + C.R
      · simp only [H, if_neg a, if_neg b, if_pos a', if_pos b'] at e; omega
      · exfalso; exact cw.2.2.1 (by omega) (by omega) (Or.inr (e ▸ cv.2.1 (by omega) a'))
      · exfalso; exact cv.2.2.1 (by omega) (by omega) (Or.inr (e.symm ▸ cw.2.1 (by omega) b'))
      · simp only [H, if_neg a, if_neg b, if_neg a', if_neg b'] at e; omega
  have hc := Finset.card_le_card_of_injOn _ hmap hinj
  rw [Int.card_Ico] at hc
  have h0 : (C.SS.card : ℤ) - C.NN.card ≤ (S0.card : ℤ) := C.SN_le_S0
  have := C.SN_big hB
  rw [show v0 + 1 - (v0 - C.R + 1) = (C.R : ℤ) by ring, Int.toNat_natCast] at hc
  have : (S0.card : ℤ) ≤ C.R := by exact_mod_cast hc
  omega

end V0

lemma Nn_of {x : ℤ} (h0 : 0 ≤ x) (h1 : x < C.p) (hS : ¬ C.S x) (hP : ¬ C.Pp x) (hM : ¬ C.Pm x) :
    C.Nn x := ⟨h0, h1, hS, fun h => h.elim hP hM⟩

lemma C21_of_low {x : ℤ} (hx : x < C.Q) (h : C.S x ∨ C.Pm x) : C.C21 x := by
  rcases h with (⟨_, h⟩ | ⟨⟨h, _⟩, _⟩) | (⟨h, _⟩ | ⟨⟨h, _⟩, _⟩)
  · exact h
  · omega
  · exact h
  · omega

lemma e_inj {x y : ℤ} (hx : 0 ≤ x ∧ x < C.p) (hy : 0 ≤ y ∧ y < C.p) (h : C.e x = C.e y) : x = y := by
  have h1 := dvd_sub (C.hea x) (C.hea y)
  rw [show (C.e x : ℤ) - (C.c - x * C.t) - ((C.e y : ℤ) - (C.c - y * C.t)) = (x - y) * C.t by
    rw [h]; ring] at h1
  have h2 := C.ht.symm.dvd_of_dvd_mul_right h1
  obtain ⟨k, hk⟩ := h2
  have hp0 : (0 : ℤ) < C.p := by have := C.hp2; omega
  have : k = 0 := by
    rcases lt_trichotomy k 0 with h | h | h
    · have : (C.p : ℤ) * k ≤ -C.p := by nlinarith
      omega
    · exact h
    · have : (C.p : ℤ) ≤ C.p * k := by nlinarith
      omega
  rw [this, mul_zero] at hk; omega

/-- at most three v ∈ [0, p) have e(v) ≥ p − 3. -/
lemma card_top3 : ((Finset.Ico (0 : ℤ) C.p).filter (fun x => C.p ≤ C.e x + 3)).card ≤ 3 := by
  have hmap : Set.MapsTo (fun x => (C.e x : ℤ)) ((Finset.Ico (0 : ℤ) C.p).filter (fun x => C.p ≤ C.e x + 3) : Set ℤ)
      (Finset.Ico ((C.p : ℤ) - 3) C.p : Set ℤ) := by
    intro x hx
    simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_setOf_eq] at hx
    simp only [Finset.coe_Ico, Set.mem_Ico]
    have := C.he x; omega
  have hinj : Set.InjOn (fun x => (C.e x : ℤ)) ((Finset.Ico (0 : ℤ) C.p).filter (fun x => C.p ≤ C.e x + 3) : Set ℤ) := by
    intro x hx y hy e
    simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_setOf_eq] at hx hy
    exact C.e_inj hx.1 hy.1 (by simp only at e; exact_mod_cast e)
  have := Finset.card_le_card_of_injOn _ hmap hinj
  rw [Int.card_Ico] at this
  have h3 : ((C.p : ℤ) - (C.p - 3)).toNat = 3 := by omega
  rw [h3] at this; exact this

/-- every value in [0, p) is attained by e on [0, p). -/
lemma e_surj {y : ℤ} (hy : 0 ≤ y ∧ y < C.p) : ∃ x : ℤ, (0 ≤ x ∧ x < C.p) ∧ (C.e x : ℤ) = y := by
  have hmap : Set.MapsTo (fun x => (C.e x : ℤ)) (Finset.Ico (0 : ℤ) C.p : Set ℤ) (Finset.Ico (0 : ℤ) C.p : Set ℤ) := by
    intro x _; simp only [Finset.coe_Ico, Set.mem_Ico]; have := C.he x; omega
  have hinj : Set.InjOn (fun x => (C.e x : ℤ)) (Finset.Ico (0 : ℤ) C.p : Set ℤ) := by
    intro x hx z hz e
    simp only [Finset.coe_Ico, Set.mem_Ico] at hx hz
    exact C.e_inj hx hz (by simp only at e; exact_mod_cast e)
  have himg : (Finset.Ico (0 : ℤ) C.p).image (fun x => (C.e x : ℤ)) = Finset.Ico (0 : ℤ) C.p := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
      exact hmap (Finset.mem_coe.2 hx)
    · rw [Finset.card_image_of_injOn hinj]
  have : y ∈ (Finset.Ico (0 : ℤ) C.p).image (fun x => (C.e x : ℤ)) := by
    rw [himg, Finset.mem_Ico]; exact hy
  obtain ⟨x, hx, hxy⟩ := Finset.mem_image.1 this
  exact ⟨x, Finset.mem_Ico.1 hx, by simpa using hxy⟩

lemma surj_of_card {s : Finset ℤ} {φ : ℤ → ℤ} {n : ℤ} (hmap : Set.MapsTo φ (s : Set ℤ) (Finset.Ico 0 n : Set ℤ))
    (hinj : Set.InjOn φ (s : Set ℤ)) (hn : 0 ≤ n) (hcard : n ≤ s.card) :
    ∀ x, 0 ≤ x → x < n → ∃ v ∈ s, φ v = x := by
  have himg : s.image φ = Finset.Ico 0 n := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
      exact hmap (Finset.mem_coe.2 hx)
    · rw [Finset.card_image_of_injOn hinj, Int.card_Ico]; omega
  intro x h0 h1
  have : x ∈ s.image φ := by rw [himg, Finset.mem_Ico]; exact ⟨h0, h1⟩
  obtain ⟨v, hv, hvx⟩ := Finset.mem_image.1 this
  exact ⟨v, hv, hvx⟩

lemma mem_SS {v : ℤ} : v ∈ C.SS ↔ C.S v := by
  unfold SS I; rw [Finset.mem_filter, Finset.mem_Ico]
  exact ⟨fun h => h.2, fun h => ⟨C.S_range h, h⟩⟩

section Case2
variable (hB : C.Big)
include hB

/-- Claim 3.29. -/
lemma claim329 (h2a : (C.R : ℤ) ≤ C.v0 hB) (h2b : C.v0 hB ≤ (C.Q : ℤ) - C.R - 1)
    {v : ℤ} (hv : C.S v) (hvl : v < C.v0 hB) :
    (C.Q ≤ 2 * C.v0 hB - v + C.R ∧ 2 * C.v0 hB - v + C.R < C.p ∧ ¬ C.S (2 * C.v0 hB - v + C.R))
      ∨ C.Nn (2 * C.v0 hB - v - C.R) ∨ C.Nn (2 * C.v0 hB - v) ∨ C.Nn (2 * C.v0 hB - v + C.R) := by
  obtain ⟨z1, z2, z3, z4, z5, z6⟩ := C.chainZ
  obtain ⟨hv0S, hv0l⟩ := C.v0_spec hB
  set v0 := C.v0 hB
  have hvl' : v < C.Q := by omega
  have hclose := C.v0_close hB hv hvl'
  have hv0' := (C.S_range hv).1
  by_cases hi : v ≤ 2 * v0 + C.R - C.Q
  · set w := 2 * v0 - v + C.R
    have hw1 : (C.Q : ℤ) ≤ w := by omega
    have hw2 : w < C.p := by omega
    by_cases hSw : C.S w
    · right; right; left
      have hfw : C.f w = 2 * v0 - v := by unfold f; rw [if_pos (by omega)]; ring
      have hPl : ¬ C.Pl (w - C.R) := by
        intro hPl
        have := C.l328 hv0S hv0l hSw hw1 hPl (by omega) (by omega)
        apply this; left
        rw [show 2 * v0 + C.R - w = v by ring]; exact hv
      refine ⟨by omega, by omega, ?_, ?_⟩
      · rw [← hfw]; exact C.l325 hSw
      · rw [show 2 * v0 - v = w - C.R by ring]; exact hPl
    · left; exact ⟨hw1, hw2, hSw⟩
  · push_neg at hi
    set u := 2 * v0 - v
    have hu1 : v0 < u := by omega
    have hu2 : u ≤ (C.Q : ℤ) - C.R - 1 := by omega
    have hSu : ¬ C.S u := fun h => by have := C.v0_max hB h (by omega); omega
    by_cases hPl : C.Pl u
    · rcases hPl with hPp | hPm
      · -- u ∈ P⁺: u + R ∈ N
        right; right; right
        have hc11 : C.C11 u ∧ C.P ≤ C.b u := by
          rcases hPp with h | ⟨⟨h, _⟩, _⟩
          · exact h
          · omega
        refine C.Nn_of (by omega) (by omega) ?_ ?_ ?_
        · intro h
          have := C.l314 hc11.1 (C.C21_of_low (by omega) (Or.inl h)); omega
        · intro h
          obtain ⟨_, _, h1, _⟩ := C.C11_of_low (by omega) (Or.inr h)
          rw [show u + C.R - C.R = u by ring] at h1; omega
        · intro h
          have := C.l314 hc11.1 (C.C21_of_low (by omega) (Or.inr h)); omega
      · -- u ∈ P⁻: u − R ∈ N
        right; left
        have hc21 : C.C21 u ∧ C.P ≤ C.b (u - C.R) := by
          rcases hPm with h | ⟨⟨h, _⟩, _⟩
          · exact h
          · omega
        refine C.Nn_of (by omega) (by omega) ?_ ?_ ?_
        · intro h
          have := C.l312 hc21.1 (C.C11_of_low (by omega) (Or.inl h)); omega
        · intro h
          have := C.l312 hc21.1 (C.C11_of_low (by omega) (Or.inr h)); omega
        · intro h
          obtain ⟨_, _, h1, _⟩ := C.C21_of_low (by omega) (Or.inr h)
          omega
    · right; right; left
      exact C.Nn_of (by omega) (by omega) hSu (fun h => hPl (Or.inl h)) (fun h => hPl (Or.inr h))


lemma highS_eq : (Finset.Ico (C.Q : ℤ) C.p).filter C.S = C.highS := by
  ext v; rw [C.mem_highS, Finset.mem_filter, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h2, h1⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨h2, (C.S_range h1).2⟩, h1⟩

/-- Case 2 counting: |S| ≤ 1 + |N| + (p − Q). -/
lemma case2_count (h2a : (C.R : ℤ) ≤ C.v0 hB) (h2b : C.v0 hB ≤ (C.Q : ℤ) - C.R - 1) :
    (C.SS.card : ℤ) ≤ 1 + C.NN.card + (C.p - C.Q) := by
  obtain ⟨z1, z2, z3, z4, z5, z6⟩ := C.chainZ
  obtain ⟨hv0S, hv0l⟩ := C.v0_spec hB
  set v0 := C.v0 hB
  set L := C.lowS.erase v0
  set T := C.NN ∪ (Finset.Ico (C.Q : ℤ) C.p).filter (fun v => ¬ C.S v)
  set ψ : ℤ → ℤ := fun v =>
    if (C.Q : ℤ) ≤ 2 * v0 - v + C.R ∧ 2 * v0 - v + C.R < C.p ∧ ¬ C.S (2 * v0 - v + C.R)
      then 2 * v0 - v + C.R
    else if C.Nn (2 * v0 - v) then 2 * v0 - v
    else if C.Nn (2 * v0 - v - C.R) then 2 * v0 - v - C.R
    else 2 * v0 - v + C.R
  have hmemL : ∀ v ∈ L, C.S v ∧ v < v0 := by
    intro v hv
    rw [Finset.mem_erase, C.mem_lowS] at hv
    exact ⟨hv.2.1, lt_of_le_of_ne (C.v0_max hB hv.2.1 hv.2.2) hv.1⟩
  have hNN : ∀ x, C.Nn x → x ∈ C.NN := by
    intro x ⟨h0, h1, h2, h3⟩
    simp only [NN, I, Finset.mem_filter, Finset.mem_Ico]; exact ⟨⟨h0, h1⟩, h2, h3⟩
  have hmap : Set.MapsTo ψ (L : Set ℤ) (T : Set ℤ) := by
    intro v hv
    obtain ⟨hvS, hvl⟩ := hmemL v hv
    have cl := C.claim329 hB h2a h2b hvS hvl
    show ψ v ∈ (T : Set ℤ)
    rw [Finset.mem_coe]
    simp only [T, Finset.mem_union, Finset.mem_filter, Finset.mem_Ico]
    simp only [ψ]
    split_ifs with c1 c2 c3
    · right; exact ⟨⟨c1.1, c1.2.1⟩, c1.2.2⟩
    · left; exact hNN _ c2
    · left; exact hNN _ c3
    · left
      rcases cl with h | h | h | h
      · exact absurd h c1
      · exact absurd h c3
      · exact absurd h c2
      · exact hNN _ h
  have hform : ∀ v, ψ v = 2 * v0 - v + C.R ∨ ψ v = 2 * v0 - v ∨ ψ v = 2 * v0 - v - C.R := by
    intro v; simp only [ψ]; split_ifs <;> simp
  have hinj : Set.InjOn ψ (L : Set ℤ) := by
    intro v hv w hw e
    obtain ⟨hvS, hvl⟩ := hmemL v hv
    obtain ⟨hwS, hwl⟩ := hmemL w hw
    have := C.low_close hvS (by omega) hwS (by omega)
    rcases hform v with a | a | a <;> rcases hform w with b | b | b <;> rw [a, b] at e <;> omega
  have h1 : L.card ≤ T.card := Finset.card_le_card_of_injOn ψ hmap hinj
  have h2 : T.card ≤ C.NN.card + ((Finset.Ico (C.Q : ℤ) C.p).filter (fun v => ¬ C.S v)).card :=
    Finset.card_union_le _ _
  have h3 := Finset.card_filter_add_card_filter_not (s := Finset.Ico (C.Q : ℤ) C.p) C.S
  rw [C.highS_eq hB, Int.card_Ico] at h3
  have e3 : ((C.highS.card + ((Finset.Ico (C.Q : ℤ) C.p).filter (fun v => ¬ C.S v)).card : ℕ) : ℤ)
      = (C.p : ℤ) - C.Q := by rw [h3]; exact Int.toNat_of_nonneg (by omega)
  have h4 : L.card + 1 = C.lowS.card := Finset.card_erase_add_one (C.mem_lowS.2 ⟨hv0S, hv0l⟩)
  have h5 := C.card_SS_split
  have h1' : (L.card : ℤ) ≤ T.card := by exact_mod_cast h1
  have h2' : (T.card : ℤ) ≤ C.NN.card + ((Finset.Ico (C.Q : ℤ) C.p).filter (fun v => ¬ C.S v)).card := by
    exact_mod_cast h2
  have h4' : (L.card : ℤ) + 1 = C.lowS.card := by exact_mod_cast h4
  have h5' : (C.SS.card : ℤ) = C.lowS.card + C.highS.card := by exact_mod_cast h5
  push_cast at e3
  omega

/-- Case 2 forces p = 3R + 1, Q = 2R + 1, v0 = R and |S| = R + 1 + |N|. -/
lemma case2_tight (h2a : (C.R : ℤ) ≤ C.v0 hB) (h2b : C.v0 hB ≤ (C.Q : ℤ) - C.R - 1) :
    (C.p : ℤ) = 3 * C.R + 1 ∧ (C.Q : ℤ) = 2 * C.R + 1 ∧ C.v0 hB = C.R ∧
      (C.SS.card : ℤ) = C.R + 1 + C.NN.card := by
  obtain ⟨z1, z2, z3, z4, z5, z6⟩ := C.chainZ
  have h1 := C.case2_count hB h2a h2b
  have h2 := C.SN_eq
  have h3 := hB.hU
  have h4 := hB.hL
  have h5 := C.SN_big hB
  have hpR : (C.p : ℤ) = 3 * C.R + 1 := by omega
  refine ⟨hpR, by omega, by omega, by omega⟩


/-- **Case 2** leads to a contradiction (needs p ≥ 11). -/
lemma case2 (h2a : (C.R : ℤ) ≤ C.v0 hB) (h2b : C.v0 hB ≤ (C.Q : ℤ) - C.R - 1) : False := by
  obtain ⟨z1, z2, z3, z4, z5, z6⟩ := C.chainZ
  obtain ⟨hp3, hQ3, hv0R, hcard⟩ := C.case2_tight hB h2a h2b
  obtain ⟨hv0S, hv0l⟩ := C.v0_spec hB
  have hp7 := C.hp7
  have hpodd := C.hpodd
  set v0 := C.v0 hB
  have hpo : (C.p : ℤ) % 2 = 1 := by exact_mod_cast hpodd
  have hR2 : (2 : ℤ) ≤ C.R := by omega
  have hlow : ∀ v, C.S v → v < C.Q → 1 ≤ v ∧ v ≤ C.R := by
    intro v hv hl
    have := C.v0_close hB hv hl; have := C.v0_max hB hv hl; omega
  set φ : ℤ → ℤ := fun v => if v < C.Q then v else v - 2 * C.R - 1
  have hmap : Set.MapsTo φ (C.SS : Set ℤ) (Finset.Ico 0 ((C.R : ℤ) + 1) : Set ℤ) := by
    intro v hv
    rw [Finset.mem_coe, C.mem_SS] at hv
    have := C.S_range hv
    show φ v ∈ (Finset.Ico 0 ((C.R : ℤ) + 1) : Set ℤ)
    rw [Finset.mem_coe, Finset.mem_Ico]
    simp only [φ]
    split_ifs with h
    · have := hlow v hv h; omega
    · omega
  have hinj : Set.InjOn φ (C.SS : Set ℤ) := by
    intro v hv w hw e
    rw [Finset.mem_coe, C.mem_SS] at hv hw
    have := C.S_range hv; have := C.S_range hw
    simp only [φ] at e
    split_ifs at e with a b b
    · exact e
    · exfalso
      have hf : C.f v = w := by
        have := hlow v hv a
        unfold f; rw [if_neg (by omega)]; omega
      exact C.l325 hv (hf ▸ hw)
    · exfalso
      have hf : C.f w = v := by
        have := hlow w hw b
        unfold f; rw [if_neg (by omega)]; omega
      exact C.l325 hw (hf ▸ hv)
    · omega
  have hle := Finset.card_le_card_of_injOn φ hmap hinj
  rw [Int.card_Ico] at hle
  have hle' : (C.SS.card : ℤ) ≤ C.R + 1 := by
    have : ((C.R : ℤ) + 1 - 0).toNat = C.R + 1 := by omega
    rw [this] at hle; exact_mod_cast hle
  have hN0 : (C.NN.card : ℤ) = 0 := by
    have : (0 : ℤ) ≤ C.NN.card := by positivity
    omega
  have hNn : ∀ x, ¬ C.Nn x := by
    intro x hx
    have : x ∈ C.NN := by
      obtain ⟨h0, h1, h2, h3⟩ := hx
      simp only [NN, I, Finset.mem_filter, Finset.mem_Ico]; exact ⟨⟨h0, h1⟩, h2, h3⟩
    have := Finset.card_pos.2 ⟨x, this⟩
    omega
  have hPl_of : ∀ x : ℤ, 0 ≤ x → x < C.p → ¬ C.S x → C.Pl x := by
    intro x h0 h1 h2; by_contra h3; exact hNn x ⟨h0, h1, h2, h3⟩
  have hsurj := surj_of_card hmap hinj (by omega) (by omega)
  have c330f : ∀ x : ℤ, 0 ≤ x → x < C.R → C.S x ∨ C.S (x + 2 * C.R + 1) := by
    intro x h0 h1
    obtain ⟨v, hv, hvx⟩ := hsurj x h0 (by omega)
    rw [C.mem_SS] at hv
    simp only [φ] at hvx
    split_ifs at hvx with a
    · left; rw [← hvx]; exact hv
    · right; rw [show x + 2 * C.R + 1 = v by omega]; exact hv
  set φ' : ℤ → ℤ := fun v => if v < C.Q then v else 3 * C.R - v
  have hmap' : Set.MapsTo φ' (C.SS : Set ℤ) (Finset.Ico 0 ((C.R : ℤ) + 1) : Set ℤ) := by
    intro v hv
    rw [Finset.mem_coe, C.mem_SS] at hv
    have := C.S_range hv
    show φ' v ∈ (Finset.Ico 0 ((C.R : ℤ) + 1) : Set ℤ)
    rw [Finset.mem_coe, Finset.mem_Ico]
    simp only [φ']
    split_ifs with h
    · have := hlow v hv h; omega
    · omega
  have hg_aux : ∀ w, C.S w → C.Q ≤ w → ¬ C.S (3 * C.R - w) := by
    intro w hw hwh hS
    have hwp := (C.S_range hw).2
    have hfw : C.f w = w - C.R := by unfold f; rw [if_pos (by omega)]
    have hPl : C.Pl (w - C.R) := hPl_of _ (by omega) (by omega) (hfw ▸ C.l325 hw)
    have := C.l328 hv0S hv0l hw hwh hPl (by omega) (by omega)
    apply this; left
    rw [show 2 * v0 + C.R - w = 3 * C.R - w by rw [hv0R]; ring]; exact hS
  have hinj' : Set.InjOn φ' (C.SS : Set ℤ) := by
    intro v hv w hw e
    rw [Finset.mem_coe, C.mem_SS] at hv hw
    simp only [φ'] at e
    split_ifs at e with a b b
    · exact e
    · exfalso; exact hg_aux w hw (by omega) (e ▸ hv)
    · exfalso; exact hg_aux v hv (by omega) (e.symm ▸ hw)
    · omega
  have hsurj' := surj_of_card hmap' hinj' (by omega) (by omega)
  have c330g : ∀ x : ℤ, 0 ≤ x → x < C.R → C.S x ∨ C.S (3 * C.R - x) := by
    intro x h0 h1
    obtain ⟨v, hv, hvx⟩ := hsurj' x h0 (by omega)
    rw [C.mem_SS] at hv
    simp only [φ'] at hvx
    split_ifs at hvx with a
    · left; rw [← hvx]; exact hv
    · right; rw [show 3 * C.R - x = v by omega]; exact hv
  have hqp : (C.q : ℤ) % C.p = 3 := by
    have hb := C.bez
    have : (C.q : ℤ) = 3 + C.p * (C.q - 3 * C.P) := by
      rw [hQ3] at hb; rw [hp3] at hb ⊢; nlinarith
    rw [this, Int.add_mul_emod_self_left]; exact Int.emod_eq_of_lt (by omega) (by omega)
  have hdclass : ∀ x, C.d x = 3 - C.p ↔ C.p ≤ (C.e x : ℤ) + 3 := by
    intro x
    have h1 := C.d_char x
    rw [hqp] at h1
    rcases C.d_cases x with h | h <;> rw [hqp] at h <;> constructor <;> intro h' <;> omega
  have c331 : ∀ v' : ℤ, C.Q ≤ v' → v' < C.p → C.S v' ∨ C.Pm v' := by
    intro v' h1 h2
    by_cases hS : C.S v'
    · exact Or.inl hS
    rcases hPl_of v' (by omega) h2 hS with hPp | hPm
    · exfalso
      have hc12 : C.P ≤ C.b v' := by
        rcases hPp with ⟨⟨_, h, _⟩, _⟩ | ⟨⟨_, _, h, _⟩, _⟩
        · omega
        · exact h
      rcases c330f (v' - 2 * C.R - 1) (by omega) (by omega) with hw | hw
      · obtain ⟨_, _, a1, _⟩ := C.C11_of_low (by omega) (Or.inl hw)
        rw [show v' - 2 * C.R - 1 - C.R = v' - C.p by omega, C.b_sub_p] at a1
        omega
      · rw [show v' - 2 * C.R - 1 + 2 * C.R + 1 = v' by ring] at hw; exact hS hw
    · exact Or.inr hPm
  have hmid : ∀ x : ℤ, C.R < x → x ≤ 2 * C.R → C.d x ≠ C.d v0 := by
    intro x h1 h2
    have hxS : ¬ C.S x := fun h => by have := C.v0_max hB h (by omega); omega
    have := C.l320 (c331 (x + C.R) (by omega) (by omega)) (by omega)
      (by rw [show x + C.R - C.R = x by ring]; exact hPl_of x (by omega) (by omega) hxS) hv0S hv0l
    rw [show x + C.R - C.R = x by ring] at this; exact this.2
  have hcount := C.card_top3
  have hdv0 : (4 : ℤ) ≤ C.R → C.d v0 = 3 - C.p := by
    intro hR4
    by_contra hne
    have hsub : Finset.Ico ((C.R : ℤ) + 1) (2 * C.R + 1)
        ⊆ (Finset.Ico (0 : ℤ) C.p).filter (fun x => C.p ≤ C.e x + 3) := by
      intro x hx
      rw [Finset.mem_Ico] at hx
      rw [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have hm := hmid x (by omega) (by omega)
      have hd : C.d x = 3 - C.p := by
        have k1 := C.d_cases x
        have k2 := C.d_cases v0
        rw [hqp] at k1 k2
        rcases k1 with h | h
        · rcases k2 with h' | h'
          · exact absurd (h.trans h'.symm) hm
          · exact absurd h' hne
        · exact h
      exact_mod_cast (hdclass x).1 hd
    have := Finset.card_le_card hsub
    rw [Int.card_Ico] at this
    omega
  obtain ⟨vh, hvh⟩ := C.highS_nonempty hB
  rw [C.mem_highS] at hvh
  have c332 : ∃ v1, C.S v1 ∧ v1 < C.R := by
    by_contra hno
    push_neg at hno
    have hall : ∀ x : ℤ, 0 ≤ x → x < C.p → x ≠ v0 → C.d x ≠ C.d v0 := by
      intro x h0 h1 hx
      by_cases a : x < C.R
      · have hxS : ¬ C.S x := fun h => absurd a (not_lt.2 (hno x h))
        have hS' : C.S (x + 2 * C.R + 1) := by
          rcases c330f x h0 a with h | h
          · exact absurd h hxS
          · exact h
        have hPlx : C.Pl (x + 2 * C.R + 1 + C.R - C.p) := by
          rw [show x + 2 * C.R + 1 + C.R - C.p = x by omega]
          exact hPl_of x h0 (by omega) hxS
        have := C.l322 (Or.inl hS') (by omega) hPlx hv0S hv0l
        rw [show x + 2 * C.R + 1 + C.R - C.p = x by omega] at this; exact this.2
      · by_cases b : x ≤ 2 * C.R
        · exact hmid x (by omega) b
        · have hS' : C.S x := by
            rcases c330f (x - 2 * C.R - 1) (by omega) (by omega) with h | h
            · exact absurd (show x - 2 * C.R - 1 < C.R by omega) (not_lt.2 (hno _ h))
            · rw [show x - 2 * C.R - 1 + 2 * C.R + 1 = x by ring] at h; exact h
          exact fun e => C.l318 hv0S hv0l hS' (by omega) e.symm
    have two : ∃ x1 x2 : ℤ, (0 ≤ x1 ∧ x1 < C.p) ∧ (0 ≤ x2 ∧ x2 < C.p) ∧ C.e x1 ≠ C.e x2 ∧
        C.d x1 = C.d v0 ∧ C.d x2 = C.d v0 := by
      have k2 := C.d_cases v0
      rw [hqp] at k2
      have hc3 := C.d_char
      rcases k2 with hd | hd
      · obtain ⟨x1, hx1, e1⟩ := C.e_surj (y := 0) (by omega)
        obtain ⟨x2, hx2, e2⟩ := C.e_surj (y := 1) (by omega)
        refine ⟨x1, x2, hx1, hx2, by omega, ?_, ?_⟩
        · rw [hd, ← hqp]; exact (C.d_char x1).2 (by rw [hqp]; omega)
        · rw [hd, ← hqp]; exact (C.d_char x2).2 (by rw [hqp]; omega)
      · obtain ⟨x1, hx1, e1⟩ := C.e_surj (y := (C.p : ℤ) - 1) (by omega)
        obtain ⟨x2, hx2, e2⟩ := C.e_surj (y := (C.p : ℤ) - 2) (by omega)
        refine ⟨x1, x2, hx1, hx2, by omega, ?_, ?_⟩
        · rw [hd]; exact (hdclass x1).2 (by omega)
        · rw [hd]; exact (hdclass x2).2 (by omega)
    obtain ⟨x1, x2, hx1, hx2, hne, d1, d2⟩ := two
    have a1 : x1 = v0 := by by_contra h; exact hall x1 hx1.1 hx1.2 h d1
    have a2 : x2 = v0 := by by_contra h; exact hall x2 hx2.1 hx2.2 h d2
    rw [a1, a2] at hne; exact hne rfl
  obtain ⟨v1, hv1S, hv1R⟩ := c332
  have hv1r := C.S_range hv1S
  set w := v1 + 2 * C.R + 1
  have hfv1 : C.f v1 = w := by unfold f; rw [if_neg (by omega)]; omega
  have hwS : ¬ C.S w := hfv1 ▸ C.l325 hv1S
  have hS2 : C.S (C.R - 1 - v1) := by
    rcases c330g (C.R - 1 - v1) (by omega) (by omega) with h | h
    · exact h
    · rw [show 3 * C.R - (C.R - 1 - v1) = w by ring] at h; exact absurd h hwS
  have hR4 : (4 : ℤ) ≤ C.R := by
    have := hlow _ hS2 (by omega); have := hlow _ hv1S (by omega); omega
  have hdv0 := hdv0 hR4
  have hsame : ∀ u, C.S u → u < C.Q → C.d u = C.d v0 := by
    intro u hu hul
    have a := C.l318 hu hul hvh.1 hvh.2
    have b := C.l318 hv0S hv0l hvh.1 hvh.2
    exact C.d_two a (Ne.symm b)
  have hdw : C.d v0 = C.d w :=
    C.l323 (by omega) (by omega) (by omega) (hPl_of w (by omega) (by omega) hwS)
      (by rw [show w + C.R - C.p = v1 by omega]; exact hv1S) hv0S hv0l hvh.1 hvh.2
  have hd1 := hsame v1 hv1S (by omega)
  have hd2 := hsame (C.R - 1 - v1) hS2 (by omega)
  have hmem : ∀ x : ℤ, 0 ≤ x → x < C.p → C.d x = C.d v0 →
      x ∈ (Finset.Ico (0 : ℤ) C.p).filter (fun x => C.p ≤ C.e x + 3) := by
    intro x h0 h1 hx
    rw [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨h0, h1⟩, ?_⟩
    rw [hdv0] at hx
    exact_mod_cast (hdclass x).1 hx
  have hsub : ({v1, C.R - 1 - v1, v0, w} : Finset ℤ)
      ⊆ (Finset.Ico (0 : ℤ) C.p).filter (fun x => C.p ≤ C.e x + 3) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hmem _ (by omega) (by omega) hd1
    · exact hmem _ (by omega) (by omega) hd2
    · exact hmem _ (by omega) (by omega) rfl
    · exact hmem _ (by omega) (by omega) hdw.symm
  have h4 : ({v1, C.R - 1 - v1, v0, w} : Finset ℤ).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_singleton]
    · simp only [Finset.mem_singleton]; omega
    · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have := Finset.card_le_card hsub
  omega

end Case2

/-- **The main combinatorial theorem of Section 3**: the standing hypothesis is impossible. -/
theorem not_big : ¬ C.Big := by
  intro hB
  obtain ⟨z1, z2, z3, z4, z5, z6⟩ := C.chainZ
  by_cases h1 : C.v0 hB < C.R
  · exact C.case1 hB h1
  by_cases h3 : (C.Q : ℤ) - C.R ≤ C.v0 hB
  · exact C.case3 hB h3
  exact C.case2 hB (by omega) (by omega)

end DtS3
