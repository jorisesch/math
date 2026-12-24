import Math.NumberTheory.Cyclotomic.Quinary.Setup

/-!
# Variable jumps and grouping by the last prime

The paper uses H = -ψ. A row makes sense for any step v, even when v is
not prime. This permits the use of reflection *before* invoking class_formula.
-/

open Polynomial Finset

namespace Quinary.Jump

variable {M v t a u k : ℕ}

noncomputable def row (M v k c : ℕ) : ℤ :=
  - ∑ j ∈ range (k + 1), (cyclotomic M ℤ).coeff j *
    (psi M).coeff ((v * (k - j) + c) % M)

lemma row_congr {w : ℕ} (h : v ≡ w [MOD M]) (k c : ℕ) :
    row M v k c = row M w k c := by
  unfold row
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [show (v * (k - j) + c) % M = (w * (k - j) + c) % M from
    (h.mul_right _).add_right _]

lemma reflect (hM : 2 ≤ M) (h : t + v ≡ 0 [MOD M]) (k : ℕ) {x y : ℕ}
    (hxy : x + y ≡ (psi M).natDegree [MOD M]) :
    row M t k x = -row M v k y := by
  unfold row
  congr 1
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  have hm : (t * (k-j) + x + (v * (k-j) + y)) % M = (psi M).natDegree := by
    rw [add_add_add_comm, ← add_mul]
    have he := (h.mul_right (k-j)).add hxy
    rw [zero_mul, zero_add] at he
    exact Eq.trans he (Nat.mod_eq_of_lt (psi_natDegree_lt (by omega)))
  rw [psi_coeff_mod_symm hM hm, mul_neg]

private lemma old (hv : a * v + u ≡ 0 [MOD M]) (hu : 0 < u)
    (hb : a * (psi M).natDegree + k * u < M) {d : ℕ} (hd : 0 < d) (hk : d ≤ k) :
    (psi M).coeff ((v * d) % M) = 0 := by
  apply coeff_eq_zero_of_natDegree_lt
  by_contra! hw
  have hm := ((Nat.mod_modEq (v*d) M).mul_left a).add_right (d*u)
  rw [← mul_assoc, mul_comm d u, ← add_mul] at hm
  have hn := hm.trans (hv.mul_right d)
  rw [zero_mul, mul_comm u d] at hn
  have hz := hn.eq_of_lt_of_lt
    (lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_left a hw) (Nat.mul_le_mul_right u hk)) hb)
    (by omega)
  have := Nat.mul_pos hd hu
  omega

private lemma middle (hv : a * v + u ≡ 0 [MOD M]) (hc : a.Coprime u)
    (he : u ≤ (psi M).natDegree) (hb : a * (psi M).natDegree + k * u < M)
    {d : ℕ} (hd : 0 < d) (ha : d < a) :
    (psi M).coeff ((v * (a-d) + u) % M) = 0 := by
  apply coeff_eq_zero_of_natDegree_lt
  by_contra! hw
  have hm := (Nat.mod_modEq (v*(a-d)+u) M).mul_left a
  have eq : a * (v*(a-d)+u) = (a*v+u)*(a-d)+u*d := by
    rw [mul_add, ← mul_assoc, mul_comm a u, add_mul, add_assoc, ← mul_add,
      Nat.sub_add_cancel ha.le]
  rw [eq] at hm
  have hn := hm.trans ((hv.mul_right (a-d)).add_right (u*d))
  rw [zero_mul, zero_add] at hn
  have hs : a * (psi M).natDegree < M := by omega
  have hz := hn.eq_of_lt_of_lt (lt_of_le_of_lt (Nat.mul_le_mul_left a hw) hs)
    (lt_of_le_of_lt (by rw [mul_comm]; exact Nat.mul_le_mul ha.le he) hs)
  exact ha.not_ge (Nat.le_of_dvd hd (hc.dvd_of_dvd_mul_left ⟨_, hz.symm⟩))

/-- The two surviving terms for a negative modular step. -/
theorem isolate (hM : 2 ≤ M) (hv : a * v + u ≡ 0 [MOD M]) (ha : 0 < a)
    (hu : 0 < u) (hc : a.Coprime u) (he : u ≤ (psi M).natDegree)
    (hw : (psi M).coeff u = -1) (hb : a * (psi M).natDegree + k * u < M) :
    row M v k 0 = (cyclotomic M ℤ).coeff k ∧
    row M v (k+a) u = (cyclotomic M ℤ).coeff k + (cyclotomic M ℤ).coeff (k+a) := by
  have shift (j : ℕ) (hj : j ≤ k) :
      (v * (k+a-j) + u) % M = v * (k-j) % M := by
    rw [show k+a-j = k-j+a by omega, mul_add, add_assoc, mul_comm v a]
    simpa only [add_zero] using
      (show (v * (k-j) + (a*v+u)) % M = (v * (k-j) + 0) % M from hv.add_left _)
  unfold row
  constructor
  · rw [sum_eq_single k]
    · simp [psi_coeff_zero hM]
    · intro j hj hn
      rw [mem_range] at hj
      rw [add_zero, old hv hu hb (by omega) (by omega), mul_zero]
    · simp
  · rw [sum_range_succ, sum_eq_single k]
    · rw [shift k le_rfl, Nat.sub_self, Nat.sub_self, mul_zero, zero_add, Nat.zero_mod,
        Nat.mod_eq_of_lt (he.trans_lt (psi_natDegree_lt (by omega))), psi_coeff_zero hM, hw]
      ring
    · intro j hj hn
      rw [mem_range] at hj
      rcases lt_or_gt_of_ne hn with h | h
      · rw [shift j h.le, old hv hu hb (by omega) (by omega), mul_zero]
      · rw [show k+a-j = a-(j-k) by omega, middle hv hc he hb (by omega) (by omega), mul_zero]
    · simp [ha]

lemma opposite (hM : 2 ≤ M) (t : ℕ) : t + (M - t % M) ≡ 0 [MOD M] := by
  have h := (Nat.mod_modEq t M).symm.add_right (M - t % M)
  rw [Nat.add_sub_of_le (Nat.mod_lt t (by omega : 0 < M)).le] at h
  exact h.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl)

/-- Either at + u or at - u is a positive multiple of M. -/
def Relation (M a t u : ℕ) : Prop :=
  ∃ b : ℕ, 0 < b ∧ (a*t + u = b*M ∨ a*t = b*M + u)

/-- The actual coefficients, with their signs and offsets. -/
theorem jump (hM : 2 ≤ M) (ht : t.Prime) (hdiv : ¬ t ∣ M)
    (hr : Relation M a t u) (ha : 0 < a) (hu : 0 < u) (hc : a.Coprime u)
    (he : u ≤ (psi M).natDegree) (hw : (psi M).coeff u = -1) (hk : 0 < k)
    (hb : a * (psi M).natDegree + k * u < M) :
    let F := cyclotomic (M*t) ℤ
    let A := cyclotomic M ℤ
    let E := (psi M).natDegree
    (F.coeff (t*k) = A.coeff k ∧ F.coeff (t*(k+a)+u) = A.coeff k + A.coeff (k+a)) ∨
    (F.coeff (t*k+E) = -A.coeff k ∧
      F.coeff (t*(k+a)+(E-u)) = -(A.coeff k + A.coeff (k+a))) := by
  dsimp only
  obtain ⟨b, hb', h⟩ := hr
  have hEt : (psi M).natDegree < t := by
    by_contra! hl
    have := Nat.mul_le_mul_left a hl
    have := Nat.le_mul_of_pos_left u hk
    have := Nat.le_mul_of_pos_left M hb'
    omega
  have hbm : b*M ≡ 0 [MOD M] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
  have coeff (n x : ℕ) (hx : x < t) :
      (cyclotomic (M*t) ℤ).coeff (t*n+x) = row M t n x :=
    class_formula hM ht hdiv n x hx
  rcases h with h | h
  · left
    have hstep : a*t + u ≡ 0 [MOD M] := by rw [h]; exact hbm
    have h0 := coeff k 0 ht.pos
    rw [add_zero] at h0
    rw [h0, coeff _ u (by omega)]
    exact isolate hM hstep ha hu hc he hw hb
  · right
    have hop := opposite hM t
    have hat : a*t ≡ u [MOD M] := by
      rw [h]
      simpa only [zero_add] using hbm.add_right u
    have hstep : a*(M-t%M)+u ≡ 0 [MOD M] := by
      apply (hat.symm.add_left _).trans
      rw [← mul_add, add_comm]
      simpa only [mul_zero] using hop.mul_left a
    have hi := isolate hM hstep ha hu hc he hw hb
    have hx := reflect hM hop k (x := (psi M).natDegree) (y := 0) (by rw [add_zero])
    have hy := reflect hM hop (k+a) (x := (psi M).natDegree-u) (y := u)
      (by rw [Nat.sub_add_cancel he])
    rw [coeff _ _ hEt, coeff _ _ (by omega), hx, hy, hi.1, hi.2]
    exact ⟨rfl, rfl⟩

/-- Either a large parent coefficient or a large sum at distance a suffices. -/
theorem nonflat {p q r s : ℕ} (B : Base p q r s) (ht : t.Prime)
    (hdiv : ¬ t ∣ p*q*r*s) (hr : Relation (p*q*r*s) a t u)
    (ha : 0 < a) (hu : 0 < u) (hp : u < p) (hc : a.Coprime u) (hk : 0 < k)
    (hb : a * (psi (p*q*r*s)).natDegree + k*u < p*q*r*s)
    (hw : let A := cyclotomic (p*q*r*s) ℤ
          2 ≤ |A.coeff k| ∨ 2 ≤ |A.coeff k + A.coeff (k+a)|) :
    ∃ i, 2 ≤ |(cyclotomic (p*q*r*s*t) ℤ).coeff i| := by
  have he := B.s_le_deg_psi
  have hpq := B.pq
  have hqr := B.qr
  have hrs := B.rs
  dsimp only at hw
  rcases jump B.m_ge ht hdiv hr ha hu hc (by omega) (B.psi_m_small hp) hk hb with
    ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rcases hw with h | h
    · exact ⟨t*k, by rw [h₁]; exact h⟩
    · exact ⟨t*(k+a)+u, by rw [h₂]; exact h⟩
  · rcases hw with h | h
    · exact ⟨t*k+(psi (p*q*r*s)).natDegree, by rw [h₁, abs_neg]; exact h⟩
    · exact ⟨t*(k+a)+((psi (p*q*r*s)).natDegree-u), by rw [h₂, abs_neg]; exact h⟩

end Quinary.Jump
