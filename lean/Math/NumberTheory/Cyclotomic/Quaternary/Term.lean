/-
The coefficient formula of notes/lean-proven-bounds (appendix on M(3,5) and M(3,7)): one term per exponent e ≤ D of f = Φ_pq,
  a(n) = Σ_{e ≤ D, sB + e ≤ n} f_e · Σ_{j + t ≤ A/s} f_t g(B + r j) g(A − s(j+t)),
with B = (n − e)s⁻¹ mod r and A = (n − e − sB)/r.
-/
import Math.NumberTheory.Cyclotomic.Quaternary.Reparam

open Polynomial Finset

namespace Quaternary

/-- g at an integer, read mod P = pq. -/
def gz (p q : ℕ) (z : ℤ) : ℤ :=
  (if z % ((p * q : ℕ) : ℤ) < p then 1 else 0) -
    (if (q : ℤ) ≤ z % ((p * q : ℕ) : ℤ) ∧ z % ((p * q : ℕ) : ℤ) < q + p then 1 else 0)

lemma gc_mod_eq_gz (p q k : ℕ) : gc p q (k % (p * q)) = gz p q k := by
  rw [gc_eq, gz]
  have : ((k : ℤ) % ((p * q : ℕ) : ℤ)) = ((k % (p * q) : ℕ) : ℤ) := by push_cast; rfl
  rw [this]
  congr 1
  · congr 1; apply propext; constructor <;> intro h <;> exact_mod_cast h
  · congr 1; apply propext; constructor <;> intro h <;> exact_mod_cast h

lemma gz_congr (p q : ℕ) (z z' : ℤ) (h : z % ((p * q : ℕ) : ℤ) = z' % ((p * q : ℕ) : ℤ)) :
    gz p q z = gz p q z' := by
  unfold gz; rw [h]

/-- the inner double sum of Theorem 2. -/
def Tv (p q : ℕ) (fc : ℕ → ℤ) (rr ss am bm : ℤ) (Y : ℕ) : ℤ :=
  ∑ j ∈ range (Y + 1), ∑ t ∈ range (Y + 1 - j),
    fc t * gz p q (bm + rr * j) * gz p q (am - ss * (j + t))

lemma Tv_congr (p q : ℕ) (fc : ℕ → ℤ) (rr ss am bm rr' ss' am' bm' : ℤ) (Y : ℕ)
    (h1 : rr % ((p * q : ℕ) : ℤ) = rr' % ((p * q : ℕ) : ℤ))
    (h2 : ss % ((p * q : ℕ) : ℤ) = ss' % ((p * q : ℕ) : ℤ))
    (h3 : am % ((p * q : ℕ) : ℤ) = am' % ((p * q : ℕ) : ℤ))
    (h4 : bm % ((p * q : ℕ) : ℤ) = bm' % ((p * q : ℕ) : ℤ)) :
    Tv p q fc rr ss am bm Y = Tv p q fc rr' ss' am' bm' Y := by
  unfold Tv
  apply sum_congr rfl; intro j _; apply sum_congr rfl; intro t _
  rw [gz_congr p q (bm + rr * j) (bm' + rr' * j) (by rw [Int.add_emod, Int.mul_emod, h1, h4,
      ← Int.mul_emod, ← Int.add_emod]),
    gz_congr p q (am - ss * (j + t)) (am' - ss' * (j + t)) (by rw [Int.sub_emod, Int.mul_emod, h2, h3,
      ← Int.mul_emod, ← Int.sub_emod])]

lemma sum_jt (s A N : ℕ) (hs : 0 < s) (hYN : A / s < N) (Φ : ℕ → ℕ → ℤ) :
    (∑ j ∈ range N, ∑ t ∈ range N, if s * (j + t) ≤ A then Φ j t else 0) =
      ∑ j ∈ range (A / s + 1), ∑ t ∈ range (A / s + 1 - j), Φ j t := by
  have hc : ∀ j t, s * (j + t) ≤ A ↔ j + t ≤ A / s := fun j t => by
    rw [Nat.le_div_iff_mul_le hs, mul_comm]
  simp only [hc]
  have h1 : ∀ j ∈ range N, (∑ t ∈ range N, if j + t ≤ A / s then Φ j t else 0) =
      if j ≤ A / s then ∑ t ∈ range (A / s + 1 - j), Φ j t else 0 := by
    intro j _
    rw [← sum_filter]
    split_ifs with hj
    · congr 1; ext t; simp only [mem_filter, mem_range]; omega
    · apply sum_eq_zero; intro t ht; simp only [mem_filter] at ht; omega
  rw [sum_congr rfl h1, ← sum_filter]
  congr 1; ext j; simp only [mem_filter, mem_range]; omega

theorem coeff_term (p q r s : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime] [hr : Fact r.Prime]
    [hs : Fact s.Prime] (hpq : p ≠ q) (hrs : r ≠ s) (hrP : ¬ r ∣ p * q) (hsP : ¬ s ∣ p * q)
    (n : ℕ) :
    (cyclotomic (p * q * r * s) ℤ).coeff n =
      ∑ e ∈ range ((p - 1) * (q - 1) + 1),
        if s * Bv r s (n - e) + e ≤ n then
          (cyclotomic (p * q) ℤ).coeff e *
            Tv p q (cyclotomic (p * q) ℤ).coeff r s (((n - e - s * Bv r s (n - e)) / r : ℕ) : ℤ)
              (Bv r s (n - e)) ((n - e - s * Bv r s (n - e)) / r / s)
        else 0 := by
  have hr0 := hr.out.pos
  have hs0 := hs.out.pos
  set P := p * q with hP
  set f := cyclotomic P ℤ with hf
  set D := (p - 1) * (q - 1) with hD
  rw [coeff_flat p q r s hpq hrs hrP hsP n]
  -- each e-term
  have hterm : ∀ e ∈ range (n + 1), f.coeff e *
      (∑ x ∈ range (n + 1), ∑ y ∈ range (n + 1), ∑ t ∈ range (n + 1),
        if r * x + s * y + r * s * t + e = n then
          gc p q (x % P) * gc p q (y % P) * f.coeff t else 0) =
      if s * Bv r s (n - e) + e ≤ n then
        f.coeff e * Tv p q f.coeff r s (((n - e - s * Bv r s (n - e)) / r : ℕ) : ℤ)
          (Bv r s (n - e)) ((n - e - s * Bv r s (n - e)) / r / s)
      else 0 := by
    intro e he
    have he' : e ≤ n := by have := mem_range.1 he; omega
    have hcond : ∀ x y t, (r * x + s * y + r * s * t + e = n) ↔ (r * x + s * y + r * s * t = n - e) :=
      fun x y t => by omega
    simp only [hcond]
    rw [reparam (r := r) hs.out hrs (n + 1) (n - e) (by omega)
      (fun x => gc p q (x % P)) (fun y => gc p q (y % P)) f.coeff]
    set B := Bv r s (n - e) with hB
    set A := (n - e - s * B) / r with hA
    by_cases hsB : s * B ≤ n - e
    · rw [if_pos hsB, if_pos (by omega)]
      congr 1
      have hAn : A / s < n + 1 := by
        have : A ≤ n := by rw [hA]; exact le_trans (Nat.div_le_self _ _) (by omega)
        have : A / s ≤ A := Nat.div_le_self _ _
        omega
      rw [sum_jt s A (n + 1) hs0 hAn]
      unfold Tv
      apply sum_congr rfl; intro j hj; apply sum_congr rfl; intro t ht
      have hjt : s * (j + t) ≤ A := by
        have h1 := mem_range.1 hj; have h2 := mem_range.1 ht
        rw [mul_comm]; exact (Nat.le_div_iff_mul_le hs0).1 (by omega)
      rw [gc_mod_eq_gz, gc_mod_eq_gz,
        show ((B + r * j : ℕ) : ℤ) = (B : ℤ) + r * j by push_cast; ring,
        show ((A - s * (j + t) : ℕ) : ℤ) = (A : ℤ) - s * (j + t) by rw [Nat.cast_sub hjt]; push_cast; ring]
    · rw [if_neg hsB, if_neg (by omega), mul_zero]
  rw [sum_congr rfl hterm]
  -- change the range of e
  have hfz : ∀ e, D < e → f.coeff e = 0 := by
    intro e he
    apply coeff_eq_zero_of_natDegree_lt
    rw [hf, natDegree_cyclotomic, hP, Nat.totient_mul (Nat.coprime_primes hp.out hq.out |>.2 hpq),
      Nat.totient_prime hp.out, Nat.totient_prime hq.out]
    exact he
  have hext : ∀ L, n + 1 ≤ L → D + 1 ≤ L → ∀ (Ψ : ℕ → ℤ),
      (∀ e, n < e → Ψ e = 0) → (∀ e, D < e → Ψ e = 0) →
      (∑ e ∈ range (n + 1), Ψ e) = ∑ e ∈ range (D + 1), Ψ e := by
    intro L hL1 hL2 Ψ h1 h2
    have e1 := sum_range_add_sum_Ico Ψ hL1
    have e2 := sum_range_add_sum_Ico Ψ hL2
    have z1 : ∑ e ∈ Ico (n + 1) L, Ψ e = 0 :=
      sum_eq_zero (fun e he => h1 e (by have := (mem_Ico.1 he).1; omega))
    have z2 : ∑ e ∈ Ico (D + 1) L, Ψ e = 0 :=
      sum_eq_zero (fun e he => h2 e (by have := (mem_Ico.1 he).1; omega))
    rw [z1] at e1
    rw [z2] at e2
    linarith
  apply hext (n + D + 2) (by omega) (by omega)
  · intro e he; rw [if_neg (by omega)]
  · intro e he; split_ifs
    · rw [hfz e he, zero_mul]
    · rfl

end Quaternary
