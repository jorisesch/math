import Math.NumberTheory.Cyclotomic.Quinary.Localize

/-!
# Formula (3) of the step-one proof: rows `k = K r - v` at a positive column

For a class `1/w` (`Base p q r t w`) and an index `N` with `N / t = K r - v - 1` and
`w N mod m = (K + R) r + Y - v` (row `K r - v`, transformed column `X = R r + Y`), formula (1)
(`Base.coeff_eq_V`, `HeightTwo.V_formula`) evaluates `[X^N]Φ_{mt}`. This file fixes the cut
parameters `J`, `I_c`, `L_c` in the regimes of `Y`.

Notes: notes/coordinated-proof/step-one.md, formula (3).
-/

open Polynomial Finset

namespace Quinary.Window

variable {p q r t w : ℕ}

/-- **Formula (3), regime `v ≤ Y < g w`.** Here `J = K`, `T = K + R`, `B = Y - v`,
`L_c = ⌊Y/w⌋ + 1`, `I_c = min(g + 1, ⌊(Y - v)/w⌋ + 1)`. -/
theorem Base.coeff_row_a (H : Base p q r t w) {K v R Y N : ℕ} (hK1 : 1 ≤ K) (hv1 : 1 ≤ v)
    (hvn : v ≤ p * q) (hKR : (K + R + 1) * r ≤ p * q * r) (hYr : Y < r)
    (hN : N / t = K * r - v - 1) (hZ : (w * N) % (p * q * r) = (K + R) * r + (Y - v))
    (hvY : v ≤ Y) (hYg : Y < (p * q).totient * w) :
    (cyclotomic (p * q * r * t) ℤ).coeff N
      = if Y / w + 1 ≤ min ((p * q).totient + 1) ((Y - v) / w + 1) then
          HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (K + 1) ((K + R : ℕ) : ZMod (p * q))
            * HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q))
                (min ((p * q).totient + 1) ((Y - v) / w + 1)) ((Y - v : ℕ) : ZMod (p * q))
          - Ψ (p * q) (((K + R : ℕ) : ZMod (p * q)) - ((K : ℕ) : ZMod (p * q)))
            * HeightTwo.G (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (r : ZMod (p * q)) (K + 1)
                (Y / w + 1) ((Y - v : ℕ) : ZMod (p * q))
        else
          HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) K ((K + R : ℕ) : ZMod (p * q))
            * HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q))
                (min ((p * q).totient + 1) ((Y - v) / w + 1)) ((Y - v : ℕ) : ZMod (p * q))
          - Ψ (p * q) (((K + R : ℕ) : ZMod (p * q)) - ((K : ℕ) : ZMod (p * q)))
            * HeightTwo.G (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (r : ZMod (p * q)) K
                (Y / w + 1) (((Y - v : ℕ) : ZMod (p * q)) + (r : ZMod (p * q))) := by
  have hp := H.hp; have hq := H.hq; have hr := H.hr; have hgw := H.hgw; have hw := H.hw
  have hnw := H.n_lt_w
  have hKr : r ≤ K * r := Nat.le_mul_of_pos_left r hK1
  have hK1r : K * r + r ≤ p * q * r := by
    have h1 : (K + 1) * r ≤ p * q * r := le_trans (Nat.mul_le_mul_right r (by omega)) hKR
    have h2 : (K + 1) * r = K * r + r := by ring
    omega
  have hcV := H.coeff_eq_V N (by rw [hN]; omega)
  have hBmod : ((K + R) * r + (Y - v)) % r = Y - v := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hTdiv : ((K + R) * r + (Y - v)) / r = K + R := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hr.pos, Nat.div_eq_of_lt (by omega), zero_add]
  rw [hN, hZ, hBmod, hTdiv] at hcV
  have hBk : Y - v ≤ K * r - v - 1 + (p * q).totient * w := by omega
  rw [HeightTwo.V_formula _ _ _ _ (by omega) hgw (by omega) (F_cyclic hp hq) hBk] at hcV
  have hJ : (K * r - v - 1 + (p * q).totient * w - (Y - v)) / r = K := by
    rw [show K * r - v - 1 + (p * q).totient * w - (Y - v) = ((p * q).totient * w - 1 - Y) + K * r by omega,
      Nat.add_mul_div_right _ _ hr.pos, Nat.div_eq_of_lt (by omega), zero_add]
  have hLc : (K * r + (Y - v) - (K * r - v - 1) + w - 1) / w = Y / w + 1 := by
    rw [show K * r + (Y - v) - (K * r - v - 1) + w - 1 = Y + 1 * w by omega,
      Nat.add_mul_div_right _ _ (by omega)]
  rw [hJ, hLc] at hcV
  rw [hcV]

end Quinary.Window
