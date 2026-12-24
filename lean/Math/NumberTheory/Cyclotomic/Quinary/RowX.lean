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

/-- **Formula (3), regime `v ≤ Y`, `g w ≤ Y`.** Here `J = K - 1`, `L_c = 0`, and the value is
`F_K(K + R) F_{I_c}(Y - v)`. -/
theorem Base.coeff_row_b (H : Base p q r t w) {K v R Y N : ℕ} (hK1 : 1 ≤ K) (hv1 : 1 ≤ v)
    (hvn : v ≤ p * q) (hKR : (K + R + 1) * r ≤ p * q * r) (hYr : Y < r)
    (hN : N / t = K * r - v - 1) (hZ : (w * N) % (p * q * r) = (K + R) * r + (Y - v))
    (hvY : v ≤ Y) (hYg : (p * q).totient * w ≤ Y) :
    (cyclotomic (p * q * r * t) ℤ).coeff N
      = HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) K ((K + R : ℕ) : ZMod (p * q))
          * HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q))
              (min ((p * q).totient + 1) ((Y - v) / w + 1)) ((Y - v : ℕ) : ZMod (p * q)) := by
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
  obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  have hJ : ((K' + 1) * r - v - 1 + (p * q).totient * w - (Y - v)) / r = K' := by
    have e : (K' + 1) * r = K' * r + r := by ring
    rw [show (K' + 1) * r - v - 1 + (p * q).totient * w - (Y - v)
        = (r - 1 + (p * q).totient * w - Y) + K' * r by omega,
      Nat.add_mul_div_right _ _ hr.pos, Nat.div_eq_of_lt (by omega), zero_add]
  have hLc : (K' * r + (Y - v) - ((K' + 1) * r - v - 1) + w - 1) / w = 0 := by
    have e : (K' + 1) * r = K' * r + r := by ring
    rw [show K' * r + (Y - v) - ((K' + 1) * r - v - 1) = 0 by omega]
    exact Nat.div_eq_of_lt (by omega)
  rw [hJ, hLc, if_pos (Nat.zero_le _)] at hcV
  rw [hcV]
  simp [HeightTwo.G, HeightTwo.F]

/-- **Formula (3), regime `Y < v`.** Here `T = K + R - 1`, `B = r + Y - v`, `J = K - 1`,
`L_c = 1`: the value is `F_K(K + R - 1) F_{I_c}(r + Y - v) - χ(R) G_{K,1}(r + Y - v)`. -/
theorem Base.coeff_row_c (H : Base p q r t w) {K v R Y N : ℕ} (hK1 : 1 ≤ K) (hR1 : 1 ≤ R)
    (hvn : v ≤ p * q) (hKR : (K + R + 1) * r ≤ p * q * r) (hYr : Y < r)
    (hN : N / t = K * r - v - 1) (hZ : (w * N) % (p * q * r) = (K + R - 1) * r + (r + Y - v))
    (hvY : Y < v) :
    (cyclotomic (p * q * r * t) ℤ).coeff N
      = HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) K ((K + R - 1 : ℕ) : ZMod (p * q))
          * HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q))
              (min ((p * q).totient + 1) ((r + Y - v) / w + 1)) ((r + Y - v : ℕ) : ZMod (p * q))
        - Ψ (p * q) (((K + R - 1 : ℕ) : ZMod (p * q)) - ((K - 1 : ℕ) : ZMod (p * q)))
          * HeightTwo.G (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (r : ZMod (p * q)) K 1
              ((r + Y - v : ℕ) : ZMod (p * q)) := by
  have hp := H.hp; have hq := H.hq; have hr := H.hr; have hgw := H.hgw; have hw := H.hw
  have hnw := H.n_lt_w
  have hwg : w ≤ (p * q).totient * w := Nat.le_mul_of_pos_left w (Nat.totient_pos.2 (by
    have := hp.two_le; have := hq.two_le; positivity))
  have hKr : r ≤ K * r := Nat.le_mul_of_pos_left r hK1
  have hK1r : K * r + r ≤ p * q * r := by
    have h1 : (K + 1) * r ≤ p * q * r := le_trans (Nat.mul_le_mul_right r (by omega)) hKR
    have h2 : (K + 1) * r = K * r + r := by ring
    omega
  have hcV := H.coeff_eq_V N (by rw [hN]; omega)
  have hBmod : ((K + R - 1) * r + (r + Y - v)) % r = r + Y - v := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hTdiv : ((K + R - 1) * r + (r + Y - v)) / r = K + R - 1 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hr.pos, Nat.div_eq_of_lt (by omega), zero_add]
  rw [hN, hZ, hBmod, hTdiv] at hcV
  have hBk : r + Y - v ≤ K * r - v - 1 + (p * q).totient * w := by omega
  rw [HeightTwo.V_formula _ _ _ _ (by omega) hgw (by omega) (F_cyclic hp hq) hBk] at hcV
  obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  have hJ : ((K' + 1) * r - v - 1 + (p * q).totient * w - (r + Y - v)) / r = K' := by
    have e : (K' + 1) * r = K' * r + r := by ring
    rw [show (K' + 1) * r - v - 1 + (p * q).totient * w - (r + Y - v)
        = ((p * q).totient * w - 1 - Y) + K' * r by omega,
      Nat.add_mul_div_right _ _ hr.pos, Nat.div_eq_of_lt (by omega), zero_add]
  have hLc : (K' * r + (r + Y - v) - ((K' + 1) * r - v - 1) + w - 1) / w = 1 := by
    have e : (K' + 1) * r = K' * r + r := by ring
    rw [show K' * r + (r + Y - v) - ((K' + 1) * r - v - 1) + w - 1 = Y + 1 * w by omega,
      Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega)]
  rw [hJ, hLc] at hcV
  rw [if_pos (le_min (Nat.le_add_left _ _) (Nat.le_add_left _ _))] at hcV
  rw [hcV, Nat.add_sub_cancel]

/-- `Tz` in a range where only the point `y = (⌊L/q⌋ + 1) q` and the two `E` windows matter,
for `L < q`: the windows are `(L, L + p]` at `y` and at `y - q`. -/
lemma Tz_small {L y : ℕ} (hq : 0 < q) (hLq : L < q) (hy0 : y ≠ 0) :
    Tz p q L y = (if y = q then 1 else 0)
      + (if L < y - (q : ℤ) ∧ y - (q : ℤ) ≤ L + p then Bv p q L - Bz p q (y - q - p) else 0)
      - (if (L : ℤ) < y ∧ (y : ℤ) ≤ L + p then Bv p q L - Bz p q (y - p) else 0) := by
  unfold Tz Ez
  have hLq' : L / q = 0 := Nat.div_eq_of_lt hLq
  rw [hLq', zero_add, one_mul]
  have c1 : ¬ (y : ℤ) = 0 := by exact_mod_cast hy0
  simp only [c1, if_false, neg_zero, zero_add]
  congr 2
  by_cases h : y = q
  · subst h; simp
  · have : ¬ (y : ℤ) = (q : ℕ) := by exact_mod_cast h
    simp [h, this]

/-- **Row `k₀`, the band `p ≤ R < q`**: `F_{K₀+1}(K₀ + R) = F_{K₀}(K₀ + R) = 0` and
`F_{K₀}(K₀ + R - 1) = [R = p]`, `K₀ = q - p + 1`. -/
lemma F_k0_band (hp : p.Prime) (hq : q.Prime) (hp3 : 3 ≤ p) (hpq : p < q) (hq1 : q % p = p - 1)
    {R : ℕ} (hpR : p ≤ R) (hRq : R < q) :
    HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (q - p + 1 + 1)
        ((q - p + 1 + R : ℕ) : ZMod (p * q)) = 0
    ∧ HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (q - p + 1)
        ((q - p + 1 + R : ℕ) : ZMod (p * q)) = 0
    ∧ HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (q - p + 1)
        ((q - p + 1 + R - 1 : ℕ) : ZMod (p * q)) = if R = p then 1 else 0 := by
  have hpq5 : 3 * q ≤ p * q := Nat.mul_le_mul_right q hp3
  have hBz : ∀ t : ℕ, Bz p q (t : ℤ) = Bv p q t := fun t => by simp [Bz]
  refine ⟨?_, ?_, ?_⟩
  · rw [F_eq_Tz hp hq hpq (L := q - p + 1) (by omega) (by omega), Tz_small hq.pos (by omega) (by omega)]
    rw [if_neg (by omega), if_neg (by push_cast; omega)]
    by_cases hR : R = p
    ·       rw [if_pos (by push_cast; omega),
        show ((q - p + 1 + R : ℕ) : ℤ) - p = ((q - p + 1 : ℕ) : ℤ) by push_cast; omega, hBz]; ring
    · rw [if_neg (by push_cast; omega)]; ring
  · have h := F_eq_Tz hp hq hpq (L := q - p) (y := q - p + 1 + R) (by omega) (by omega)
    rw [h, Tz_small hq.pos (by omega) (by omega)]
    rw [if_neg (by omega), if_neg (by push_cast; omega), if_neg (by push_cast; omega)]; ring
  · have h := F_eq_Tz hp hq hpq (L := q - p) (y := q - p + 1 + R - 1) (by omega) (by omega)
    rw [h, Tz_small hq.pos (by omega) (by omega)]
    by_cases hR : R = p
    · rw [if_pos (by omega), if_neg (by push_cast; omega), if_pos (by push_cast; omega), if_pos hR,
        show ((q - p + 1 + R - 1 : ℕ) : ℤ) - p = ((q - p : ℕ) : ℤ) by
          push_cast [show 1 ≤ q - p + 1 + R by omega]; omega, hBz]; ring
    · rw [if_neg (by omega), if_neg (by push_cast; omega), if_neg (by push_cast; omega), if_neg hR]
      ring

/-- `g + p + q = pq + 1`. -/
lemma totient_add_pq (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    (p * q).totient + p + q = p * q + 1 := by
  rw [Nat.totient_mul ((Nat.coprime_primes hp hq).2 hpq.ne), Nat.totient_prime hp,
    Nat.totient_prime hq]
  have := hp.one_lt; have := hq.one_lt
  zify [hp.one_lt.le, hq.one_lt.le]; ring

/-- `F_{I}(B) = 0` for `I ≥ g` as soon as `χ(B - g) = 0`. -/
lemma F_top_zero (hp : p.Prime) (hq : q.Prime) {I : ℕ} (hI : (p * q).totient ≤ I)
    (hI' : I ≤ (p * q).totient + 1) (x : ZMod (p * q))
    (hx : Ψ (p * q) (x - (((p * q).totient : ℕ) : ZMod (p * q))) = 0) :
    HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) I x = 0 := by
  rcases eq_or_lt_of_le hI' with h | h
  · rw [h]; exact F_cyclic hp hq x
  · have hIg : I = (p * q).totient := by omega
    have h1 := F_cyclic hp hq x
    unfold HeightTwo.F at h1 ⊢
    rw [Finset.sum_range_succ, hx, mul_zero, add_zero] at h1
    rw [hIg]; exact h1

/-- **Row `k₀` vanishes on the band `p ≤ R < q`** (step-one proof, "We show `X < pr`", first
part). For a class `1/w`, an index `N` in row `k₀ = K₀ r - v₀` whose transformed column is
`X = R r + Y` with `p ≤ R < q` and `X ≡ d (mod pq)`, `1 ≤ d ≤ 3`, has `[X^N]Φ_{mt} = 0`. -/
theorem Base.coeff_k0_band (H : Base p q r t w) (hp5 : 5 ≤ p) (hq1 : q % p = p - 1)
    (hr1 : r % (p * q) = 1 ∨ r % (p * q) = p * q - 1) {R Y N d : ℕ} (hpR : p ≤ R) (hRq : R < q)
    (hYr : Y < r) (hN : N / t = (q - p + 1) * r - (p * q - q) - 1)
    (hZ : (w * N) % (p * q * r) = (q - p + 1) * r - (p * q - q) + (R * r + Y))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (hd : ((R * r + Y : ℕ) : ZMod (p * q)) = d) :
    (cyclotomic (p * q * r * t) ℤ).coeff N = 0 := by
  have hp := H.hp; have hq := H.hq; have hr := H.hr; have hgw := H.hgw; have hw := H.hw
  have hpq := H.hpq; have hqr := H.hqr; have hnw := H.n_lt_w; have hp3 := H.hp3
  have : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have hpq5 : 5 * q ≤ p * q := Nat.mul_le_mul_right q hp5
  have hgpq := totient_add_pq hp hq hpq
  obtain ⟨-, h2p⟩ := k0_aux hp hpq hq1
  have hwg : w ≤ (p * q).totient * w := Nat.le_mul_of_pos_left w (Nat.totient_pos.2 (by omega))
  obtain ⟨hF1, hF0, hFm⟩ := F_k0_band hp hq hp3 hpq hq1 hpR hRq
  have hΨR : Ψ (p * q) (((q - p + 1 + R : ℕ) : ZMod (p * q)) - ((q - p + 1 : ℕ) : ZMod (p * q))) = 0 := by
    rw [show ((q - p + 1 + R : ℕ) : ZMod (p * q)) - ((q - p + 1 : ℕ) : ZMod (p * q)) = ((R : ℕ) : ZMod (p * q))
      by push_cast; ring, Psi_nat hp hq hpq (by omega), if_neg (by omega), if_neg (by omega)]; ring
  have hKR : (q - p + 1 + R + 1) * r ≤ p * q * r := Nat.mul_le_mul_right r (by omega)
  have hRr : R * r + r ≤ q * r := by
    have : (R + 1) * r ≤ q * r := Nat.mul_le_mul_right r (by omega)
    rwa [add_mul, one_mul] at this
  have h3r : 3 * r ≤ (q - p + 1) * r := Nat.mul_le_mul_right r (by omega)
  have hv0 : p * q - q < r := by omega
  have eKR : (q - p + 1 + R) * r = (q - p + 1) * r + R * r := by ring
  rcases le_or_gt (p * q - q) Y with hvY | hvY
  · rcases lt_or_ge Y ((p * q).totient * w) with hYg | hYg
    · rw [H.coeff_row_a (K := q - p + 1) (v := p * q - q) (R := R) (Y := Y) (by omega) (by omega)
        (by omega) hKR hYr hN (by rw [hZ, eKR]; omega) hvY hYg, hF1, hF0, hΨR]
      split_ifs <;> ring
    · rw [H.coeff_row_b (K := q - p + 1) (v := p * q - q) (R := R) (Y := Y) (by omega) (by omega)
        (by omega) hKR hYr hN (by rw [hZ, eKR]; omega) hvY hYg, hF0, zero_mul]
  · have eKR' : (q - p + 1 + R - 1) * r + r = (q - p + 1) * r + R * r := by
      rw [← eKR, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    rw [H.coeff_row_c (K := q - p + 1) (v := p * q - q) (R := R) (Y := Y) (by omega) (by omega)
      (by omega) hKR hYr hN (by rw [hZ]; omega) hvY, hFm,
      show ((q - p + 1 + R - 1 : ℕ) : ZMod (p * q)) - ((q - p + 1 - 1 : ℕ) : ZMod (p * q))
        = ((q - p + 1 + R : ℕ) : ZMod (p * q)) - ((q - p + 1 : ℕ) : ZMod (p * q)) by
        push_cast [show 1 ≤ q - p + 1 + R by omega, show 1 ≤ q - p + 1 by omega]; ring, hΨR]
    split_ifs with hRp
    · -- `R = p`: the top cut `F_{I_c}` at `B - g = 2q + d` (or `2q + 2p - 2 + d`) vanishes
      rw [one_mul, zero_mul, sub_zero]
      have hIc : (p * q).totient ≤ min ((p * q).totient + 1) ((r + Y - (p * q - q)) / w + 1) := by
        apply le_min (by omega)
        have : ((p * q).totient - 1) * w ≤ r + Y - (p * q - q) := by
          have e : ((p * q).totient - 1) * w + w = (p * q).totient * w := by
            rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
          omega
        have := (Nat.le_div_iff_mul_le (by omega)).2 this
        omega
      apply F_top_zero hp hq hIc (min_le_left _ _)
      have hgc : (((p * q).totient : ℕ) : ZMod (p * q)) = 1 - p - q := by
        have h := congrArg (fun x : ℕ => (x : ZMod (p * q))) hgpq
        push_cast at h
        linear_combination h + pq_zero_aux
      have hdY : (Y : ZMod (p * q)) = d - p * r := by
        rw [← hd, hRp]; push_cast; ring
      have hB : ((r + Y - (p * q - q) : ℕ) : ZMod (p * q)) = r + Y + q := by
        push_cast [show p * q - q ≤ r + Y by omega, show q ≤ p * q by omega]
        linear_combination (-1 : ZMod (p * q)) * pq_zero_aux
      rw [hB, hgc, hdY]
      rcases hr1 with hr1 | hr1
      · have hrc : (r : ZMod (p * q)) = 1 := by rw [← ZMod.natCast_mod, hr1, Nat.cast_one]
        rw [hrc, show (1 : ZMod (p * q)) + (d - p * 1) + q - (1 - p - q) = ((2 * q + d : ℕ) : ZMod (p * q))
          by push_cast; ring, Psi_nat hp hq hpq (by omega), if_neg (by omega), if_neg (by omega)]; ring
      · have hrc : (r : ZMod (p * q)) = -1 := by
          rw [← ZMod.natCast_mod, hr1, Nat.cast_sub (by omega), ZMod.natCast_self]; ring
        rw [hrc, show (-1 : ZMod (p * q)) + (d - p * -1) + q - (1 - p - q)
          = ((2 * q + 2 * p - 2 + d : ℕ) : ZMod (p * q)) by
          push_cast [show 2 ≤ 2 * q + 2 * p by omega]; ring,
          Psi_nat hp hq hpq (by omega), if_neg (by omega), if_neg (by omega)]; ring
    · ring

/-- **`G` for `ρ = 1`**: `G_{M,N}(x) = Σ_{e<N} b_e F_M(x + M - 1 - e)`. -/
lemma G_swap_pos (ρ : ZMod (p * q)) (hρ : ρ = 1) (M N : ℕ) (x : ZMod (p * q)) :
    HeightTwo.G (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) ρ M N x
      = ∑ e ∈ range N, (cyclotomic (p * q) ℤ).coeff e
          * HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) M
              (x + ((M - 1 : ℕ) : ZMod (p * q)) - (e : ZMod (p * q))) := by
  unfold HeightTwo.G HeightTwo.F
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => sum_congr rfl fun d hd => ?_
  have hdM := mem_range.1 hd
  rw [hρ, one_mul]
  have : x + ((M - 1 - d : ℕ) : ZMod (p * q)) - (e : ZMod (p * q))
      = x + ((M - 1 : ℕ) : ZMod (p * q)) - (e : ZMod (p * q)) - (d : ZMod (p * q)) := by
    push_cast [Nat.cast_sub (show d ≤ M - 1 by omega)]; ring
  rw [this]; ring

/-- **`G` for `ρ = -1`**: `G_{M,N}(x) = Σ_{e<N} b_e F'_M(x - (M - 1) - e)` with the reflected
inner sum `Σ_{d<M} b_d χ(y + d)`. -/
lemma G_swap_neg (ρ : ZMod (p * q)) (hρ : ρ = -1) (M N : ℕ) (x : ZMod (p * q)) :
    HeightTwo.G (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) ρ M N x
      = ∑ e ∈ range N, (cyclotomic (p * q) ℤ).coeff e
          * ∑ d ∈ range M, (cyclotomic (p * q) ℤ).coeff d
              * Ψ (p * q) (x - ((M - 1 : ℕ) : ZMod (p * q)) - (e : ZMod (p * q)) + (d : ZMod (p * q))) := by
  unfold HeightTwo.G HeightTwo.F
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => sum_congr rfl fun d hd => ?_
  have hdM := mem_range.1 hd
  rw [hρ]
  have : x + -1 * ((M - 1 - d : ℕ) : ZMod (p * q)) - (e : ZMod (p * q))
      = x - ((M - 1 : ℕ) : ZMod (p * q)) - (e : ZMod (p * q)) + (d : ZMod (p * q)) := by
    push_cast [Nat.cast_sub (show d ≤ M - 1 by omega)]; ring
  rw [this]; ring

lemma F_succ' (N : ℕ) (x : ZMod (p * q)) :
    HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (N + 1) x
      = HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) N x
        + (cyclotomic (p * q) ℤ).coeff N * Ψ (p * q) (x - (N : ZMod (p * q))) := by
  unfold HeightTwo.F; rw [sum_range_succ]

/-- `G_{M+1,N}(x) = G_{M,N}(x + ρ) + b_M F_N(x)`. -/
lemma G_succ (ρ : ZMod (p * q)) (M N : ℕ) (x : ZMod (p * q)) :
    HeightTwo.G (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) ρ (M + 1) N x
      = HeightTwo.G (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) ρ M N (x + ρ)
        + (cyclotomic (p * q) ℤ).coeff M * HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) N x := by
  unfold HeightTwo.G
  rw [sum_range_succ, show M + 1 - 1 - M = 0 by omega, Nat.cast_zero, mul_zero, add_zero]
  congr 1
  refine sum_congr rfl fun d hd => ?_
  have hdM := mem_range.1 hd
  congr 2
  rw [show M + 1 - 1 - d = (M - 1 - d) + 1 by omega]
  push_cast; ring

/-- `F_g(x) = -χ(x - g)`. -/
lemma F_tot (hp : p.Prime) (hq : q.Prime) (x : ZMod (p * q)) :
    HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (p * q).totient x
      = -Ψ (p * q) (x - (((p * q).totient : ℕ) : ZMod (p * q))) := by
  have h := F_cyclic hp hq x
  rw [F_succ'] at h
  have hb : (cyclotomic (p * q) ℤ).coeff (p * q).totient = 1 := by
    have := (cyclotomic.monic (p * q) ℤ).coeff_natDegree
    rwa [natDegree_cyclotomic] at this
  rw [hb, one_mul] at h
  linarith

/-- **Formula (3), regime `v ≤ Y < g w`, one expression.** With `I_c ≤ L_c` the two branches of
`Base.coeff_row_a` agree: `[X^N]Φ_{mt} = F_K(K+R) F_{I_c}(Y-v) - χ(R) G_{K,L_c}(Y - v + r)`. -/
theorem Base.coeff_row_a' (H : Base p q r t w) {K v R Y N : ℕ} (hK1 : 1 ≤ K) (hv1 : 1 ≤ v)
    (hvn : v ≤ p * q) (hKR : (K + R + 1) * r ≤ p * q * r) (hYr : Y < r)
    (hN : N / t = K * r - v - 1) (hZ : (w * N) % (p * q * r) = (K + R) * r + (Y - v))
    (hvY : v ≤ Y) (hYg : Y < (p * q).totient * w) :
    (cyclotomic (p * q * r * t) ℤ).coeff N
      = HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) K ((K + R : ℕ) : ZMod (p * q))
            * HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q))
                (min ((p * q).totient + 1) ((Y - v) / w + 1)) ((Y - v : ℕ) : ZMod (p * q))
          - Ψ (p * q) (((K + R : ℕ) : ZMod (p * q)) - ((K : ℕ) : ZMod (p * q)))
            * HeightTwo.G (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (r : ZMod (p * q)) K
                (Y / w + 1) (((Y - v : ℕ) : ZMod (p * q)) + (r : ZMod (p * q))) := by
  rw [H.coeff_row_a hK1 hv1 hvn hKR hYr hN hZ hvY hYg]
  split_ifs with h
  · have hle : min ((p * q).totient + 1) ((Y - v) / w + 1) ≤ Y / w + 1 :=
      le_trans (min_le_right _ _) (by have := Nat.div_le_div_right (c := w) (Nat.sub_le Y v); omega)
    have heq : min ((p * q).totient + 1) ((Y - v) / w + 1) = Y / w + 1 := le_antisymm hle h
    rw [heq, F_succ', G_succ]
    have hT : ((K + R : ℕ) : ZMod (p * q)) - ((K : ℕ) : ZMod (p * q))
        = ((K + R : ℕ) : ZMod (p * q)) - (K : ZMod (p * q)) := rfl
    ring
  · rfl

/-- Picking one term: `Σ_{e<N} f_e [x - e = c] = [v < N] f_v`, `v = (x - c).val`. -/
lemma sum_pick [NeZero (p * q)] (f : ℕ → ℤ) {N : ℕ} (hN : N ≤ p * q) (x c : ZMod (p * q)) :
    ∑ e ∈ range N, f e * (if x - (e : ZMod (p * q)) = c then 1 else 0)
      = if (x - c).val < N then f (x - c).val else 0 := by
  have key : ∀ e ∈ range N, (x - (e : ZMod (p * q)) = c ↔ e = (x - c).val) := by
    intro e he
    have he' := mem_range.1 he
    constructor
    · intro h
      rw [show x - c = (e : ZMod (p * q)) by rw [← h]; ring, ZMod.val_natCast,
        Nat.mod_eq_of_lt (by omega)]
    · intro h
      rw [h, ZMod.natCast_zmod_val]; ring
  rw [sum_congr rfl fun e he => by rw [if_congr (key e he) rfl rfl]]
  simp only [mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq' (range N) (x - c).val f]
  simp only [mem_range]

lemma cast_inj_lt {a c : ℕ} (ha : a < p * q) (hc : c < p * q) :
    ((a : ℕ) : ZMod (p * q)) = ((c : ℕ) : ZMod (p * q)) ↔ a = c := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc]

lemma Bv_q_sub_p (hp : p.Prime) (hq : q.Prime) (hpq : p < q) : Bv p q (q - p) = 0 := by
  have := hp.pos
  rw [B_lt_q hp (by omega), if_neg]
  intro h
  have h2 : p ∣ q := by
    have := Nat.dvd_add h (dvd_refl p); rwa [Nat.sub_add_cancel hpq.le] at this
  rcases (Nat.prime_dvd_prime_iff_eq hp hq).1 h2 with h3
  omega

/-- `E_{q-p}(a) = -[a = K₀]`, `K₀ = q - p + 1`. -/
lemma Ez_K0 (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hq1 : q % p = p - 1) (a : ℤ) :
    Ez p q (q - p) a = -(if a = ((q - p + 1 : ℕ) : ℤ) then 1 else 0) := by
  obtain ⟨hdvd, h2p⟩ := k0_aux hp hpq hq1
  have hp0 := hp.pos
  have c1 : ((q - p : ℕ) : ℤ) = (q : ℤ) - p := by rw [Nat.cast_sub hpq.le]
  have c2 : ((q - p + 1 : ℕ) : ℤ) = (q : ℤ) - p + 1 := by push_cast [Nat.cast_sub hpq.le]; ring
  have c3 : ((q + 1 - 2 * p : ℕ) : ℤ) = (q : ℤ) + 1 - 2 * p := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  unfold Ez
  rw [Bv_q_sub_p hp hq hpq]
  by_cases hw : ((q - p : ℕ) : ℤ) < a ∧ a ≤ ((q - p : ℕ) : ℤ) + p
  · rw [if_pos hw]
    rw [c1] at hw
    obtain ⟨t, ht⟩ : ∃ t : ℕ, a - p = t := ⟨(a - p).toNat, by omega⟩
    rw [ht, Bz_natCast, B_lt_q hp (by omega)]
    by_cases ha : a = ((q - p + 1 : ℕ) : ℤ)
    · rw [if_pos ha, if_pos]
      · ring
      · have : t = q + 1 - 2 * p := by push_cast at ha hw ht; omega
        rw [this]; exact Nat.dvd_sub hdvd (Dvd.intro_left 2 rfl)
    · rw [if_neg ha, if_neg]
      · ring
      intro hpt
      have h1 : p ∣ t - (q + 1 - 2 * p) := Nat.dvd_sub hpt (Nat.dvd_sub hdvd (Dvd.intro_left 2 rfl))
      have h3 : t - (q + 1 - 2 * p) < p := by rw [c2] at ha; omega
      have h4 := Nat.eq_zero_of_dvd_of_lt h1 h3
      apply ha; rw [c2]; omega
  · rw [if_neg hw, if_neg]
    · ring
    intro ha; apply hw; rw [ha, c1, c2]; omega

/-- **`F_{K₀}` in closed form**: unit masses `+1` at `K₀`, `q` and `-1` at `q + K₀`, `0`. -/
lemma F_K0_eq (hp : p.Prime) (hq : q.Prime) (hp3 : 3 ≤ p) (hpq : p < q) (hq1 : q % p = p - 1)
    (x : ZMod (p * q)) :
    HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (q - p + 1) x
      = (if x = ((q - p + 1 : ℕ) : ZMod (p * q)) then 1 else 0)
        + (if x = ((q : ℕ) : ZMod (p * q)) then 1 else 0)
        - (if x = ((2 * q - p + 1 : ℕ) : ZMod (p * q)) then 1 else 0)
        - (if x = ((0 : ℕ) : ZMod (p * q)) then 1 else 0) := by
  have : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have hpq5 : 3 * q ≤ p * q := Nat.mul_le_mul_right q hp3
  obtain ⟨-, h2p⟩ := k0_aux hp hpq hq1
  obtain ⟨y, rfl⟩ : ∃ y : ℕ, ((y : ℕ) : ZMod (p * q)) = x := ⟨x.val, ZMod.natCast_zmod_val x⟩
  wlog hy : y < p * q generalizing y
  · have := this (y % (p * q)) (Nat.mod_lt _ (by omega))
    rwa [ZMod.natCast_mod] at this
  rw [F_eq_Tz hp hq hpq (L := q - p) (by omega) hy]
  unfold Tz
  rw [Nat.div_eq_of_lt (show q - p < q by omega), zero_add, one_mul, Ez_K0 hp hq hpq hq1,
    Ez_K0 hp hq hpq hq1]
  simp only [cast_inj_lt (p := p) (q := q) hy (show q - p + 1 < p * q by omega),
    cast_inj_lt (p := p) (q := q) hy (show q < p * q by omega),
    cast_inj_lt (p := p) (q := q) hy (show 2 * q - p + 1 < p * q by omega),
    cast_inj_lt (p := p) (q := q) hy (show 0 < p * q by omega)]
  have e1 : ((y : ℤ) = ((q : ℕ) : ℤ)) ↔ y = q := by constructor <;> intro h <;> omega
  have e2 : ((y : ℤ) - (q : ℤ) = ((q - p + 1 : ℕ) : ℤ)) ↔ y = 2 * q - p + 1 := by
    constructor <;> intro h <;> push_cast at h ⊢ <;> omega
  have e3 : ((y : ℤ) = ((q - p + 1 : ℕ) : ℤ)) ↔ y = q - p + 1 := by
    constructor <;> intro h <;> omega
  have e4 : ((y : ℤ) = 0) ↔ y = 0 := by constructor <;> intro h <;> omega
  rw [if_congr e1 rfl rfl, if_congr e2 rfl rfl, if_congr e3 rfl rfl, if_congr e4 rfl rfl]
  ring

/-- `F_{K₀}(K₀ + q + a) = -[a = 0]` for `a < p`. -/
lemma F_K0_q (hp : p.Prime) (hq : q.Prime) (hp3 : 3 ≤ p) (hpq : p < q) (hq1 : q % p = p - 1)
    {a : ℕ} (ha : a < p) :
    HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (q - p + 1)
      ((q - p + 1 + (q + a) : ℕ) : ZMod (p * q)) = -(if a = 0 then 1 else 0) := by
  have hpq5 : 3 * q ≤ p * q := Nat.mul_le_mul_right q hp3
  obtain ⟨-, h2p⟩ := k0_aux hp hpq hq1
  have hx : q - p + 1 + (q + a) < p * q := by omega
  rw [F_K0_eq hp hq hp3 hpq hq1]
  simp only [cast_inj_lt (p := p) (q := q) hx (show q - p + 1 < p * q by omega),
    cast_inj_lt (p := p) (q := q) hx (show q < p * q by omega),
    cast_inj_lt (p := p) (q := q) hx (show 2 * q - p + 1 < p * q by omega),
    cast_inj_lt (p := p) (q := q) hx (show 0 < p * q by omega)]
  rw [if_neg (show ¬ q - p + 1 + (q + a) = q - p + 1 by omega),
    if_neg (show ¬ q - p + 1 + (q + a) = q by omega),
    if_neg (show ¬ q - p + 1 + (q + a) = 0 by omega)]
  by_cases h : a = 0
  · rw [if_pos (show q - p + 1 + (q + a) = 2 * q - p + 1 by omega), if_pos h]; ring
  · rw [if_neg (show ¬ q - p + 1 + (q + a) = 2 * q - p + 1 by omega), if_neg h]; ring

/-- `F_N(d) = -[N = 1]` for `1 ≤ d ≤ 3 < p`. -/
lemma F_small (hp : p.Prime) (hq : q.Prime) (hp5 : 5 ≤ p) (hpq : p < q) {N d : ℕ} (hN1 : 1 ≤ N)
    (hNg : N ≤ (p * q).totient + 1) (hd1 : 1 ≤ d) (hd3 : d ≤ 3) :
    HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) N ((d : ℕ) : ZMod (p * q))
      = if N = 1 then -1 else 0 := by
  have hgpq := totient_add_pq hp hq hpq
  have hpq5 : 5 * q ≤ p * q := Nat.mul_le_mul_right q hp5
  rcases eq_or_lt_of_le hNg with h | h
  · rw [h, F_cyclic hp hq, if_neg (by have := Nat.totient_pos.2 (show 0 < p * q by omega); omega)]
  rw [F_eq_Tz' hp hq hpq hN1 (by omega) (by omega)]
  rcases le_or_gt d (N - 1) with hdN | hdN
  · rw [Tz_le hq.pos (by omega) hdN, if_neg (by omega)]
  · rw [Tz_lt_q (by omega) (by omega) (by omega), Ez_in_lt hdN (by omega) (by omega),
      B_lt_q hp (by omega)]
    by_cases hN : N = 1
    · rw [if_pos (by rw [hN]; exact dvd_zero p), if_pos hN]
    · rw [if_neg, if_neg hN]
      · ring
      intro h; have := Nat.le_of_dvd (by omega) h; omega

lemma val_cast_lt [NeZero (p * q)] {k : ℕ} (hk : k < p * q) : ((k : ℕ) : ZMod (p * q)).val = k := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk]

/-- `G_{1,N} = F_N`. -/
lemma G_one (hp : p.Prime) (hq : q.Prime) (ρ : ZMod (p * q)) (N : ℕ) (x : ZMod (p * q)) :
    HeightTwo.G (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) ρ 1 N x
      = HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) N x := by
  unfold HeightTwo.G
  rw [sum_range_one, cyclotomic_coeff_zero ℤ (by nlinarith [hp.two_le, hq.two_le])]
  simp

/-- `F_N(x) = 0` when `χ(x - e) = 0` for every `e < N`. -/
lemma F_win {N : ℕ} {x : ZMod (p * q)} (h : ∀ e < N, Ψ (p * q) (x - (e : ZMod (p * q))) = 0) :
    HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) N x = 0 := by
  unfold HeightTwo.F
  exact sum_eq_zero fun e he => by rw [h e (mem_range.1 he), mul_zero]

/-- `b_{K₀ + j} = b_j` for `j + 1 < p`. -/
lemma coeff_K0_add (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hq1 : q % p = p - 1) {j : ℕ}
    (hj : j + 1 < p) :
    (cyclotomic (p * q) ℤ).coeff (q - p + 1 + j) = (cyclotomic (p * q) ℤ).coeff j := by
  obtain ⟨hdvd, h2p⟩ := k0_aux hp hpq hq1
  have hK : p ∣ q - p + 1 := by
    have := Nat.dvd_sub hdvd (dvd_refl p); rwa [show q + 1 - p = q - p + 1 by omega] at this
  rw [coeff_lt_q hp hq hpq (by omega) (by omega)]
  rcases Nat.eq_zero_or_pos j with h0 | h0
  · subst h0
    rw [cyclotomic_coeff_zero ℤ (by nlinarith [hp.two_le, hq.two_le]), add_zero, if_pos hK, if_neg]
    · ring
    rw [show q - p + 1 - 1 = q - p by omega]
    intro h
    have := Nat.dvd_sub hK h
    rw [show q - p + 1 - (q - p) = 1 by omega] at this
    exact hp.one_lt.ne' (Nat.dvd_one.1 this)
  · rw [coeff_lt_q hp hq hpq h0 (by omega), show q - p + 1 + j - 1 = q - p + 1 + (j - 1) by omega,
      if_congr (Nat.dvd_add_right hK) rfl rfl, if_congr (Nat.dvd_add_right hK) rfl rfl]

/-- `b_{K₀ - i} = 0` for `1 ≤ i ≤ p - 2`. -/
lemma coeff_K0_sub (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hq1 : q % p = p - 1) {i : ℕ}
    (hi1 : 1 ≤ i) (hi : i + 2 ≤ p) : (cyclotomic (p * q) ℤ).coeff (q - p + 1 - i) = 0 := by
  obtain ⟨hdvd, h2p⟩ := k0_aux hp hpq hq1
  have hK : p ∣ q - p + 1 := by
    have := Nat.dvd_sub hdvd (dvd_refl p); rwa [show q + 1 - p = q - p + 1 by omega] at this
  rw [coeff_lt_q hp hq hpq (by omega) (by omega), if_neg, if_neg]
  · ring
  · intro h
    have := Nat.dvd_sub hK h
    rw [show q - p + 1 - (q - p + 1 - i - 1) = i + 1 by omega] at this
    have := Nat.le_of_dvd (by omega) this; omega
  · intro h
    have := Nat.dvd_sub hK h
    rw [show q - p + 1 - (q - p + 1 - i) = i by omega] at this
    have := Nat.le_of_dvd (by omega) this; omega

/-- **`G_{K₀,L}` for `ρ = 1`**, by (4): four picked binary entries. -/
lemma G_K0 (hp : p.Prime) (hq : q.Prime) (hp3 : 3 ≤ p) (hpq : p < q) (hq1 : q % p = p - 1)
    (ρ : ZMod (p * q)) (hρ : ρ = 1) {L : ℕ} (hL : L ≤ p * q) (x : ZMod (p * q)) :
    HeightTwo.G (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) ρ (q - p + 1) L x
      = (if (x + ((q - p + 1 - 1 : ℕ) : ZMod (p * q)) - ((q - p + 1 : ℕ) : ZMod (p * q))).val < L
          then (cyclotomic (p * q) ℤ).coeff
            (x + ((q - p + 1 - 1 : ℕ) : ZMod (p * q)) - ((q - p + 1 : ℕ) : ZMod (p * q))).val else 0)
        + (if (x + ((q - p + 1 - 1 : ℕ) : ZMod (p * q)) - ((q : ℕ) : ZMod (p * q))).val < L
          then (cyclotomic (p * q) ℤ).coeff
            (x + ((q - p + 1 - 1 : ℕ) : ZMod (p * q)) - ((q : ℕ) : ZMod (p * q))).val else 0)
        - (if (x + ((q - p + 1 - 1 : ℕ) : ZMod (p * q)) - ((2 * q - p + 1 : ℕ) : ZMod (p * q))).val < L
          then (cyclotomic (p * q) ℤ).coeff
            (x + ((q - p + 1 - 1 : ℕ) : ZMod (p * q)) - ((2 * q - p + 1 : ℕ) : ZMod (p * q))).val else 0)
        - (if (x + ((q - p + 1 - 1 : ℕ) : ZMod (p * q)) - ((0 : ℕ) : ZMod (p * q))).val < L
          then (cyclotomic (p * q) ℤ).coeff
            (x + ((q - p + 1 - 1 : ℕ) : ZMod (p * q)) - ((0 : ℕ) : ZMod (p * q))).val else 0) := by
  have : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
  rw [G_swap_pos ρ hρ]
  simp only [F_K0_eq hp hq hp3 hpq hq1, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib,
    sum_pick _ hL]

/-- **Row `k₀` on the band `R = q + a`, `ε = 1`** (step-one proof, "We show `X < pr`"): a positive
coefficient forces `L ≤ K₀`, i.e. `Y < (K₀ + 1) w`. -/
theorem Base.band_k0_pos (H : Base p q r t w) (hp5 : 5 ≤ p) (hq1 : q % p = p - 1)
    (hr1 : r % (p * q) = 1) {a Y N d : ℕ} (ha : a < p) (hYr : Y < r)
    (hN : N / t = (q - p + 1) * r - (p * q - q) - 1)
    (hZ : (w * N) % (p * q * r) = (q - p + 1) * r - (p * q - q) + ((q + a) * r + Y))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (hd : (((q + a) * r + Y : ℕ) : ZMod (p * q)) = d)
    (hpos : 0 < (cyclotomic (p * q * r * t) ℤ).coeff N) : Y < (q - p + 2) * w := by
  have hp := H.hp; have hq := H.hq; have hr := H.hr; have hgw := H.hgw; have hw := H.hw
  have hpq := H.hpq; have hqr := H.hqr; have hnw := H.n_lt_w; have hp3 := H.hp3
  have : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have hpq5 : 5 * q ≤ p * q := Nat.mul_le_mul_right q hp5
  have hgpq := totient_add_pq hp hq hpq
  obtain ⟨-, h2p⟩ := k0_aux hp hpq hq1
  by_contra hY; push_neg at hY
  have h2w : 2 * w ≤ (q - p + 2) * w := Nat.mul_le_mul_right w (by omega)
  have hvY : p * q - q ≤ Y := by omega
  have hrc : (r : ZMod (p * q)) = 1 := by rw [← ZMod.natCast_mod, hr1, Nat.cast_one]
  have hB : ((Y - (p * q - q) : ℕ) : ZMod (p * q)) = (d : ZMod (p * q)) - a := by
    push_cast [Nat.cast_sub hvY, Nat.cast_sub (show q ≤ p * q by omega)] at hd ⊢
    rw [hrc] at hd
    linear_combination hd - pq_zero_aux
  have hKR : (q - p + 1 + (q + a) + 1) * r ≤ p * q * r := Nat.mul_le_mul_right r (by omega)
  have eKR : (q - p + 1 + (q + a)) * r = (q - p + 1) * r + (q + a) * r := by ring
  have h3r : 3 * r ≤ (q - p + 1) * r := Nat.mul_le_mul_right r (by omega)
  have hv0 : p * q - q < r := by omega
  -- the cut `I_c` is at least `2`
  have hIc2 : 2 ≤ min ((p * q).totient + 1) ((Y - (p * q - q)) / w + 1) := by
    apply le_min (by have := Nat.totient_pos.2 (show 0 < p * q by omega); omega)
    have : 1 ≤ (Y - (p * q - q)) / w := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
    omega
  have hFI : -(if a = 0 then (1 : ℤ) else 0) * HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q))
      (min ((p * q).totient + 1) ((Y - (p * q - q)) / w + 1)) ((Y - (p * q - q) : ℕ) : ZMod (p * q))
      = 0 := by
    by_cases ha0 : a = 0
    · rw [hB, ha0, Nat.cast_zero, sub_zero,
        F_small hp hq hp5 hpq (by omega) (min_le_left _ _) hd1 hd3,
        if_neg (show ¬ min ((p * q).totient + 1) ((Y - (p * q - q)) / w + 1) = 1 by omega)]; ring
    · rw [if_neg ha0]; ring
  rcases lt_or_ge Y ((p * q).totient * w) with hYg | hYg
  · rw [H.coeff_row_a' (K := q - p + 1) (v := p * q - q) (R := q + a) (Y := Y) (by omega) (by omega)
      (by omega) hKR hYr hN (by rw [hZ, eKR]; omega) hvY hYg, F_K0_q hp hq hp3 hpq hq1 ha, hFI,
      show ((q - p + 1 + (q + a) : ℕ) : ZMod (p * q)) - ((q - p + 1 : ℕ) : ZMod (p * q))
        = ((q + a : ℕ) : ZMod (p * q)) by push_cast; ring,
      Psi_nat hp hq hpq (by omega), if_pos (by omega), if_neg (by omega)] at hpos
    have hLg : Y / w + 1 ≤ (p * q).totient := by
      have := (Nat.div_lt_iff_lt_mul (by omega)).2 hYg; omega
    have hLK : q - p + 1 + 2 ≤ Y / w + 1 := by
      have : q - p + 2 ≤ Y / w := (Nat.le_div_iff_mul_le (by omega)).2 hY
      omega
    have cK : ((q - p + 1 - 1 : ℕ) : ZMod (p * q)) = (q : ZMod (p * q)) - p := by
      rw [show q - p + 1 - 1 = q - p by omega, Nat.cast_sub hpq.le]
    have c2q : ((2 * q - p + 1 : ℕ) : ZMod (p * q)) = 2 * (q : ZMod (p * q)) - p + 1 := by
      rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring
    have hX1 : ((Y - (p * q - q) : ℕ) : ZMod (p * q)) + (r : ZMod (p * q))
        + ((q - p + 1 - 1 : ℕ) : ZMod (p * q)) = (d : ZMod (p * q)) - a + 1 + q - p := by
      rw [hB, hrc, cK]; ring
    have hG : HeightTwo.G (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (r : ZMod (p * q)) (q - p + 1)
        (Y / w + 1) (((Y - (p * q - q) : ℕ) : ZMod (p * q)) + (r : ZMod (p * q))) = 0 := by
      rw [G_K0 hp hq hp3 hpq hq1 _ hrc (by omega), hX1]
      rcases le_or_gt a d with had | had
      · obtain ⟨j, hj⟩ : ∃ j, d = a + j := ⟨d - a, by omega⟩
        have e1 : (d : ZMod (p * q)) - a + 1 + q - p - ((q - p + 1 : ℕ) : ZMod (p * q))
            = ((j : ℕ) : ZMod (p * q)) := by
          rw [hj, Nat.cast_add (q - p), Nat.cast_sub hpq.le]; push_cast; ring
        have e2 : (d : ZMod (p * q)) - a + 1 + q - p - ((q : ℕ) : ZMod (p * q))
            = ((p * q + j + 1 - p : ℕ) : ZMod (p * q)) := by
          rw [hj, Nat.cast_sub (by omega)]; push_cast; linear_combination (-1 : ZMod (p * q)) * pq_zero_aux
        have e3 : (d : ZMod (p * q)) - a + 1 + q - p - ((2 * q - p + 1 : ℕ) : ZMod (p * q))
            = ((p * q + j - q : ℕ) : ZMod (p * q)) := by
          rw [hj, Nat.cast_sub (show q ≤ p * q + j by omega), c2q]
          push_cast; linear_combination (-1 : ZMod (p * q)) * pq_zero_aux
        have e4 : (d : ZMod (p * q)) - a + 1 + q - p - ((0 : ℕ) : ZMod (p * q))
            = ((q - p + 1 + j : ℕ) : ZMod (p * q)) := by
          rw [hj, Nat.cast_add (q - p + 1), Nat.cast_add (q - p), Nat.cast_sub hpq.le]; push_cast; ring
        rw [e1, e2, e3, e4, val_cast_lt (by omega), val_cast_lt (by omega), val_cast_lt (by omega),
          val_cast_lt (by omega), if_pos (show j < Y / w + 1 by omega),
          if_neg (show ¬ p * q + j + 1 - p < Y / w + 1 by omega),
          if_neg (show ¬ p * q + j - q < Y / w + 1 by omega), coeff_K0_add hp hq hpq hq1 (by omega)]
        by_cases hj1 : j ≤ 1
        · rw [if_pos (by omega)]; ring
        · have hb : (cyclotomic (p * q) ℤ).coeff j = 0 := by
            rw [coeff_lt_q hp hq hpq (by omega) (by omega), if_neg, if_neg]
            · ring
            · intro h; have := Nat.le_of_dvd (by omega) h; omega
            · intro h; have := Nat.le_of_dvd (by omega) h; omega
          rw [hb]; split_ifs <;> ring
      · obtain ⟨j, hj⟩ : ∃ j, a = d + j := ⟨a - d, by omega⟩
        have e1 : (d : ZMod (p * q)) - a + 1 + q - p - ((q - p + 1 : ℕ) : ZMod (p * q))
            = ((p * q - j : ℕ) : ZMod (p * q)) := by
          rw [hj, Nat.cast_add (q - p), Nat.cast_sub hpq.le, Nat.cast_sub (by omega)]; push_cast
          linear_combination (-1 : ZMod (p * q)) * pq_zero_aux
        have e2 : (d : ZMod (p * q)) - a + 1 + q - p - ((q : ℕ) : ZMod (p * q))
            = ((p * q + 1 - p - j : ℕ) : ZMod (p * q)) := by
          rw [hj, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast
          linear_combination (-1 : ZMod (p * q)) * pq_zero_aux
        have e3 : (d : ZMod (p * q)) - a + 1 + q - p - ((2 * q - p + 1 : ℕ) : ZMod (p * q))
            = ((p * q - q - j : ℕ) : ZMod (p * q)) := by
          rw [hj, Nat.cast_sub (show j ≤ p * q - q by omega), Nat.cast_sub (show q ≤ p * q by omega), c2q]
          push_cast; linear_combination (-1 : ZMod (p * q)) * pq_zero_aux
        have e4 : (d : ZMod (p * q)) - a + 1 + q - p - ((0 : ℕ) : ZMod (p * q))
            = ((q - p + 1 - j : ℕ) : ZMod (p * q)) := by
          rw [hj, Nat.cast_sub (show j ≤ q - p + 1 by omega), Nat.cast_add (q - p),
            Nat.cast_sub hpq.le]; push_cast; ring
        rw [e1, e2, e3, e4, val_cast_lt (by omega), val_cast_lt (by omega), val_cast_lt (by omega),
          val_cast_lt (by omega), if_neg (show ¬ p * q - j < Y / w + 1 by omega),
          if_neg (show ¬ p * q + 1 - p - j < Y / w + 1 by omega),
          if_neg (show ¬ p * q - q - j < Y / w + 1 by omega),
          coeff_K0_sub hp hq hpq hq1 (by omega) (by omega)]
        split_ifs <;> ring
    rw [hG] at hpos
    simp at hpos
  · rw [H.coeff_row_b (K := q - p + 1) (v := p * q - q) (R := q + a) (Y := Y) (by omega) (by omega)
      (by omega) hKR hYr hN (by rw [hZ, eKR]; omega) hvY hYg, F_K0_q hp hq hp3 hpq hq1 ha, hFI] at hpos
    exact lt_irrefl 0 hpos

/-- **Row `k₁ = r - (pq - p + 2)` on the band `R = q + a`, `ε = 1`**: for `Y < (K₀ + 1) w` the
coefficient is `≤ 0`. Both cuts are at most `K₀ + 1`, where `χ` vanishes on all arguments. -/
theorem Base.band_k1_nonpos (H : Base p q r t w) (hp5 : 5 ≤ p) (hq1 : q % p = p - 1)
    (hr1 : r % (p * q) = 1) {a Y N d : ℕ} (ha : a < p) (hYr : Y < r)
    (hN : N / t = 1 * r - (p * q - p + 2) - 1)
    (hZ : (w * N) % (p * q * r) = 1 * r - (p * q - p + 2) + ((q + a) * r + Y))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (hd : (((q + a) * r + Y : ℕ) : ZMod (p * q)) = d)
    (hY : Y < (q - p + 2) * w) : (cyclotomic (p * q * r * t) ℤ).coeff N ≤ 0 := by
  have hp := H.hp; have hq := H.hq; have hr := H.hr; have hgw := H.hgw; have hw := H.hw
  have hpq := H.hpq; have hqr := H.hqr; have hnw := H.n_lt_w; have hp3 := H.hp3
  have : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have hpq5 : 5 * q ≤ p * q := Nat.mul_le_mul_right q hp5
  have hgpq := totient_add_pq hp hq hpq
  obtain ⟨-, h2p⟩ := k0_aux hp hpq hq1
  have hrc : (r : ZMod (p * q)) = 1 := by rw [← ZMod.natCast_mod, hr1, Nat.cast_one]
  have hYc : (Y : ZMod (p * q)) = d - q - a := by
    push_cast at hd; rw [hrc] at hd; linear_combination hd
  have hKR : (1 + (q + a) + 1) * r ≤ p * q * r := Nat.mul_le_mul_right r (by omega)
  have hRr : (q + a) * r + r ≤ p * q * r := by
    have := Nat.mul_le_mul_right r (show q + a + 1 ≤ p * q by omega)
    rwa [add_mul, one_mul] at this
  have hwg : w ≤ (p * q).totient * w := Nat.le_mul_of_pos_left w (Nat.totient_pos.2 (by omega))
  have hv1 : p * q - p + 2 < r := by omega
  have hΨ0 : ∀ k : ℕ, q + p ≤ k → k < p * q → Ψ (p * q) ((k : ℕ) : ZMod (p * q)) = 0 := by
    intro k hk1 hk2
    rw [Psi_nat hp hq hpq hk2, if_neg (by omega), if_neg (by omega)]; ring
  have hF1 : HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) 1 ((q + a : ℕ) : ZMod (p * q)) = 1 := by
    unfold HeightTwo.F
    rw [sum_range_one, cyclotomic_coeff_zero ℤ (by omega), Nat.cast_zero, sub_zero,
      Psi_nat hp hq hpq (by omega), if_pos (by omega), if_neg (by omega)]; ring
  rcases le_or_gt (p * q - p + 2) Y with hvY | hvY
  · have hYg : Y < (p * q).totient * w := lt_of_lt_of_le hY (Nat.mul_le_mul_right w (by omega))
    have hLK : Y / w + 1 ≤ q - p + 2 := by
      have := (Nat.div_lt_iff_lt_mul (by omega)).2 hY; omega
    have hB : ((Y - (p * q - p + 2) : ℕ) : ZMod (p * q)) = d - a + p - 2 - q := by
      rw [Nat.cast_sub hvY, hYc, Nat.cast_add, Nat.cast_sub (by omega)]; push_cast
      linear_combination (-1 : ZMod (p * q)) * pq_zero_aux
    have hw0 : ∀ (c : ℕ) (N' : ℕ), c ≤ 1 → N' ≤ q - p + 2 →
        HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) N'
          (((Y - (p * q - p + 2) : ℕ) : ZMod (p * q)) + c) = 0 := by
      intro c N' hc hN'
      apply F_win
      intro e he
      rw [hB, show (d : ZMod (p * q)) - a + p - 2 - q + c - e
          = ((p * q + d + p + c - (2 + q + a + e) : ℕ) : ZMod (p * q)) by
        rw [Nat.cast_sub (by omega)]; push_cast
        linear_combination (-1 : ZMod (p * q)) * pq_zero_aux]
      exact hΨ0 _ (by omega) (by omega)
    rw [H.coeff_row_a' (K := 1) (v := p * q - p + 2) (R := q + a) (Y := Y) le_rfl (by omega)
      (by omega) hKR hYr hN (by rw [hZ]; ring_nf; omega) hvY hYg, G_one hp hq]
    have h0 := hw0 0 (min ((p * q).totient + 1) ((Y - (p * q - p + 2)) / w + 1)) (by omega)
      (le_trans (min_le_right _ _) (le_trans (by
        have := Nat.div_le_div_right (c := w) (Nat.sub_le Y (p * q - p + 2)); omega) hLK))
    have h1 := hw0 1 (Y / w + 1) le_rfl hLK
    rw [Nat.cast_zero, add_zero] at h0
    rw [Nat.cast_one, ← hrc] at h1
    rw [h0, h1]; simp
  · have hZ' : (w * N) % (p * q * r) = (1 + (q + a) - 1) * r + (r + Y - (p * q - p + 2)) := by
      rw [hZ, show 1 + (q + a) - 1 = q + a by omega]; omega
    rw [H.coeff_row_c (K := 1) (v := p * q - p + 2) (R := q + a) (Y := Y) le_rfl (by omega)
      (by omega) hKR hYr hN hZ' hvY, G_one hp hq, show 1 + (q + a) - 1 = q + a by omega, hF1, one_mul]
    have hB : ((r + Y - (p * q - p + 2) : ℕ) : ZMod (p * q)) = d - a + p - 1 - q := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, hYc, hrc, Nat.cast_add, Nat.cast_sub (by omega)]
      push_cast; linear_combination (-1 : ZMod (p * q)) * pq_zero_aux
    have hG : HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) 1
        ((r + Y - (p * q - p + 2) : ℕ) : ZMod (p * q)) = 0 := by
      apply F_win
      intro e he
      rw [show e = 0 by omega, hB, Nat.cast_zero, sub_zero,
        show (d : ZMod (p * q)) - a + p - 1 - q = ((p * q + d + p - (1 + q + a) : ℕ) : ZMod (p * q)) by
          rw [Nat.cast_sub (by omega)]; push_cast
          linear_combination (-1 : ZMod (p * q)) * pq_zero_aux]
      exact hΨ0 _ (by omega) (by omega)
    rw [hG, mul_zero, sub_zero]
    -- the cut is `g` or `g + 1`
    have hIc : (p * q).totient ≤ min ((p * q).totient + 1) ((r + Y - (p * q - p + 2)) / w + 1) := by
      apply le_min (by omega)
      have : ((p * q).totient - 1) * w ≤ r + Y - (p * q - p + 2) := by
        have e : ((p * q).totient - 1) * w + w = (p * q).totient * w := by
          rw [← Nat.succ_mul, Nat.succ_eq_add_one,
            Nat.sub_add_cancel (Nat.totient_pos.2 (by omega))]
        omega
      have := (Nat.le_div_iff_mul_le (by omega)).2 this
      omega
    rcases eq_or_lt_of_le (min_le_left ((p * q).totient + 1) ((r + Y - (p * q - p + 2)) / w + 1))
      with h | h
    · rw [h, F_cyclic hp hq]
    · rw [show min ((p * q).totient + 1) ((r + Y - (p * q - p + 2)) / w + 1) = (p * q).totient by omega,
        F_tot hp hq]
      have hgc : (((p * q).totient : ℕ) : ZMod (p * q)) = 1 - p - q := by
        have h := congrArg (fun x : ℕ => (x : ZMod (p * q))) hgpq
        push_cast at h
        linear_combination h + pq_zero_aux
      rw [hB, hgc, show (d : ZMod (p * q)) - a + p - 1 - q - (1 - p - q)
          = ((d + 2 * p - (2 + a) : ℕ) : ZMod (p * q)) by
        rw [Nat.cast_sub (by omega)]; push_cast; ring,
        Psi_nat hp hq hpq (by omega), if_neg (show ¬ d + 2 * p - (2 + a) < p by omega)]
      split_ifs <;> norm_num

/-- Picking one term, forward version: `Σ_{e<N} f_e [z + e = c] = [v < N] f_v`, `v = (c - z).val`. -/
lemma sum_pick_add [NeZero (p * q)] (f : ℕ → ℤ) {N : ℕ} (hN : N ≤ p * q) (z c : ZMod (p * q)) :
    ∑ e ∈ range N, f e * (if z + (e : ZMod (p * q)) = c then 1 else 0)
      = if (c - z).val < N then f (c - z).val else 0 := by
  have key : ∀ e ∈ range N, (z + (e : ZMod (p * q)) = c ↔ e = (c - z).val) := by
    intro e he
    have he' := mem_range.1 he
    constructor
    · intro h
      rw [show c - z = (e : ZMod (p * q)) by rw [← h]; ring, ZMod.val_natCast,
        Nat.mod_eq_of_lt (by omega)]
    · intro h
      rw [h, ZMod.natCast_zmod_val]; ring
  rw [sum_congr rfl fun e he => by rw [if_congr (key e he) rfl rfl]]
  simp only [mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq' (range N) (c - z).val f]
  simp only [mem_range]

/-- **`G` for `ρ = -1` through `F`**: by the antisymmetry of `ψ_pq`,
`G_{M,L}(x) = -Σ_{e<L} b_e F_M(C - x + (M - 1) + e)`, `C = q + p - 1`. -/
lemma G_negF (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (ρ : ZMod (p * q)) (hρ : ρ = -1)
    (M L : ℕ) (x : ZMod (p * q)) :
    HeightTwo.G (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) ρ M L x
      = -∑ e ∈ range L, (cyclotomic (p * q) ℤ).coeff e
          * HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) M
              (((q + p - 1 : ℕ) : ZMod (p * q)) - x + ((M - 1 : ℕ) : ZMod (p * q)) + (e : ZMod (p * q))) := by
  rw [G_swap_neg ρ hρ, ← sum_neg_distrib]
  refine sum_congr rfl fun e _ => ?_
  unfold HeightTwo.F
  rw [← mul_neg, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun d _ => ?_
  rw [Psi_antisymm hp hq hpq]
  congr 2
  ring

/-- `E_{q-1}(a) = -[a = q + 1]`. -/
lemma Ez_qm1 (hp : p.Prime) (hq : q.Prime) (hp3 : 3 ≤ p) (hpq : p < q) (hq1 : q % p = p - 1) (a : ℤ) :
    Ez p q (q - 1) a = -(if a = ((q + 1 : ℕ) : ℤ) then 1 else 0) := by
  obtain ⟨hdvd, h2p⟩ := k0_aux hp hpq hq1
  have hp0 := hp.pos
  have c1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by rw [Nat.cast_sub (by omega)]; rfl
  have hBv : Bv p q (q - 1) = 0 := by
    rw [B_lt_q hp (by omega), if_neg]
    intro h
    have := Nat.dvd_sub hdvd h
    rw [show q + 1 - (q - 1) = 2 by omega] at this
    have := Nat.le_of_dvd (by omega) this; omega
  unfold Ez
  rw [hBv]
  by_cases hw : ((q - 1 : ℕ) : ℤ) < a ∧ a ≤ ((q - 1 : ℕ) : ℤ) + p
  · rw [if_pos hw]
    rw [c1] at hw
    obtain ⟨t, ht⟩ : ∃ t : ℕ, a - p = t := ⟨(a - p).toNat, by omega⟩
    rw [ht, Bz_natCast, B_lt_q hp (by omega)]
    by_cases ha : a = ((q + 1 : ℕ) : ℤ)
    · rw [if_pos ha, if_pos]
      · ring
      · have : t = q + 1 - p := by push_cast at ha; omega
        rw [this]; exact Nat.dvd_sub hdvd (dvd_refl p)
    · rw [if_neg ha, if_neg]
      · ring
      intro hpt
      have h1 : p ∣ t - (q + 1 - p) := Nat.dvd_sub hpt (Nat.dvd_sub hdvd (dvd_refl p))
      have h3 : t - (q + 1 - p) < p := by push_cast at ha; omega
      have h4 := Nat.eq_zero_of_dvd_of_lt h1 h3
      have h5 : t ≠ q - p := by
        intro h; rw [h] at hpt
        have h2 : p ∣ q := by
          have := Nat.dvd_add hpt (dvd_refl p); rwa [Nat.sub_add_cancel hpq.le] at this
        have := (Nat.prime_dvd_prime_iff_eq hp hq).1 h2; omega
      apply ha; push_cast; omega
  · rw [if_neg hw, if_neg]
    · ring
    intro ha; apply hw; rw [ha, c1]; push_cast; omega

/-- **`F_q` in closed form**: unit masses `+1` at `q`, `q + 1` and `-1` at `2q + 1`, `0`. -/
lemma F_q_eq (hp : p.Prime) (hq : q.Prime) (hp3 : 3 ≤ p) (hpq : p < q) (hq1 : q % p = p - 1)
    (x : ZMod (p * q)) :
    HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) q x
      = (if x = ((q : ℕ) : ZMod (p * q)) then 1 else 0)
        + (if x = ((q + 1 : ℕ) : ZMod (p * q)) then 1 else 0)
        - (if x = ((2 * q + 1 : ℕ) : ZMod (p * q)) then 1 else 0)
        - (if x = ((0 : ℕ) : ZMod (p * q)) then 1 else 0) := by
  have : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have hpq5 : 3 * q ≤ p * q := Nat.mul_le_mul_right q hp3
  obtain ⟨-, h2p⟩ := k0_aux hp hpq hq1
  obtain ⟨y, rfl⟩ : ∃ y : ℕ, ((y : ℕ) : ZMod (p * q)) = x := ⟨x.val, ZMod.natCast_zmod_val x⟩
  wlog hy : y < p * q generalizing y
  · have := this (y % (p * q)) (Nat.mod_lt _ (by omega))
    rwa [ZMod.natCast_mod] at this
  have h := F_eq_Tz hp hq hpq (L := q - 1) (y := y) (by omega) hy
  rw [show q - 1 + 1 = q by omega] at h
  rw [h]
  unfold Tz
  rw [Nat.div_eq_of_lt (show q - 1 < q by omega), zero_add, one_mul, Ez_qm1 hp hq hp3 hpq hq1,
    Ez_qm1 hp hq hp3 hpq hq1]
  simp only [cast_inj_lt (p := p) (q := q) hy (show q < p * q by omega),
    cast_inj_lt (p := p) (q := q) hy (show q + 1 < p * q by omega),
    cast_inj_lt (p := p) (q := q) hy (show 2 * q + 1 < p * q by omega),
    cast_inj_lt (p := p) (q := q) hy (show 0 < p * q by omega)]
  have e1 : ((y : ℤ) = ((q : ℕ) : ℤ)) ↔ y = q := by constructor <;> intro h <;> omega
  have e2 : ((y : ℤ) - (q : ℤ) = ((q + 1 : ℕ) : ℤ)) ↔ y = 2 * q + 1 := by
    constructor <;> intro h <;> push_cast at h ⊢ <;> omega
  have e3 : ((y : ℤ) = ((q + 1 : ℕ) : ℤ)) ↔ y = q + 1 := by
    constructor <;> intro h <;> push_cast at h ⊢ <;> omega
  have e4 : ((y : ℤ) = 0) ↔ y = 0 := by constructor <;> intro h <;> omega
  rw [if_congr e1 rfl rfl, if_congr e2 rfl rfl, if_congr e3 rfl rfl, if_congr e4 rfl rfl]
  ring

lemma dvd_small_iff (hp0 : 0 < p) {k : ℕ} (hk : k < 2 * p) : p ∣ k ↔ k = 0 ∨ k = p := by
  constructor
  · rintro ⟨c, rfl⟩
    have : c < 2 := by
      by_contra h; push_neg at h
      have := Nat.mul_le_mul_left p h; omega
    interval_cases c <;> simp
  · rintro (h | h) <;> simp [h]

/-- Membership in `pℕ + qℕ` below `3q`. -/
lemma Bv_lt_3q (hp3 : 3 ≤ p) {t : ℕ} (ht : t < 3 * q) :
    Bv p q t = 1 ↔ p ∣ t ∨ (q ≤ t ∧ p ∣ t - q) ∨ (2 * q ≤ t ∧ p ∣ t - 2 * q) := by
  rw [Bv_eq_one_iff]
  constructor
  · rintro ⟨j, hj, hjt, hd⟩
    have : j < 3 := by
      by_contra h; push_neg at h
      have := Nat.mul_le_mul_right q h; omega
    interval_cases j
    · left; simpa using hd
    · right; left; exact ⟨by simpa using hjt, by simpa using hd⟩
    · right; right; exact ⟨hjt, hd⟩
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨0, by omega, by simp, by simpa using h⟩
    · exact ⟨1, by omega, by simpa using h1, by simpa using h2⟩
    · exact ⟨2, by omega, h1, h2⟩

lemma Bv_eq_ite {t : ℕ} {P : Prop} [Decidable P] (h : Bv p q t = 1 ↔ P) :
    Bv p q t = if P then 1 else 0 := by
  rcases Bv_cases (p := p) (q := q) t with h0 | h1
  · rw [if_neg (fun hP => by have := h.2 hP; omega), h0]
  · rw [if_pos (h.1 h1), h1]

/-- `B(q + u) = [u ∈ {0, 1, p, p + 1}]` for `u ≤ p + 2`, `q ≡ -1 (mod p)`. -/
lemma Bv_q_add (hp : p.Prime) (hp5 : 5 ≤ p) (hpq : p < q) (hq1 : q % p = p - 1) {u : ℕ}
    (hu : u ≤ p + 2) : Bv p q (q + u) = if u ≤ 1 ∨ u = p ∨ u = p + 1 then 1 else 0 := by
  obtain ⟨hdvd, h2p⟩ := k0_aux hp hpq hq1
  apply Bv_eq_ite
  rw [Bv_lt_3q (t := q + u) (by omega) (by omega)]
  have e1 : p ∣ q + u ↔ u = 1 ∨ u = p + 1 := by
    rcases Nat.eq_zero_or_pos u with h0 | h0
    · subst h0; simp only [add_zero]
      constructor
      · intro h; have := Nat.dvd_sub hdvd h; rw [show q + 1 - q = 1 by omega] at this
        exact absurd (Nat.le_of_dvd one_pos this) (by omega)
      · omega
    · rw [show q + u = (q + 1) + (u - 1) by omega, Nat.dvd_add_right hdvd,
        dvd_small_iff (k := u - 1) hp.pos (by omega)]; omega
  have e2 : p ∣ q + u - q ↔ u = 0 ∨ u = p := by
    rw [show q + u - q = u by omega, dvd_small_iff (k := u) hp.pos (by omega)]
  rw [e1, e2]
  constructor
  · rintro (h | ⟨-, h⟩ | ⟨h, -⟩) <;> omega
  · intro h
    rcases h with h | h | h
    · rcases Nat.lt_or_ge u 1 with h' | h'
      · right; left; exact ⟨by omega, by omega⟩
      · left; omega
    · right; left; exact ⟨by omega, by omega⟩
    · left; omega

/-- `B(q + K₀ + h) = [h = 1]` for `1 ≤ h ≤ p - 2`. -/
lemma Bv_qK0_add (hp : p.Prime) (hp5 : 5 ≤ p) (hpq : p < q) (hq1 : q % p = p - 1) {h : ℕ}
    (h1 : 1 ≤ h) (hh : h + 2 ≤ p) :
    Bv p q (q + (q - p + 1) + h) = if h = 1 then 1 else 0 := by
  obtain ⟨hdvd, h2p⟩ := k0_aux hp hpq hq1
  have hK : p ∣ q - p + 1 := by
    have := Nat.dvd_sub hdvd (dvd_refl p); rwa [show q + 1 - p = q - p + 1 by omega] at this
  apply Bv_eq_ite
  rw [Bv_lt_3q (t := q + (q - p + 1) + h) (by omega) (by omega)]
  have e1 : p ∣ q + (q - p + 1) + h ↔ h = 1 := by
    rw [show q + (q - p + 1) + h = (q + 1) + ((q - p + 1) + (h - 1)) by omega,
      Nat.dvd_add_right hdvd, Nat.dvd_add_right hK, dvd_small_iff (k := h - 1) hp.pos (by omega)]; omega
  have e2 : p ∣ q + (q - p + 1) + h - q ↔ False := by
    rw [show q + (q - p + 1) + h - q = (q - p + 1) + h by omega, Nat.dvd_add_right hK,
      dvd_small_iff (k := h) hp.pos (by omega), iff_false]; omega
  rw [e1, e2]
  constructor
  · rintro (h | ⟨-, h⟩ | ⟨h, -⟩) <;> first | exact h | exact h.elim | omega
  · intro h; left; exact h

/-- `B(2q + u) = [u ≤ 2]` for `u ≤ 3`. -/
lemma Bv_2q_add (hp : p.Prime) (hp5 : 5 ≤ p) (hpq : p < q) (hq1 : q % p = p - 1) {u : ℕ}
    (hu : u ≤ 3) : Bv p q (2 * q + u) = if u ≤ 2 then 1 else 0 := by
  obtain ⟨hdvd, h2p⟩ := k0_aux hp hpq hq1
  apply Bv_eq_ite
  rw [Bv_lt_3q (t := 2 * q + u) (by omega) (by omega)]
  interval_cases u
  · simp
  · simp only [show 2 * q + 1 - q = q + 1 by omega]; simp [hdvd]; omega
  · simp only [show 2 * q + 2 = 2 * (q + 1) by ring]; simp [Dvd.dvd.mul_left hdvd]
  · simp only [show ¬ (3 : ℕ) ≤ 2 by norm_num, iff_false]
    rintro (h | ⟨-, h⟩ | ⟨-, h⟩)
    · rw [show 2 * q + 3 = 2 * (q + 1) + 1 by ring, Nat.dvd_add_right (Dvd.dvd.mul_left hdvd 2)] at h
      exact absurd (Nat.le_of_dvd one_pos h) (by omega)
    · rw [show 2 * q + 3 - q = (q + 1) + 2 by omega, Nat.dvd_add_right hdvd] at h
      exact absurd (Nat.le_of_dvd (by omega) h) (by omega)
    · rw [show 2 * q + 3 - 2 * q = 3 by omega] at h
      exact absurd (Nat.le_of_dvd (by omega) h) (by omega)

section BinaryEntries

variable (hp : p.Prime) (hq : q.Prime) (hp5 : 5 ≤ p) (hpq : p < q) (hq1 : q % p = p - 1)
include hp hq hp5 hpq hq1

/-- `b_j = [j = p] - [j = 1 ∨ j = p + 1]` for `1 ≤ j ≤ p + 2`. -/
lemma b_small {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ p + 2) :
    (cyclotomic (p * q) ℤ).coeff j = (if j = p then 1 else 0) - (if j = 1 ∨ j = p + 1 then 1 else 0) := by
  obtain ⟨-, h2p⟩ := k0_aux hp hpq hq1
  rw [coeff_lt_q hp hq hpq hj1 (by omega)]
  congr 1
  · exact if_congr (by rw [dvd_small_iff (k := j) hp.pos (by omega)]; omega) rfl rfl
  · exact if_congr (by rw [dvd_small_iff (k := j - 1) hp.pos (by omega)]; omega) rfl rfl

lemma b_q_add {u : ℕ} (hu1 : 1 ≤ u) (hu : u ≤ p + 2) :
    (cyclotomic (p * q) ℤ).coeff (q + u)
      = (if u ≤ 1 ∨ u = p ∨ u = p + 1 then 1 else 0)
        - (if u - 1 ≤ 1 ∨ u - 1 = p ∨ u - 1 = p + 1 then 1 else 0) := by
  obtain ⟨-, h2p⟩ := k0_aux hp hpq hq1
  have hpq5 : 5 * q ≤ p * q := Nat.mul_le_mul_right q hp5
  rw [coeff_pq_B hp hq hpq.ne (by omega), if_pos (by omega), Bv_q_add hp hp5 hpq hq1 hu,
    show q + u - 1 = q + (u - 1) by omega, Bv_q_add hp hp5 hpq hq1 (by omega)]

lemma b_qK0_add {h : ℕ} (h2 : 2 ≤ h) (hh : h + 2 ≤ p) :
    (cyclotomic (p * q) ℤ).coeff (q + (q - p + 1) + h) = -(if h = 2 then 1 else 0) := by
  obtain ⟨-, h2p⟩ := k0_aux hp hpq hq1
  have hpq5 : 5 * q ≤ p * q := Nat.mul_le_mul_right q hp5
  rw [coeff_pq_B hp hq hpq.ne (by omega), if_pos (by omega), Bv_qK0_add hp hp5 hpq hq1 (by omega) hh,
    show q + (q - p + 1) + h - 1 = q + (q - p + 1) + (h - 1) by omega,
    Bv_qK0_add hp hp5 hpq hq1 (by omega) (by omega), if_neg (by omega)]
  split_ifs <;> omega

lemma b_two_q : (cyclotomic (p * q) ℤ).coeff (2 * q) = 1 := by
  obtain ⟨-, h2p⟩ := k0_aux hp hpq hq1
  have hpq5 : 5 * q ≤ p * q := Nat.mul_le_mul_right q hp5
  have h := Bv_2q_add hp hp5 hpq hq1 (u := 0) (by omega)
  rw [add_zero, if_pos (by omega)] at h
  rw [coeff_pq_B hp hq hpq.ne (by omega), if_pos (by omega), h,
    show 2 * q - 1 = q + (q - p + 1) + (p - 2) by omega,
    Bv_qK0_add hp hp5 hpq hq1 (by omega) (by omega), if_neg (by omega)]; ring

lemma b_two_q_three : (cyclotomic (p * q) ℤ).coeff (2 * q + 3) = -1 := by
  obtain ⟨-, h2p⟩ := k0_aux hp hpq hq1
  have hpq5 : 5 * q ≤ p * q := Nat.mul_le_mul_right q hp5
  rw [coeff_pq_B hp hq hpq.ne (by omega), if_pos (by omega), Bv_2q_add hp hp5 hpq hq1 le_rfl,
    show 2 * q + 3 - 1 = 2 * q + 2 by omega, Bv_2q_add hp hp5 hpq hq1 (by omega),
    if_neg (by omega), if_pos (by omega)]; ring

end BinaryEntries

/-- `F_I(2q + 2) ≥ 0` (step-one proof, the exception `a = 0`, `h = 2`). -/
lemma F_two_q_two (hp : p.Prime) (hq : q.Prime) (hp5 : 5 ≤ p) (hpq : p < q) (hq1 : q % p = p - 1)
    {I : ℕ} (hI1 : 1 ≤ I) (hIg : I ≤ (p * q).totient + 1) :
    0 ≤ HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) I ((2 * q + 2 : ℕ) : ZMod (p * q)) := by
  obtain ⟨hdvd, h2p⟩ := k0_aux hp hpq hq1
  have hgpq := totient_add_pq hp hq hpq
  have hpq5 : 5 * q ≤ p * q := Nat.mul_le_mul_right q hp5
  rcases eq_or_lt_of_le hIg with h | h
  · rw [h, F_cyclic hp hq]
  rw [F_eq_Tz' hp hq hpq hI1 (by omega) (by omega)]
  have hm : ((I - 1) / q + 1) * q ≠ 2 * q + 2 := by
    intro he
    have h1 : q ∣ 2 * q + 2 := he ▸ dvd_mul_left q _
    have h2 : q ∣ 2 := by
      have := Nat.dvd_sub h1 (dvd_mul_left q 2); rwa [show 2 * q + 2 - 2 * q = 2 by omega] at this
    have := Nat.le_of_dvd (by omega) h2; omega
  have hB1 : Bz p q (((q + 2 : ℕ) : ℤ) - p) = 0 := by
    rw [show ((q + 2 : ℕ) : ℤ) - p = ((q + 2 - p : ℕ) : ℤ) by push_cast [Nat.cast_sub (show p ≤ q + 2 by omega)]; ring,
      Bz_natCast, B_lt_q hp (by omega), if_neg]
    intro hd
    have h1 : p ∣ q + 2 := by
      have := Nat.dvd_add hd (dvd_refl p); rwa [Nat.sub_add_cancel (by omega)] at this
    have h2 : p ∣ 1 := by
      have := Nat.dvd_sub h1 hdvd; rwa [show q + 2 - (q + 1) = 1 by omega] at this
    exact hp.one_lt.ne' (Nat.dvd_one.1 h2)
  have hB2 : Bz p q (((2 * q + 2 : ℕ) : ℤ) - p) = 1 := by
    rw [show ((2 * q + 2 : ℕ) : ℤ) - p = ((2 * q + 2 - p : ℕ) : ℤ) by
        push_cast [Nat.cast_sub (show p ≤ 2 * q + 2 by omega)]; ring, Bz_natCast]
    apply Bv_one (j := 0) hp.pos (by simp)
    simp only [zero_mul, Nat.sub_zero]
    exact Nat.dvd_sub (show p ∣ 2 * q + 2 by rw [show 2 * q + 2 = 2 * (q + 1) by ring]; exact Dvd.dvd.mul_left hdvd 2)
      (dvd_refl p)
  unfold Tz Ez
  rw [if_neg (show ¬ ((2 * q + 2 : ℕ) : ℤ) = 0 by omega),
    if_neg (show ¬ ((2 * q + 2 : ℕ) : ℤ) = (((I - 1) / q + 1) * q : ℕ) by
      intro h; exact hm (by exact_mod_cast h.symm)),
    show ((2 * q + 2 : ℕ) : ℤ) - q = ((q + 2 : ℕ) : ℤ) by push_cast; ring, hB1, hB2]
  have := Bv_nonneg (p := p) (q := q) (I - 1)
  have := Bv_le_one (p := p) (q := q) (I - 1)
  split_ifs <;> linarith

/-- `F_I(q + p + 2) ≤ 0` for `I ≥ p + 3` (step-one proof, the exception `p = 5`, `h = 4`). -/
lemma F_q_p_two (hp : p.Prime) (hq : q.Prime) (hp5 : 5 ≤ p) (hpq : p < q) (hq1 : q % p = p - 1)
    {I : ℕ} (hI : p + 3 ≤ I) (hIg : I ≤ (p * q).totient + 1) :
    HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) I ((q + p + 2 : ℕ) : ZMod (p * q)) ≤ 0 := by
  obtain ⟨hdvd, h2p⟩ := k0_aux hp hpq hq1
  have hgpq := totient_add_pq hp hq hpq
  have hpq5 : 5 * q ≤ p * q := Nat.mul_le_mul_right q hp5
  rcases eq_or_lt_of_le hIg with h | h
  · rw [h, F_cyclic hp hq]
  rw [F_eq_Tz' hp hq hpq (by omega) (by omega) (by omega)]
  have hm : ((I - 1) / q + 1) * q ≠ q + p + 2 := by
    intro he
    have h1 : q ∣ q + p + 2 := he ▸ dvd_mul_left q _
    have h2 : q ∣ p + 2 := by
      have := Nat.dvd_sub h1 (dvd_refl q); rwa [show q + p + 2 - q = p + 2 by omega] at this
    have := Nat.le_of_dvd (by omega) h2; omega
  have hB : Bz p q (((q + p + 2 : ℕ) : ℤ) - p) = 0 := by
    rw [show ((q + p + 2 : ℕ) : ℤ) - p = ((q + 2 : ℕ) : ℤ) by push_cast; ring, Bz_natCast,
      Bv_q_add hp hp5 hpq hq1 (by omega), if_neg (by omega)]
  unfold Tz Ez
  rw [if_neg (show ¬ ((q + p + 2 : ℕ) : ℤ) = 0 by omega),
    if_neg (show ¬ ((q + p + 2 : ℕ) : ℤ) = (((I - 1) / q + 1) * q : ℕ) by
      intro h; exact hm (by exact_mod_cast h.symm)), hB,
    if_neg (show ¬ (((I - 1 : ℕ) : ℤ) < ((q + p + 2 : ℕ) : ℤ) - q ∧ _) by push_cast; omega)]
  have := Bv_nonneg (p := p) (q := q) (I - 1)
  split_ifs <;> linarith

set_option maxHeartbeats 2000000 in
/-- **The `ε = -1` band, the case analysis on `h = d + a`** (step-one proof, "We show `X < pr`",
table of binary entries). With `P₀ = B(K₀+h) + B(q+h) - B(2q-p+1+h) - B(h)` and
`P₁ = B(h-1) + B(h) - B(q+h)`, `B(j) = [j < L] b_j`, the two row values
`Q₀ = -[a = 0] F_{I₀}(2q + h) + P₀` and `Q₁ = -[a = 1] F_{I₁}(q + p - 2 + h) + P₁` are never
`Q₀ > 0` and `Q₁ < 0` together. -/
lemma band_neg_comb (hp : p.Prime) (hq : q.Prime) (hp5 : 5 ≤ p) (hpq : p < q) (hq1 : q % p = p - 1)
    {a d L I0 I1 : ℕ} (ha : a < p) (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (hL1 : 1 ≤ L)
    (hLg : L ≤ (p * q).totient) (hI0 : 1 ≤ I0) (hI0g : I0 ≤ (p * q).totient + 1)
    (hI1 : L ≤ I1 + 1) (hI1g : I1 ≤ (p * q).totient + 1)
    (h0 : 0 < -(if a = 0 then (1 : ℤ) else 0)
        * HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) I0 ((2 * q + (d + a) : ℕ) : ZMod (p * q))
      + ((if q - p + 1 + (d + a) < L then (cyclotomic (p * q) ℤ).coeff (q - p + 1 + (d + a)) else 0)
        + (if q + (d + a) < L then (cyclotomic (p * q) ℤ).coeff (q + (d + a)) else 0)
        - (if 2 * q - p + 1 + (d + a) < L then (cyclotomic (p * q) ℤ).coeff (2 * q - p + 1 + (d + a)) else 0)
        - (if d + a < L then (cyclotomic (p * q) ℤ).coeff (d + a) else 0)))
    (h1 : -(if a = 1 then (1 : ℤ) else 0)
        * HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) I1 ((q + p - 2 + (d + a) : ℕ) : ZMod (p * q))
      + ((if d + a - 1 < L then (cyclotomic (p * q) ℤ).coeff (d + a - 1) else 0)
        + (if d + a < L then (cyclotomic (p * q) ℤ).coeff (d + a) else 0)
        - (if q + (d + a) < L then (cyclotomic (p * q) ℤ).coeff (q + (d + a)) else 0)) < 0) : False := by
  obtain ⟨hdvd, h2p⟩ := k0_aux hp hpq hq1
  have hgpq := totient_add_pq hp hq hpq
  have hpq5 : 5 * q ≤ p * q := Nat.mul_le_mul_right q hp5
  have hb0 : (cyclotomic (p * q) ℤ).coeff 0 = 1 := cyclotomic_coeff_zero ℤ (by omega)
  generalize hh : d + a = h at h0 h1
  by_cases hA : h = 2 ∨ h = p + 2
  · -- `Q₀ ≤ 0`
    have hF : 0 ≤ (if a = 0 then (1 : ℤ) else 0)
        * HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) I0 ((2 * q + h : ℕ) : ZMod (p * q)) := by
      by_cases ha0 : a = 0
      · rw [if_pos ha0, one_mul, show h = 2 by omega]; exact F_two_q_two hp hq hp5 hpq hq1 hI0 hI0g
      · rw [if_neg ha0, zero_mul]
    rcases hA with hA | hA
    · rw [hA] at h0 hF
      rw [coeff_K0_add hp hq hpq hq1 (by omega), b_small hp hq hp5 hpq hq1 (by omega) (by omega),
        b_q_add hp hq hp5 hpq hq1 (by omega) (by omega),
        show 2 * q - p + 1 + 2 = q + (q - p + 1) + 2 by omega,
        b_qK0_add hp hq hp5 hpq hq1 le_rfl (by omega)] at h0
      split_ifs at h0 hF <;> omega
    · rw [hA, if_neg (show ¬ a = 0 by omega), neg_zero, zero_mul, zero_add] at h0
      clear hF
      rw [show q - p + 1 + (p + 2) = q + 3 by omega, b_q_add hp hq hp5 hpq hq1 (by omega) (by omega),
        b_q_add hp hq hp5 hpq hq1 (by omega) (by omega),
        show 2 * q - p + 1 + (p + 2) = 2 * q + 3 by omega, b_two_q_three hp hq hp5 hpq hq1,
        b_small hp hq hp5 hpq hq1 (by omega) (by omega)] at h0
      split_ifs at h0 <;> omega
  by_cases hB : a = 1 ∧ (h = 3 ∨ h = 4)
  · obtain ⟨ha1, hB⟩ := hB
    rw [if_neg (by omega), neg_zero, zero_mul, zero_add] at h0
    by_cases hhp : h + 2 ≤ p
    · rw [coeff_K0_add hp hq hpq hq1 (by omega), b_small hp hq hp5 hpq hq1 (by omega) (by omega),
        b_q_add hp hq hp5 hpq hq1 (by omega) (by omega),
        show 2 * q - p + 1 + h = q + (q - p + 1) + h by omega,
        b_qK0_add hp hq hp5 hpq hq1 (by omega) hhp] at h0
      split_ifs at h0 <;> omega
    · have hp5' : p = 5 := by omega
      have hh4 : h = 4 := by omega
      by_cases hLq : L ≤ q
      · rw [hh4, show q - p + 1 + 4 = q by omega, show 2 * q - p + 1 + 4 = 2 * q by omega,
          if_neg (show ¬ q < L by omega), if_neg (show ¬ 2 * q < L by omega),
          if_neg (show ¬ q + 4 < L by omega), b_small hp hq hp5 hpq hq1 (by omega) (by omega)] at h0
        split_ifs at h0 <;> omega
      · have hF := F_q_p_two hp hq hp5 hpq hq1 (I := I1) (by omega) hI1g
        rw [hh4, if_pos ha1, show q + p - 2 + 4 = q + p + 2 by omega,
          b_small hp hq hp5 hpq hq1 (by omega) (by omega),
          b_small hp hq hp5 hpq hq1 (by omega) (by omega),
          b_q_add hp hq hp5 hpq hq1 (by omega) (by omega)] at h1
        split_ifs at h1 <;> omega
  · -- `Q₁ ≥ 0`
    rw [if_neg (by omega), neg_zero, zero_mul, zero_add] at h1
    rcases Nat.lt_or_ge h 3 with hh3 | hh3
    · have hh1 : h = 1 := by omega
      rw [hh1, show 1 - 1 = 0 by omega, hb0, b_small hp hq hp5 hpq hq1 le_rfl (by omega),
        b_q_add hp hq hp5 hpq hq1 le_rfl (by omega)] at h1
      split_ifs at h1 <;> omega
    · rw [b_small hp hq hp5 hpq hq1 (by omega) (by omega),
        b_small hp hq hp5 hpq hq1 (by omega) (by omega),
        b_q_add hp hq hp5 hpq hq1 (by omega) (by omega)] at h1
      split_ifs at h1 <;> omega

/-- **`G_{K₀,L}` for `ρ = -1`**: four picked binary entries, `z = C - x + K₀ - 1`. -/
lemma G_K0_neg (hp : p.Prime) (hq : q.Prime) (hp3 : 3 ≤ p) (hpq : p < q) (hq1 : q % p = p - 1)
    (ρ : ZMod (p * q)) (hρ : ρ = -1) {L : ℕ} (hL : L ≤ p * q) (x z : ZMod (p * q))
    (hz : z = ((q + p - 1 : ℕ) : ZMod (p * q)) - x + ((q - p + 1 - 1 : ℕ) : ZMod (p * q))) :
    HeightTwo.G (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) ρ (q - p + 1) L x
      = -((if (((q - p + 1 : ℕ) : ZMod (p * q)) - z).val < L
            then (cyclotomic (p * q) ℤ).coeff (((q - p + 1 : ℕ) : ZMod (p * q)) - z).val else 0)
        + (if (((q : ℕ) : ZMod (p * q)) - z).val < L
            then (cyclotomic (p * q) ℤ).coeff (((q : ℕ) : ZMod (p * q)) - z).val else 0)
        - (if (((2 * q - p + 1 : ℕ) : ZMod (p * q)) - z).val < L
            then (cyclotomic (p * q) ℤ).coeff (((2 * q - p + 1 : ℕ) : ZMod (p * q)) - z).val else 0)
        - (if (((0 : ℕ) : ZMod (p * q)) - z).val < L
            then (cyclotomic (p * q) ℤ).coeff (((0 : ℕ) : ZMod (p * q)) - z).val else 0)) := by
  have : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
  rw [G_negF hp hq hpq ρ hρ, ← hz]
  simp only [F_K0_eq hp hq hp3 hpq hq1, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib,
    sum_pick_add _ hL]

/-- **`G_{q,L}` for `ρ = -1`**: four picked binary entries, `z = C - x + q - 1`. -/
lemma G_q_neg (hp : p.Prime) (hq : q.Prime) (hp3 : 3 ≤ p) (hpq : p < q) (hq1 : q % p = p - 1)
    (ρ : ZMod (p * q)) (hρ : ρ = -1) {L : ℕ} (hL : L ≤ p * q) (x z : ZMod (p * q))
    (hz : z = ((q + p - 1 : ℕ) : ZMod (p * q)) - x + ((q - 1 : ℕ) : ZMod (p * q))) :
    HeightTwo.G (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) ρ q L x
      = -((if (((q : ℕ) : ZMod (p * q)) - z).val < L
            then (cyclotomic (p * q) ℤ).coeff (((q : ℕ) : ZMod (p * q)) - z).val else 0)
        + (if (((q + 1 : ℕ) : ZMod (p * q)) - z).val < L
            then (cyclotomic (p * q) ℤ).coeff (((q + 1 : ℕ) : ZMod (p * q)) - z).val else 0)
        - (if (((2 * q + 1 : ℕ) : ZMod (p * q)) - z).val < L
            then (cyclotomic (p * q) ℤ).coeff (((2 * q + 1 : ℕ) : ZMod (p * q)) - z).val else 0)
        - (if (((0 : ℕ) : ZMod (p * q)) - z).val < L
            then (cyclotomic (p * q) ℤ).coeff (((0 : ℕ) : ZMod (p * q)) - z).val else 0)) := by
  have : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
  rw [G_negF hp hq hpq ρ hρ, ← hz]
  simp only [F_q_eq hp hq hp3 hpq hq1, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib,
    sum_pick_add _ hL]

/-- **Row `k₀` on the band `R = q + a`, `ε = -1`, regime `v₀ ≤ Y < g w`**: the value
`-[a = 0] F_{I₀}(2q + h) + P₀`, `h = d + a`, `L = ⌊Y/w⌋ + 1`. -/
theorem Base.k0_neg_a (H : Base p q r t w) (hp5 : 5 ≤ p) (hq1 : q % p = p - 1)
    (hr1 : r % (p * q) = p * q - 1) {a Y N d : ℕ} (ha : a < p) (hYr : Y < r)
    (hN : N / t = (q - p + 1) * r - (p * q - q) - 1)
    (hZ : (w * N) % (p * q * r) = (q - p + 1) * r - (p * q - q) + ((q + a) * r + Y))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (hd : (((q + a) * r + Y : ℕ) : ZMod (p * q)) = d)
    (hvY : p * q - q ≤ Y) (hYg : Y < (p * q).totient * w) :
    (cyclotomic (p * q * r * t) ℤ).coeff N
      = -(if a = 0 then (1 : ℤ) else 0) * HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q))
            (min ((p * q).totient + 1) ((Y - (p * q - q)) / w + 1)) ((2 * q + (d + a) : ℕ) : ZMod (p * q))
        + ((if q - p + 1 + (d + a) < Y / w + 1 then (cyclotomic (p * q) ℤ).coeff (q - p + 1 + (d + a)) else 0)
          + (if q + (d + a) < Y / w + 1 then (cyclotomic (p * q) ℤ).coeff (q + (d + a)) else 0)
          - (if 2 * q - p + 1 + (d + a) < Y / w + 1 then (cyclotomic (p * q) ℤ).coeff (2 * q - p + 1 + (d + a)) else 0)
          - (if d + a < Y / w + 1 then (cyclotomic (p * q) ℤ).coeff (d + a) else 0)) := by
  have hp := H.hp; have hq := H.hq; have hr := H.hr; have hgw := H.hgw; have hw := H.hw
  have hpq := H.hpq; have hqr := H.hqr; have hnw := H.n_lt_w; have hp3 := H.hp3
  have : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have hpq5 : 5 * q ≤ p * q := Nat.mul_le_mul_right q hp5
  have hgpq := totient_add_pq hp hq hpq
  obtain ⟨-, h2p⟩ := k0_aux hp hpq hq1
  have hrc : (r : ZMod (p * q)) = -1 := by
    rw [← ZMod.natCast_mod, hr1, Nat.cast_sub (by omega), ZMod.natCast_self]; ring
  have hB : ((Y - (p * q - q) : ℕ) : ZMod (p * q)) = ((2 * q + (d + a) : ℕ) : ZMod (p * q)) := by
    push_cast [Nat.cast_sub hvY, Nat.cast_sub (show q ≤ p * q by omega)] at hd ⊢
    rw [hrc] at hd
    linear_combination hd - pq_zero_aux
  have hKR : (q - p + 1 + (q + a) + 1) * r ≤ p * q * r := Nat.mul_le_mul_right r (by omega)
  have eKR : (q - p + 1 + (q + a)) * r = (q - p + 1) * r + (q + a) * r := by ring
  have h3r : 3 * r ≤ (q - p + 1) * r := Nat.mul_le_mul_right r (by omega)
  have hLg : Y / w + 1 ≤ p * q := by
    have := (Nat.div_lt_iff_lt_mul (by omega)).2 hYg; omega
  rw [H.coeff_row_a' (K := q - p + 1) (v := p * q - q) (R := q + a) (Y := Y) (by omega) (by omega)
      (by omega) hKR hYr hN (by rw [hZ, eKR]; omega) hvY hYg, F_K0_q hp hq hp3 hpq hq1 ha, hB,
      show ((q - p + 1 + (q + a) : ℕ) : ZMod (p * q)) - ((q - p + 1 : ℕ) : ZMod (p * q))
        = ((q + a : ℕ) : ZMod (p * q)) by push_cast; ring,
      Psi_nat hp hq hpq (show q + a < p * q by omega), if_pos (show q ≤ q + a ∧ q + a < q + p by omega),
      if_neg (show ¬ q + a < p by omega), G_K0_neg hp hq hp3 hpq hq1 _ hrc hLg _ _ rfl]
  have hz : ((q + p - 1 : ℕ) : ZMod (p * q)) - (((2 * q + (d + a) : ℕ) : ZMod (p * q)) + (r : ZMod (p * q)))
      + ((q - p + 1 - 1 : ℕ) : ZMod (p * q)) = -((d + a : ℕ) : ZMod (p * q)) := by
    rw [hrc, show q - p + 1 - 1 = q - p by omega]
    push_cast [Nat.cast_sub (show 1 ≤ q + p by omega), Nat.cast_sub hpq.le]; ring
  rw [hz]
  have e : ∀ c : ℕ, c + (d + a) < p * q →
      (((c : ℕ) : ZMod (p * q)) - -((d + a : ℕ) : ZMod (p * q))).val = c + (d + a) := by
    intro c hc
    rw [show ((c : ℕ) : ZMod (p * q)) - -((d + a : ℕ) : ZMod (p * q)) = ((c + (d + a) : ℕ) : ZMod (p * q))
      by push_cast; ring, val_cast_lt hc]
  rw [e _ (by omega), e _ (by omega), e _ (by omega), e _ (by omega), zero_add]
  ring

/-- **Row `k₁ = q r - (pq - p + 2)` on the band `R = q + a`, `ε = -1`, regime `v₁ ≤ Y < g w`**:
the value `-[a = 1] F_{I₁}(q + p - 2 + h) + P₁`. -/
theorem Base.k1_neg_a (H : Base p q r t w) (hp5 : 5 ≤ p) (hq1 : q % p = p - 1)
    (hr1 : r % (p * q) = p * q - 1) {a Y N d : ℕ} (ha : a < p) (hYr : Y < r)
    (hN : N / t = q * r - (p * q - p + 2) - 1)
    (hZ : (w * N) % (p * q * r) = q * r - (p * q - p + 2) + ((q + a) * r + Y))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (hd : (((q + a) * r + Y : ℕ) : ZMod (p * q)) = d)
    (hvY : p * q - p + 2 ≤ Y) (hYg : Y < (p * q).totient * w) :
    (cyclotomic (p * q * r * t) ℤ).coeff N
      = -(if a = 1 then (1 : ℤ) else 0) * HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q))
            (min ((p * q).totient + 1) ((Y - (p * q - p + 2)) / w + 1))
            ((q + p - 2 + (d + a) : ℕ) : ZMod (p * q))
        + ((if d + a - 1 < Y / w + 1 then (cyclotomic (p * q) ℤ).coeff (d + a - 1) else 0)
          + (if d + a < Y / w + 1 then (cyclotomic (p * q) ℤ).coeff (d + a) else 0)
          - (if q + (d + a) < Y / w + 1 then (cyclotomic (p * q) ℤ).coeff (q + (d + a)) else 0)) := by
  have hp := H.hp; have hq := H.hq; have hr := H.hr; have hgw := H.hgw; have hw := H.hw
  have hpq := H.hpq; have hqr := H.hqr; have hnw := H.n_lt_w; have hp3 := H.hp3
  have : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have hpq5 : 5 * q ≤ p * q := Nat.mul_le_mul_right q hp5
  have hgpq := totient_add_pq hp hq hpq
  obtain ⟨-, h2p⟩ := k0_aux hp hpq hq1
  have hrc : (r : ZMod (p * q)) = -1 := by
    rw [← ZMod.natCast_mod, hr1, Nat.cast_sub (by omega), ZMod.natCast_self]; ring
  have hB : ((Y - (p * q - p + 2) : ℕ) : ZMod (p * q)) = ((q + p - 2 + (d + a) : ℕ) : ZMod (p * q)) := by
    push_cast [Nat.cast_sub hvY, Nat.cast_sub (show p ≤ p * q by nlinarith),
      Nat.cast_sub (show 2 ≤ q + p by omega)] at hd ⊢
    rw [hrc] at hd
    linear_combination hd - pq_zero_aux
  have hKR : (q + (q + a) + 1) * r ≤ p * q * r := Nat.mul_le_mul_right r (by omega)
  have hqr' : 3 * r ≤ q * r := Nat.mul_le_mul_right r (by omega)
  have hwg : w ≤ (p * q).totient * w := Nat.le_mul_of_pos_left w (Nat.totient_pos.2 (by omega))
  have hLg : Y / w + 1 ≤ p * q := by
    have := (Nat.div_lt_iff_lt_mul (by omega)).2 hYg; omega
  have hFq : HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) q ((q + (q + a) : ℕ) : ZMod (p * q))
      = -(if a = 1 then 1 else 0) := by
    have hx : q + (q + a) < p * q := by omega
    rw [F_q_eq hp hq hp3 hpq hq1]
    simp only [cast_inj_lt (p := p) (q := q) hx (show q < p * q by omega),
      cast_inj_lt (p := p) (q := q) hx (show q + 1 < p * q by omega),
      cast_inj_lt (p := p) (q := q) hx (show 2 * q + 1 < p * q by omega),
      cast_inj_lt (p := p) (q := q) hx (show 0 < p * q by omega)]
    rw [if_neg (show ¬ q + (q + a) = q by omega), if_neg (show ¬ q + (q + a) = q + 1 by omega),
      if_neg (show ¬ q + (q + a) = 0 by omega)]
    by_cases h : a = 1
    · rw [if_pos (show q + (q + a) = 2 * q + 1 by omega), if_pos h]; ring
    · rw [if_neg (show ¬ q + (q + a) = 2 * q + 1 by omega), if_neg h]; ring
  rw [H.coeff_row_a' (K := q) (v := p * q - p + 2) (R := q + a) (Y := Y) (by omega) (by omega)
      (by omega) hKR hYr hN (by rw [hZ, show (q + (q + a)) * r = q * r + (q + a) * r by ring]; omega)
      hvY hYg, hFq, hB,
      show ((q + (q + a) : ℕ) : ZMod (p * q)) - ((q : ℕ) : ZMod (p * q))
        = ((q + a : ℕ) : ZMod (p * q)) by push_cast; ring,
      Psi_nat hp hq hpq (show q + a < p * q by omega), if_pos (show q ≤ q + a ∧ q + a < q + p by omega),
      if_neg (show ¬ q + a < p by omega), G_q_neg hp hq hp3 hpq hq1 _ hrc hLg _ _ rfl]
  have hz : ((q + p - 1 : ℕ) : ZMod (p * q)) - (((q + p - 2 + (d + a) : ℕ) : ZMod (p * q)) + (r : ZMod (p * q)))
      + ((q - 1 : ℕ) : ZMod (p * q)) = ((q + 1 : ℕ) : ZMod (p * q)) - ((d + a : ℕ) : ZMod (p * q)) := by
    rw [hrc]
    push_cast [Nat.cast_sub (show 1 ≤ q + p by omega), Nat.cast_sub (show 2 ≤ q + p by omega),
      Nat.cast_sub (show 1 ≤ q by omega)]; ring
  rw [hz]
  have e1 : (((q : ℕ) : ZMod (p * q)) - (((q + 1 : ℕ) : ZMod (p * q)) - ((d + a : ℕ) : ZMod (p * q)))).val
      = d + a - 1 := by
    rw [show ((q : ℕ) : ZMod (p * q)) - (((q + 1 : ℕ) : ZMod (p * q)) - ((d + a : ℕ) : ZMod (p * q)))
      = ((d + a - 1 : ℕ) : ZMod (p * q)) by push_cast [Nat.cast_sub (show 1 ≤ d + a by omega)]; ring,
      val_cast_lt (by omega)]
  have e2 : (((q + 1 : ℕ) : ZMod (p * q)) - (((q + 1 : ℕ) : ZMod (p * q)) - ((d + a : ℕ) : ZMod (p * q)))).val
      = d + a := by
    rw [show ((q + 1 : ℕ) : ZMod (p * q)) - (((q + 1 : ℕ) : ZMod (p * q)) - ((d + a : ℕ) : ZMod (p * q)))
      = ((d + a : ℕ) : ZMod (p * q)) by ring, val_cast_lt (by omega)]
  have e3 : (((2 * q + 1 : ℕ) : ZMod (p * q)) - (((q + 1 : ℕ) : ZMod (p * q)) - ((d + a : ℕ) : ZMod (p * q)))).val
      = q + (d + a) := by
    rw [show ((2 * q + 1 : ℕ) : ZMod (p * q)) - (((q + 1 : ℕ) : ZMod (p * q)) - ((d + a : ℕ) : ZMod (p * q)))
      = ((q + (d + a) : ℕ) : ZMod (p * q)) by push_cast; ring, val_cast_lt (by omega)]
  have e4 : (((0 : ℕ) : ZMod (p * q)) - (((q + 1 : ℕ) : ZMod (p * q)) - ((d + a : ℕ) : ZMod (p * q)))).val
      = p * q + (d + a) - (q + 1) := by
    rw [show ((0 : ℕ) : ZMod (p * q)) - (((q + 1 : ℕ) : ZMod (p * q)) - ((d + a : ℕ) : ZMod (p * q)))
      = ((p * q + (d + a) - (q + 1) : ℕ) : ZMod (p * q)) by
        rw [Nat.cast_sub (by omega)]; push_cast; linear_combination (-1 : ZMod (p * q)) * pq_zero_aux,
      val_cast_lt (by omega)]
  have hYw : Y / w + 1 ≤ (p * q).totient := by
    have := (Nat.div_lt_iff_lt_mul (by omega)).2 hYg; omega
  rw [e1, e2, e3, e4, if_neg (show ¬ p * q + (d + a) - (q + 1) < Y / w + 1 by omega)]
  ring

/-- **Row `k₀`, `ε = -1`, regimes `Y < v₀` and `g w ≤ Y`**: the coefficient is `0`. -/
theorem Base.k0_neg_bc (H : Base p q r t w) (hp5 : 5 ≤ p) (hq1 : q % p = p - 1)
    (hr1 : r % (p * q) = p * q - 1) {a Y N d : ℕ} (ha : a < p) (hYr : Y < r)
    (hN : N / t = (q - p + 1) * r - (p * q - q) - 1)
    (hZ : (w * N) % (p * q * r) = (q - p + 1) * r - (p * q - q) + ((q + a) * r + Y))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (hd : (((q + a) * r + Y : ℕ) : ZMod (p * q)) = d)
    (hreg : Y < p * q - q ∨ (p * q).totient * w ≤ Y) :
    (cyclotomic (p * q * r * t) ℤ).coeff N = 0 := by
  have hp := H.hp; have hq := H.hq; have hr := H.hr; have hgw := H.hgw; have hw := H.hw
  have hpq := H.hpq; have hqr := H.hqr; have hnw := H.n_lt_w; have hp3 := H.hp3
  have : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have hpq5 : 5 * q ≤ p * q := Nat.mul_le_mul_right q hp5
  have hgpq := totient_add_pq hp hq hpq
  obtain ⟨-, h2p⟩ := k0_aux hp hpq hq1
  have hwg : w ≤ (p * q).totient * w := Nat.le_mul_of_pos_left w (Nat.totient_pos.2 (by omega))
  have hrc : (r : ZMod (p * q)) = -1 := by
    rw [← ZMod.natCast_mod, hr1, Nat.cast_sub (by omega), ZMod.natCast_self]; ring
  have hYc : (Y : ZMod (p * q)) = d + q + a := by
    push_cast at hd; rw [hrc] at hd; linear_combination hd
  have hgc : (((p * q).totient : ℕ) : ZMod (p * q)) = 1 - p - q := by
    have h := congrArg (fun x : ℕ => (x : ZMod (p * q))) hgpq
    push_cast at h
    linear_combination h + pq_zero_aux
  have hΨ0 : ∀ k : ℕ, q + p ≤ k → k < p * q → Ψ (p * q) ((k : ℕ) : ZMod (p * q)) = 0 := by
    intro k hk1 hk2
    rw [Psi_nat hp hq hpq hk2, if_neg (by omega), if_neg (by omega)]; ring
  have hKR : (q - p + 1 + (q + a) + 1) * r ≤ p * q * r := Nat.mul_le_mul_right r (by omega)
  have eKR : (q - p + 1 + (q + a)) * r = (q - p + 1) * r + (q + a) * r := by ring
  have h3r : 3 * r ≤ (q - p + 1) * r := Nat.mul_le_mul_right r (by omega)
  rcases hreg with hvY | hYg
  · have eKR' : (q - p + 1 + (q + a) - 1) * r + r = (q - p + 1) * r + (q + a) * r := by
      rw [← eKR, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    rw [H.coeff_row_c (K := q - p + 1) (v := p * q - q) (R := q + a) (Y := Y) (by omega) (by omega)
      (by omega) hKR hYr hN (by rw [hZ]; omega) hvY]
    have hB : ((r + Y - (p * q - q) : ℕ) : ZMod (p * q)) = ((2 * q + (d + a) - 1 : ℕ) : ZMod (p * q)) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, hYc, hrc, Nat.cast_sub (by omega),
        Nat.cast_sub (by omega)]; push_cast; linear_combination (-1 : ZMod (p * q)) * pq_zero_aux
    have hIc : (p * q).totient ≤ min ((p * q).totient + 1) ((r + Y - (p * q - q)) / w + 1) := by
      apply le_min (by omega)
      have : ((p * q).totient - 1) * w ≤ r + Y - (p * q - q) := by
        have e : ((p * q).totient - 1) * w + w = (p * q).totient * w := by
          rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (Nat.totient_pos.2 (by omega))]
        omega
      have := (Nat.le_div_iff_mul_le (by omega)).2 this
      omega
    have hF : HeightTwo.F (cyclotomic (p * q) ℤ).coeff (Ψ (p * q))
        (min ((p * q).totient + 1) ((r + Y - (p * q - q)) / w + 1))
        ((r + Y - (p * q - q) : ℕ) : ZMod (p * q)) = 0 := by
      apply F_top_zero hp hq hIc (min_le_left _ _)
      rw [hB, hgc, show ((2 * q + (d + a) - 1 : ℕ) : ZMod (p * q)) - (1 - p - q)
          = ((3 * q + p + (d + a) - 2 : ℕ) : ZMod (p * q)) by
        push_cast [Nat.cast_sub (show 1 ≤ 2 * q + (d + a) by omega),
          Nat.cast_sub (show 2 ≤ 3 * q + p + (d + a) by omega)]; ring]
      exact hΨ0 _ (by omega) (by omega)
    have hLg : (1 : ℕ) ≤ p * q := by omega
    have hG : HeightTwo.G (cyclotomic (p * q) ℤ).coeff (Ψ (p * q)) (r : ZMod (p * q)) (q - p + 1) 1
        ((r + Y - (p * q - q) : ℕ) : ZMod (p * q)) = 0 := by
      rw [G_K0_neg hp hq hp3 hpq hq1 _ hrc hLg _ _ rfl]
      have hz : ((q + p - 1 : ℕ) : ZMod (p * q)) - ((r + Y - (p * q - q) : ℕ) : ZMod (p * q))
          + ((q - p + 1 - 1 : ℕ) : ZMod (p * q)) = -((d + a : ℕ) : ZMod (p * q)) := by
        rw [hB, show q - p + 1 - 1 = q - p by omega]
        push_cast [Nat.cast_sub (show 1 ≤ q + p by omega), Nat.cast_sub hpq.le,
          Nat.cast_sub (show 1 ≤ 2 * q + (d + a) by omega)]; ring
      rw [hz]
      have e : ∀ c : ℕ, c + (d + a) < p * q →
          (((c : ℕ) : ZMod (p * q)) - -((d + a : ℕ) : ZMod (p * q))).val = c + (d + a) := by
        intro c hc
        rw [show ((c : ℕ) : ZMod (p * q)) - -((d + a : ℕ) : ZMod (p * q)) = ((c + (d + a) : ℕ) : ZMod (p * q))
          by push_cast; ring, val_cast_lt hc]
      rw [e _ (by omega), e _ (by omega), e _ (by omega), e _ (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      ring
    rw [hF, hG]; ring
  · have hvY : p * q - q ≤ Y := by omega
    rw [H.coeff_row_b (K := q - p + 1) (v := p * q - q) (R := q + a) (Y := Y) (by omega) (by omega)
      (by omega) hKR hYr hN (by rw [hZ, eKR]; omega) hvY hYg]
    have hB : ((Y - (p * q - q) : ℕ) : ZMod (p * q)) = ((2 * q + (d + a) : ℕ) : ZMod (p * q)) := by
      rw [Nat.cast_sub hvY, hYc, Nat.cast_sub (by omega)]; push_cast
      linear_combination (-1 : ZMod (p * q)) * pq_zero_aux
    have hIc : (p * q).totient ≤ min ((p * q).totient + 1) ((Y - (p * q - q)) / w + 1) := by
      apply le_min (by omega)
      have : ((p * q).totient - 1) * w ≤ Y - (p * q - q) := by
        have e : ((p * q).totient - 1) * w + w = (p * q).totient * w := by
          rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (Nat.totient_pos.2 (by omega))]
        omega
      have := (Nat.le_div_iff_mul_le (by omega)).2 this
      omega
    rw [F_top_zero hp hq hIc (min_le_left _ _), mul_zero]
    rw [hB, hgc, show ((2 * q + (d + a) : ℕ) : ZMod (p * q)) - (1 - p - q)
        = ((3 * q + p + (d + a) - 1 : ℕ) : ZMod (p * q)) by
      push_cast [Nat.cast_sub (show 1 ≤ 3 * q + p + (d + a) by omega)]; ring]
    exact hΨ0 _ (by omega) (by omega)

/-- **Row `k₁`, `ε = -1`, regime `Y < v₁`**: the coefficient is `[h = 1] ≥ 0`. -/
theorem Base.k1_neg_c (H : Base p q r t w) (hp5 : 5 ≤ p) (hq1 : q % p = p - 1)
    (hr1 : r % (p * q) = p * q - 1) {a Y N d : ℕ} (ha : a < p) (hYr : Y < r)
    (hN : N / t = q * r - (p * q - p + 2) - 1)
    (hZ : (w * N) % (p * q * r) = q * r - (p * q - p + 2) + ((q + a) * r + Y))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (hd : (((q + a) * r + Y : ℕ) : ZMod (p * q)) = d)
    (hvY : Y < p * q - p + 2) : 0 ≤ (cyclotomic (p * q * r * t) ℤ).coeff N := by
  have hp := H.hp; have hq := H.hq; have hr := H.hr; have hgw := H.hgw; have hw := H.hw
  have hpq := H.hpq; have hqr := H.hqr; have hnw := H.n_lt_w; have hp3 := H.hp3
  have : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have hpq5 : 5 * q ≤ p * q := Nat.mul_le_mul_right q hp5
  have hgpq := totient_add_pq hp hq hpq
  obtain ⟨-, h2p⟩ := k0_aux hp hpq hq1
  have hwg : w ≤ (p * q).totient * w := Nat.le_mul_of_pos_left w (Nat.totient_pos.2 (by omega))
  have hrc : (r : ZMod (p * q)) = -1 := by
    rw [← ZMod.natCast_mod, hr1, Nat.cast_sub (by omega), ZMod.natCast_self]; ring
  have hYc : (Y : ZMod (p * q)) = d + q + a := by
    push_cast at hd; rw [hrc] at hd; linear_combination hd
  have hgc : (((p * q).totient : ℕ) : ZMod (p * q)) = 1 - p - q := by
    have h := congrArg (fun x : ℕ => (x : ZMod (p * q))) hgpq
    push_cast at h
    linear_combination h + pq_zero_aux
  have hΨ0 : ∀ k : ℕ, q + p ≤ k → k < p * q → Ψ (p * q) ((k : ℕ) : ZMod (p * q)) = 0 := by
    intro k hk1 hk2
    rw [Psi_nat hp hq hpq hk2, if_neg (by omega), if_neg (by omega)]; ring
  have hKR : (q + (q + a) + 1) * r ≤ p * q * r := Nat.mul_le_mul_right r (by omega)
  have hqr' : 3 * r ≤ q * r := Nat.mul_le_mul_right r (by omega)
  have eKR : (q + (q + a) - 1) * r + r = q * r + (q + a) * r := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]; ring
  rw [H.coeff_row_c (K := q) (v := p * q - p + 2) (R := q + a) (Y := Y) (by omega) (by omega)
    (by omega) hKR hYr hN (by rw [hZ]; omega) hvY]
  have hB : ((r + Y - (p * q - p + 2) : ℕ) : ZMod (p * q))
      = ((q + p + (d + a) - 3 : ℕ) : ZMod (p * q)) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, hYc, hrc, Nat.cast_add, Nat.cast_sub (by nlinarith),
      Nat.cast_sub (by omega)]; push_cast; linear_combination (-1 : ZMod (p * q)) * pq_zero_aux
  have hIc : (p * q).totient ≤ min ((p * q).totient + 1) ((r + Y - (p * q - p + 2)) / w + 1) := by
    apply le_min (by omega)
    have : ((p * q).totient - 1) * w ≤ r + Y - (p * q - p + 2) := by
      have e : ((p * q).totient - 1) * w + w = (p * q).totient * w := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (Nat.totient_pos.2 (by omega))]
      omega
    have := (Nat.le_div_iff_mul_le (by omega)).2 this
    omega
  rw [F_top_zero hp hq hIc (min_le_left _ _) _ (by
      rw [hB, hgc, show ((q + p + (d + a) - 3 : ℕ) : ZMod (p * q)) - (1 - p - q)
          = ((2 * q + 2 * p + (d + a) - 4 : ℕ) : ZMod (p * q)) by
        push_cast [Nat.cast_sub (show 3 ≤ q + p + (d + a) by omega),
          Nat.cast_sub (show 4 ≤ 2 * q + 2 * p + (d + a) by omega)]; ring]
      exact hΨ0 _ (by omega) (by omega)), mul_zero, zero_sub,
    show ((q + (q + a) - 1 : ℕ) : ZMod (p * q)) - ((q - 1 : ℕ) : ZMod (p * q))
      = ((q + a : ℕ) : ZMod (p * q)) by
      push_cast [Nat.cast_sub (show 1 ≤ q + (q + a) by omega), Nat.cast_sub (show 1 ≤ q by omega)]; ring,
    Psi_nat hp hq hpq (show q + a < p * q by omega), if_pos (show q ≤ q + a ∧ q + a < q + p by omega),
    if_neg (show ¬ q + a < p by omega), G_q_neg hp hq hp3 hpq hq1 _ hrc (L := 1) (by omega) _ _ rfl]
  have hz : ((q + p - 1 : ℕ) : ZMod (p * q)) - ((r + Y - (p * q - p + 2) : ℕ) : ZMod (p * q))
      + ((q - 1 : ℕ) : ZMod (p * q)) = ((q + 1 : ℕ) : ZMod (p * q)) - ((d + a : ℕ) : ZMod (p * q)) := by
    rw [hB]
    push_cast [Nat.cast_sub (show 1 ≤ q + p by omega), Nat.cast_sub (show 3 ≤ q + p + (d + a) by omega),
      Nat.cast_sub (show 1 ≤ q by omega)]; ring
  rw [hz]
  have e2 : (((q + 1 : ℕ) : ZMod (p * q)) - (((q + 1 : ℕ) : ZMod (p * q)) - ((d + a : ℕ) : ZMod (p * q)))).val
      = d + a := by
    rw [show ((q + 1 : ℕ) : ZMod (p * q)) - (((q + 1 : ℕ) : ZMod (p * q)) - ((d + a : ℕ) : ZMod (p * q)))
      = ((d + a : ℕ) : ZMod (p * q)) by ring, val_cast_lt (by omega)]
  have e3 : (((2 * q + 1 : ℕ) : ZMod (p * q)) - (((q + 1 : ℕ) : ZMod (p * q)) - ((d + a : ℕ) : ZMod (p * q)))).val
      = q + (d + a) := by
    rw [show ((2 * q + 1 : ℕ) : ZMod (p * q)) - (((q + 1 : ℕ) : ZMod (p * q)) - ((d + a : ℕ) : ZMod (p * q)))
      = ((q + (d + a) : ℕ) : ZMod (p * q)) by push_cast; ring, val_cast_lt (by omega)]
  have e4 : (((0 : ℕ) : ZMod (p * q)) - (((q + 1 : ℕ) : ZMod (p * q)) - ((d + a : ℕ) : ZMod (p * q)))).val
      = p * q + (d + a) - (q + 1) := by
    rw [show ((0 : ℕ) : ZMod (p * q)) - (((q + 1 : ℕ) : ZMod (p * q)) - ((d + a : ℕ) : ZMod (p * q)))
      = ((p * q + (d + a) - (q + 1) : ℕ) : ZMod (p * q)) by
        rw [Nat.cast_sub (by omega)]; push_cast; linear_combination (-1 : ZMod (p * q)) * pq_zero_aux,
      val_cast_lt (by omega)]
  rw [e2, e3, e4, if_neg (show ¬ d + a < 1 by omega), if_neg (show ¬ q + (d + a) < 1 by omega),
    if_neg (show ¬ p * q + (d + a) - (q + 1) < 1 by omega)]
  split_ifs with h1
  · have : (((q : ℕ) : ZMod (p * q)) - (((q + 1 : ℕ) : ZMod (p * q)) - ((d + a : ℕ) : ZMod (p * q)))).val = 0 := by omega
    rw [this, cyclotomic_coeff_zero ℤ (by omega)]; norm_num
  · norm_num

/-- **The band `R = q + a` for `ε = -1`** (step-one proof, "We show `X < pr`"): rows `k₀` and
`k₁ = q r - (pq - p + 2)` at the same transformed column `X = (q + a) r + Y`, `X ≡ d (mod pq)`,
`1 ≤ d ≤ 3`, never have `[X^{N₀}] > 0` and `[X^{N₁}] < 0` together. -/
theorem Base.band_neg (H : Base p q r t w) (hp5 : 5 ≤ p) (hq1 : q % p = p - 1)
    (hr1 : r % (p * q) = p * q - 1) {a Y N0 N1 d : ℕ} (ha : a < p) (hYr : Y < r)
    (hN0 : N0 / t = (q - p + 1) * r - (p * q - q) - 1)
    (hZ0 : (w * N0) % (p * q * r) = (q - p + 1) * r - (p * q - q) + ((q + a) * r + Y))
    (hN1 : N1 / t = q * r - (p * q - p + 2) - 1)
    (hZ1 : (w * N1) % (p * q * r) = q * r - (p * q - p + 2) + ((q + a) * r + Y))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (hd : (((q + a) * r + Y : ℕ) : ZMod (p * q)) = d)
    (h0 : 0 < (cyclotomic (p * q * r * t) ℤ).coeff N0)
    (h1 : (cyclotomic (p * q * r * t) ℤ).coeff N1 < 0) : False := by
  have hp := H.hp; have hq := H.hq; have hw := H.hw; have hnw := H.n_lt_w; have hpq := H.hpq
  have hgpq := totient_add_pq hp hq hpq
  obtain ⟨-, h2p⟩ := k0_aux hp hpq hq1
  have hpq5 : 5 * q ≤ p * q := Nat.mul_le_mul_right q hp5
  rcases lt_or_ge Y (p * q - q) with hY0 | hY0
  · rw [H.k0_neg_bc hp5 hq1 hr1 ha hYr hN0 hZ0 hd1 hd3 hd (Or.inl hY0)] at h0; exact lt_irrefl 0 h0
  rcases le_or_gt ((p * q).totient * w) Y with hYg | hYg
  · rw [H.k0_neg_bc hp5 hq1 hr1 ha hYr hN0 hZ0 hd1 hd3 hd (Or.inr hYg)] at h0; exact lt_irrefl 0 h0
  rcases lt_or_ge Y (p * q - p + 2) with hY1 | hY1
  · exact absurd (H.k1_neg_c hp5 hq1 hr1 ha hYr hN1 hZ1 hd1 hd3 hd hY1) (not_le.2 h1)
  rw [H.k0_neg_a hp5 hq1 hr1 ha hYr hN0 hZ0 hd1 hd3 hd hY0 hYg] at h0
  rw [H.k1_neg_a hp5 hq1 hr1 ha hYr hN1 hZ1 hd1 hd3 hd hY1 hYg] at h1
  have hLg : Y / w + 1 ≤ (p * q).totient := by
    have := (Nat.div_lt_iff_lt_mul (by omega)).2 hYg; omega
  have hI1 : Y / w + 1 ≤ min ((p * q).totient + 1) ((Y - (p * q - p + 2)) / w + 1) + 1 := by
    have hdm := Nat.div_mul_le_self Y w
    have key : Y / w - 1 ≤ (Y - (p * q - p + 2)) / w := by
      apply (Nat.le_div_iff_mul_le (by omega)).2
      rw [Nat.sub_one_mul]
      omega
    exact Nat.add_le_add_right (le_min (by omega) (by omega)) 1
  have hI0 : 1 ≤ min ((p * q).totient + 1) ((Y - (p * q - q)) / w + 1) :=
    le_min (Nat.le_add_left 1 _) (Nat.le_add_left 1 _)
  exact band_neg_comb (L := Y / w + 1) hp hq hp5 hpq hq1 ha hd1 hd3 (Nat.le_add_left 1 _) hLg hI0 (min_le_left _ _) hI1
    (min_le_left _ _) h0 h1

end Quinary.Window
