import Math.NumberTheory.Cyclotomic.Quinary.Basic

/-!
# A child from all of its ancestors

Fix a base `M ≥ 2` and `n` coprime to `M`, and put `N = M n`. The polynomial
`D = Φ_M(X^n) / Φ_N` is the product of the *proper ancestors* `Φ_{Md}`, `d ∣ n`, `d < n`.
For `n = s` this is `Φ_M`, for `n = r s` it is `Φ_M Φ_{Mr} Φ_{Ms}`, and in general it has
`2^k - 1` factors when `n` has `k` prime factors. Here `D` is built by the recursion
`D_{ℓ n} = D_n(X^ℓ) · Φ_{Mn}` (`ancestors`), which gives the same product.

* `psi_expand`: `ψ_N = ψ_M(X^n) · D`, so the first `n` coefficients of `ψ_N` are `-D`.
* `coeff_ancestors`: for a prime `t ≡ 1 (mod N)` and `0 < c ≤ n`,

    `a_{Nt}(t k + c) = - ∑_{i < c} [X^i] D · a_N(k + c - i)`.

  So the child `Φ_{Nt}` is read off from its parent `Φ_N` and the product of all the other
  ancestors over `M`. With `M = pq`, `n = rs` it expresses `Φ_{pqrst}` through
  `Φ_{pqrs}` and `Φ_{pq} Φ_{pqr} Φ_{pqs}` (three parents and their common base); only `t`
  needs a residue condition.
* `three_parents`: for any primes `r, s, t` not dividing `M` (pairwise distinct),

    `Φ_{Mrst} · Φ_M(X^{rs}) Φ_M(X^{rt}) Φ_M(X^{st}) = Φ_{Mr} Φ_{Ms} Φ_{Mt} Φ_M² · Φ_M(X^{rst})`,

  and `coeff_three_parents`: below `rs`, `rt` and `st` the coefficients of `Φ_{Mrst}` are
  those of the product of its three parents and `Φ_M²`.
-/

open Polynomial Finset

namespace Quinary

/-- The product of the proper ancestors of `Φ_{M ∏ l}` over the base `M`. -/
noncomputable def ancestors (M : ℕ) : List ℕ → ℤ[X]
  | [] => 1
  | ℓ :: l => expand ℤ ℓ (ancestors M l) * cyclotomic (M * l.prod) ℤ

/-- The list `l` adds new primes to `M`, one at a time. -/
def NewPrimes (M : ℕ) : List ℕ → Prop
  | [] => True
  | ℓ :: l => ℓ.Prime ∧ ¬ ℓ ∣ M * l.prod ∧ NewPrimes M l

/-- `Φ_M(X^n) = Φ_{Mn} · D`. -/
theorem expand_eq_mul_ancestors (M : ℕ) :
    ∀ l : List ℕ, NewPrimes M l →
      expand ℤ l.prod (cyclotomic M ℤ) = cyclotomic (M * l.prod) ℤ * ancestors M l
  | [], _ => by simp [ancestors]
  | ℓ :: l, ⟨hℓ, hdiv, hl⟩ => by
    rw [List.prod_cons, expand_mul, expand_eq_mul_ancestors M l hl, map_mul,
      cyclotomic_expand_eq_cyclotomic_mul hℓ hdiv, ancestors,
      show M * l.prod * ℓ = M * (ℓ * l.prod) by ring]
    ring

lemma expand_X_pow_sub_one (n M : ℕ) :
    expand ℤ n ((X : ℤ[X]) ^ M - 1) = X ^ (M * n) - 1 := by
  rw [map_sub, map_pow, expand_X, map_one, ← pow_mul, mul_comm n M]

/-- `ψ_{Mn} = ψ_M(X^n) · D` whenever `Φ_M(X^n) = Φ_{Mn} · D`. -/
theorem psi_expand {M n : ℕ} (hM : 0 < M) (hn : 0 < n) {D : ℤ[X]}
    (hD : expand ℤ n (cyclotomic M ℤ) = cyclotomic (M * n) ℤ * D) :
    psi (M * n) = expand ℤ n (psi M) * D := by
  have hMn : 0 < M * n := Nat.mul_pos hM hn
  apply mul_left_cancel₀ (cyclotomic_ne_zero (M * n) ℤ)
  rw [cyclotomic_mul_psi hMn, ← expand_X_pow_sub_one, ← cyclotomic_mul_psi hM, map_mul, hD]
  ring

/-- Below `n`, `Φ(X^n) · D` only sees the constant term of the first factor. -/
lemma coeff_expand_mul_low {n x : ℕ} (hx : x < n) (P Q : ℤ[X]) :
    (expand ℤ n P * Q).coeff x = P.coeff 0 * Q.coeff x := by
  rw [coeff_expand_mul (by omega : 0 < n) P Q (le_refl x), sum_eq_single 0]
  · simp
  · intro j _ hj
    rw [if_neg]
    intro h
    have : n ≤ n * j := Nat.le_mul_of_pos_right n (Nat.pos_of_ne_zero hj)
    omega
  · intro h
    exact absurd (mem_range.2 (Nat.succ_pos x)) h

/-- **A child from its ancestors.** For a prime `t ≡ 1 (mod Mn)` and `0 < c ≤ n`,
`a_{Mnt}(tk + c) = - ∑_{i<c} D_i · a_{Mn}(k + c - i)`, where `Φ_M(X^n) = Φ_{Mn} · D`. -/
theorem coeff_ancestors {M n t : ℕ} (hM : 2 ≤ M) (hn : 0 < n) {D : ℤ[X]}
    (hD : expand ℤ n (cyclotomic M ℤ) = cyclotomic (M * n) ℤ * D)
    (ht : t.Prime) (hdiv : ¬ t ∣ M * n) (h1 : t % (M * n) = 1) (k c : ℕ)
    (hc0 : 0 < c) (hc : c ≤ n) :
    (cyclotomic (M * n * t) ℤ).coeff (t * k + c)
      = - ∑ i ∈ range c, D.coeff i * (cyclotomic (M * n) ℤ).coeff (k + c - i) := by
  have hM0 : 0 < M := by omega
  have hMn : n ≤ M * n := Nat.le_mul_of_pos_left n hM0
  have hNt : M * n < t := by
    have h := Nat.mod_add_div t (M * n)
    rw [h1] at h
    rcases Nat.eq_zero_or_pos (t / (M * n)) with h0 | h0
    · rw [h0, mul_zero] at h
      exact absurd (h ▸ ht : (1 + 0).Prime) (by norm_num)
    · have : M * n ≤ M * n * (t / (M * n)) := Nat.le_mul_of_pos_right _ h0
      omega
  rw [coeff_mod_one (by nlinarith) ht hdiv h1 k c (by omega) hc0 (by omega),
    ← sum_neg_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [psi_expand hM0 hn hD, coeff_expand_mul_low (by omega), psi_coeff_zero hM]
  ring

/-- **The whole row.** For a prime `t ≡ 1 (mod Mn)` and `0 < c ≤ Mn`,
`a_{Mnt}(tk + c) = ∑_{nj < c} ψ_M(j) · S(c - nj)` with
`S(c') = ∑_{i<c'} D_i · a_{Mn}(k + c' - i)`. For `c ≤ n` only `j = 0` is left, which is
`coeff_ancestors`. -/
theorem coeff_ancestors_full {M n t : ℕ} (hM : 2 ≤ M) (hn : 0 < n) {D : ℤ[X]}
    (hD : expand ℤ n (cyclotomic M ℤ) = cyclotomic (M * n) ℤ * D)
    (ht : t.Prime) (hdiv : ¬ t ∣ M * n) (h1 : t % (M * n) = 1) (k c : ℕ)
    (hc0 : 0 < c) (hc : c ≤ M * n) :
    (cyclotomic (M * n * t) ℤ).coeff (t * k + c)
      = ∑ j ∈ range c, if n * j < c then (psi M).coeff j
          * ∑ i ∈ range (c - n * j), D.coeff i * (cyclotomic (M * n) ℤ).coeff (k + (c - n * j) - i)
          else 0 := by
  have hM0 : 0 < M := by omega
  have hNt : M * n < t := by
    have h := Nat.mod_add_div t (M * n)
    rw [h1] at h
    rcases Nat.eq_zero_or_pos (t / (M * n)) with h0 | h0
    · rw [h0, mul_zero] at h
      exact absurd (h ▸ ht : (1 + 0).Prime) (by norm_num)
    · have : M * n ≤ M * n * (t / (M * n)) := Nat.le_mul_of_pos_right _ h0
      omega
  rw [coeff_mod_one (by nlinarith) ht hdiv h1 k c (by omega) hc0 hc, psi_expand hM0 hn hD]
  set a := fun m => (cyclotomic (M * n) ℤ).coeff m with ha
  -- expand every coefficient of `ψ_M(X^n) D` over `j < c`
  have hexp : ∀ m ∈ range c, (expand ℤ n (psi M) * D).coeff m * a (k + c - m)
      = ∑ j ∈ range c, if n * j ≤ m then
          (psi M).coeff j * (D.coeff (m - n * j) * a (k + c - m)) else 0 := by
    intro m hm
    rw [mem_range] at hm
    rw [coeff_expand_mul hn (psi M) D (show m ≤ c - 1 by omega), show c - 1 + 1 = c by omega,
      sum_mul]
    refine sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  rw [sum_congr rfl hexp, sum_comm]
  refine sum_congr rfl fun j hj => ?_
  split_ifs with hjc
  · rw [mul_sum, ← sum_range_add_sum_Ico _ (show n * j ≤ c by omega)]
    rw [sum_eq_zero (s := range (n * j)) (fun m hm => by
      rw [mem_range] at hm; rw [if_neg (by omega)]), zero_add, sum_Ico_eq_sum_range]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [if_pos (by omega), show n * j + i - n * j = i by omega,
      show k + c - (n * j + i) = k + (c - n * j) - i by omega]
  · refine sum_eq_zero fun m hm => ?_
    rw [mem_range] at hm
    rw [if_neg (by omega)]

/-- The same with the ancestors as an explicit product, for primes added one at a time. -/
theorem coeff_ancestors_list {M t : ℕ} (hM : 2 ≤ M) {l : List ℕ} (hl : NewPrimes M l)
    (ht : t.Prime) (hdiv : ¬ t ∣ M * l.prod) (h1 : t % (M * l.prod) = 1) (k c : ℕ)
    (hc0 : 0 < c) (hc : c ≤ l.prod) :
    (cyclotomic (M * l.prod * t) ℤ).coeff (t * k + c)
      = - ∑ i ∈ range c,
          (ancestors M l).coeff i * (cyclotomic (M * l.prod) ℤ).coeff (k + c - i) :=
  coeff_ancestors hM (by omega) (expand_eq_mul_ancestors M l hl) ht hdiv h1 k c hc0 hc

/-- Over two new primes the ancestors are `Φ_M Φ_{Mr} Φ_{Ms}`. -/
theorem expand_two {M r s : ℕ} (hr : r.Prime) (hs : s.Prime) (hrM : ¬ r ∣ M * s)
    (hsM : ¬ s ∣ M) :
    expand ℤ (r * s) (cyclotomic M ℤ)
      = cyclotomic (M * r * s) ℤ
          * (cyclotomic M ℤ * cyclotomic (M * r) ℤ * cyclotomic (M * s) ℤ) := by
  rw [expand_mul, cyclotomic_expand_eq_cyclotomic_mul hs hsM, map_mul,
    cyclotomic_expand_eq_cyclotomic_mul hr (by simpa using hrM),
    cyclotomic_expand_eq_cyclotomic_mul hr (fun h => hrM (dvd_mul_of_dvd_left h s)),
    show M * s * r = M * r * s by ring]
  ring

/-- **Five primes from three parents.** For primes `t ≡ 1 (mod pqrs)` and `0 < c ≤ rs`:
`a_{pqrst}(tk + c) = - ∑_{i<c} [X^i](Φ_{pq} Φ_{pqr} Φ_{pqs}) · a_{pqrs}(k + c - i)`
(stated for any base `M` in place of `pq`). -/
theorem coeff_three_ancestors {M r s t : ℕ} (hM : 2 ≤ M) (hr : r.Prime) (hs : s.Prime)
    (hrM : ¬ r ∣ M * s) (hsM : ¬ s ∣ M) (ht : t.Prime) (htM : ¬ t ∣ M * r * s)
    (h1 : t % (M * r * s) = 1) (k c : ℕ) (hc0 : 0 < c) (hc : c ≤ r * s) :
    (cyclotomic (M * r * s * t) ℤ).coeff (t * k + c)
      = - ∑ i ∈ range c,
          (cyclotomic M ℤ * cyclotomic (M * r) ℤ * cyclotomic (M * s) ℤ).coeff i
            * (cyclotomic (M * r * s) ℤ).coeff (k + c - i) := by
  have hD := expand_two hr hs hrM hsM
  rw [show M * r * s = M * (r * s) by ring] at hD htM h1 ⊢
  exact coeff_ancestors hM (Nat.mul_pos hr.pos hs.pos) hD ht htM h1 k c hc0 hc

/-- A flat child forces every such ancestor sum into `{-1, 0, 1}`. -/
theorem ancestors_sum_le_one_of_flat {M n t : ℕ} (hM : 2 ≤ M) (hn : 0 < n) {D : ℤ[X]}
    (hD : expand ℤ n (cyclotomic M ℤ) = cyclotomic (M * n) ℤ * D)
    (ht : t.Prime) (hdiv : ¬ t ∣ M * n) (h1 : t % (M * n) = 1)
    (hflat : ∀ j, |(cyclotomic (M * n * t) ℤ).coeff j| ≤ 1) (k c : ℕ)
    (hc0 : 0 < c) (hc : c ≤ n) :
    |∑ i ∈ range c, D.coeff i * (cyclotomic (M * n) ℤ).coeff (k + c - i)| ≤ 1 := by
  have h := hflat (t * k + c)
  rwa [coeff_ancestors hM hn hD ht hdiv h1 k c hc0 hc, abs_neg] at h

/-! ### Three parents, all primes free -/

/-- Multiplying by `G = 1 + O(X^L)` does not change the coefficients below `L`. -/
lemma coeff_mul_low {F G : ℤ[X]} {L n : ℕ} (hn : n < L) (h0 : G.coeff 0 = 1)
    (hG : ∀ j, 0 < j → j < L → G.coeff j = 0) : (F * G).coeff n = F.coeff n := by
  rw [coeff_mul, sum_eq_single (n, 0)]
  · rw [h0, mul_one]
  · intro x hx hne
    rw [HasAntidiagonal.mem_antidiagonal] at hx
    have hx2 : 0 < x.2 := by
      rcases Nat.eq_zero_or_pos x.2 with h | h
      · exact absurd (Prod.ext (by omega) h) hne
      · exact h
    rw [hG x.2 hx2 (by omega), mul_zero]
  · intro h
    exact absurd (HasAntidiagonal.mem_antidiagonal.2 (add_zero n)) h

lemma expand_cyclotomic_low {M m j : ℕ} (hj0 : 0 < j) (hj : j < m) :
    (expand ℤ m (cyclotomic M ℤ)).coeff j = 0 := by
  rw [coeff_expand (by omega), if_neg]
  intro h
  exact absurd (Nat.le_of_dvd hj0 h) (by omega)

lemma expand_cyclotomic_zero {M m : ℕ} (hM : 2 ≤ M) (hm : 0 < m) :
    (expand ℤ m (cyclotomic M ℤ)).coeff 0 = 1 := by
  rw [coeff_expand hm, if_pos (dvd_zero m), Nat.zero_div, cyclotomic_coeff_zero ℤ (by omega)]

lemma not_dvd_mul_of_ne {ℓ a b : ℕ} (hℓ : ℓ.Prime) (hb : b.Prime) (ha : ¬ ℓ ∣ a)
    (hne : ℓ ≠ b) : ¬ ℓ ∣ a * b := by
  intro h
  rcases (Nat.Prime.dvd_mul hℓ).1 h with h | h
  · exact ha h
  · exact hne ((Nat.prime_dvd_prime_iff_eq hℓ hb).1 h)

/-- **Three parents.** For distinct primes `r, s, t` not dividing `M`,
`Φ_{Mrst} Φ_M(X^{rs}) Φ_M(X^{rt}) Φ_M(X^{st}) = Φ_{Mr} Φ_{Ms} Φ_{Mt} Φ_M² Φ_M(X^{rst})`. -/
theorem three_parents {M r s t : ℕ} (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (hrM : ¬ r ∣ M) (hsM : ¬ s ∣ M) (htM : ¬ t ∣ M) (hrs : r ≠ s) (hrt : r ≠ t)
    (hst : s ≠ t) :
    cyclotomic (M * r * s * t) ℤ * expand ℤ (r * s) (cyclotomic M ℤ)
        * expand ℤ (r * t) (cyclotomic M ℤ) * expand ℤ (s * t) (cyclotomic M ℤ)
      = cyclotomic (M * r) ℤ * cyclotomic (M * s) ℤ * cyclotomic (M * t) ℤ
          * cyclotomic M ℤ ^ 2 * expand ℤ (r * s * t) (cyclotomic M ℤ) := by
  have hrMs := not_dvd_mul_of_ne hr hs hrM hrs
  have hrMt := not_dvd_mul_of_ne hr ht hrM hrt
  have hsMt := not_dvd_mul_of_ne hs ht hsM hst
  have hrMst := not_dvd_mul_of_ne hr ht hrMs hrt
  rw [expand_two hr hs hrMs hsM, expand_two hr ht hrMt htM, expand_two hs ht hsMt htM,
    show r * s * t = r * (s * t) by ring, expand_mul, expand_two hs ht hsMt htM]
  simp only [map_mul]
  rw [cyclotomic_expand_eq_cyclotomic_mul hr hrMst, cyclotomic_expand_eq_cyclotomic_mul hr hrM,
    cyclotomic_expand_eq_cyclotomic_mul hr hrMs, cyclotomic_expand_eq_cyclotomic_mul hr hrMt,
    show M * s * t * r = M * r * s * t by ring, show M * s * r = M * r * s by ring,
    show M * t * r = M * r * t by ring]
  ring

/-- Below `rs`, `rt` and `st`, the coefficients of `Φ_{Mrst}` are those of
`Φ_{Mr} Φ_{Ms} Φ_{Mt} Φ_M²`. -/
theorem coeff_three_parents {M r s t n : ℕ} (hM : 2 ≤ M) (hr : r.Prime) (hs : s.Prime)
    (ht : t.Prime) (hrM : ¬ r ∣ M) (hsM : ¬ s ∣ M) (htM : ¬ t ∣ M) (hrs : r ≠ s)
    (hrt : r ≠ t) (hst : s ≠ t) (h1 : n < r * s) (h2 : n < r * t) (h3 : n < s * t) :
    (cyclotomic (M * r * s * t) ℤ).coeff n
      = (cyclotomic (M * r) ℤ * cyclotomic (M * s) ℤ * cyclotomic (M * t) ℤ
          * cyclotomic M ℤ ^ 2).coeff n := by
  have key := congrArg (fun f => f.coeff n) (three_parents hr hs ht hrM hsM htM hrs hrt hst)
  have h4 : n < r * s * t := lt_of_lt_of_le h1 (Nat.le_mul_of_pos_right _ ht.pos)
  have low : ∀ {m : ℕ}, n < m → ∀ F : ℤ[X],
      (F * expand ℤ m (cyclotomic M ℤ)).coeff n = F.coeff n := fun {m} hm F =>
    coeff_mul_low hm (expand_cyclotomic_zero hM (by omega))
      (fun j hj0 hj => expand_cyclotomic_low (M := M) hj0 hj)
  rwa [low h3, low h2, low h1, low h4] at key

end Quinary
