import Math.NumberTheory.Cyclotomic.Quinary.InverseVariable

/-!
# Variable inverse steps, the class `q ≡ 1 (mod p)`

The class `q = Hp + 1` of row I in `notes/quinary-inverses/variable.tex` (a note by a model of
OpenAI), Sections 7–9: three witnesses P1, P2, P3 and the gap argument showing that one of them
always applies.

With `h = [-p⁻¹]_d`, `n_i = [i h]_d` and `v = [H - h]_d`, call `i` a *hit* if
`(i-1) H < n_i < i H`.
* P1: some `i H < n_i ≤ (i+1) H`;
* P2: every hit has `n_i ≤ h`;
* P3: some hit `i` and some `1 ≤ a` with `d ≤ (d-a) H` have `[a h]_d + n_i < d`.
`no_gap` shows that one of P1, P2, P3 holds.
-/

open Polynomial Finset

namespace Quinary

namespace InvVar

open InvSample

/-! ### The gap argument (Sections 8–9) -/

section Gap

lemma n_add (h d i i' : ℕ) : ((i * h) % d + (i' * h) % d) % d = ((i + i') * h) % d := by
  rw [← Nat.add_mod, ← add_mul]

lemma n_ne_mul {d H h v : ℕ} (hv : Nat.Coprime v d) (hhv : (h + v) % d = H % d) {i : ℕ}
    (hi1 : 1 ≤ i) (hid : i < d) : (i * h) % d ≠ i * H := by
  intro heq
  have h1 := res_split hhv i
  rw [heq] at h1
  have h2 : i * H + (i * v) % d ≡ i * H + 0 [MOD d] := by
    unfold Nat.ModEq; rw [add_zero]; exact h1
  have h3 := Nat.ModEq.add_left_cancel' (i * H) h2
  unfold Nat.ModEq at h3
  rw [Nat.mod_mod, Nat.zero_mod] at h3
  exact res_ne_zero hv hi1 hid h3

/-- `[a h]_d` for `a = [m a₁]_d` with `a₁ h ≡ 1`. -/
lemma inv_res {d h a1 m : ℕ} (ha1 : h * a1 % d = 1) (hmd : m < d) :
    ((m * a1) % d * h) % d = m := by
  rw [Nat.mod_mul_mod, mul_assoc, mul_comm a1 h, ← Nat.mul_mod_mod, ha1, mul_one,
    Nat.mod_eq_of_lt hmd]

/-- **Claim (4) of the note.** If P3 fails for a hit `i` (any `a`), then `i = (d - n_i) c`
with `c = d - a₁`, `a₁ h ≡ 1`; and `c H < d` once `d - n_i ≥ 2`. -/
lemma hit_eq {d H h a1 i : ℕ} (hd : 2 ≤ d) (hH : 2 ≤ H) (ha1d : a1 < d) (ha1 : h * a1 % d = 1)
    (hid : i < d)
    (hP3 : ∀ a, 1 ≤ a → a < d → d ≤ (d - a) * H → d ≤ (a * h) % d + (i * h) % d) :
    (d - (i * h) % d) * (d - a1) = i ∧ (2 ≤ d - (i * h) % d → (d - a1) * H < d) := by
  obtain ⟨n, hn⟩ : ∃ n, n = (i * h) % d := ⟨_, rfl⟩
  rw [← hn] at hP3 ⊢
  have hnd : n < d := by rw [hn]; exact Nat.mod_lt _ (by omega)
  have ha10 : 1 ≤ a1 := by
    rcases Nat.eq_zero_or_pos a1 with h0 | h0
    · rw [h0, mul_zero, Nat.zero_mod] at ha1; omega
    · exact h0
  obtain ⟨c, hc⟩ : ∃ c, c = d - a1 := ⟨_, rfl⟩
  rw [← hc]
  -- the congruence `(d - n) c ≡ i`
  have hcong : ((d - n) * c) % d = i := by
    have e : (d - n) * c + d * (n + a1) = d * d + n * a1 := by
      rw [hc]; zify [hnd.le, ha1d.le]; ring
    have e2 : ((d - n) * c) % d = (n * a1) % d := by
      rw [← Nat.add_mul_mod_self_left ((d - n) * c) d (n + a1), e, Nat.add_comm,
        Nat.add_mul_mod_self_left]
    rw [e2, hn, Nat.mod_mul_mod, mul_assoc, ← Nat.mul_mod_mod, ha1, mul_one,
      Nat.mod_eq_of_lt hid]
  -- the residues `[m c]_d` for `m < d - n`
  have hcm : ∀ m, 1 ≤ m → m + 1 ≤ d - n → (d - (m * a1) % d) * H < d ∧
      (m * c) % d = d - (m * a1) % d := by
    intro m hm1 hm2
    set am := (m * a1) % d with ham
    have hamh : (am * h) % d = m := inv_res ha1 (by omega)
    have ham0 : 1 ≤ am := by
      rcases Nat.eq_zero_or_pos am with h0 | h0
      · rw [h0, zero_mul, Nat.zero_mod] at hamh; omega
      · exact h0
    have hamd : am < d := Nat.mod_lt _ (by omega)
    refine ⟨?_, ?_⟩
    · by_contra hge
      push Not at hge
      have := hP3 am ham0 hamd hge
      omega
    · apply mod_cancel (x := am) (Nat.mod_lt _ (by omega)) (by omega)
      rw [Nat.mod_add_mod, show d - am + am = d by omega, Nat.mod_self, ham,
        Nat.add_mod_mod, ← mul_add, hc, Nat.sub_add_cancel ha1d.le, Nat.mul_mod_left]
  constructor
  · rcases Nat.lt_or_ge (d - n) 2 with hX | hX
    · have hX1 : d - n = 1 := by omega
      rw [hX1, one_mul] at hcong ⊢
      rw [Nat.mod_eq_of_lt (by omega)] at hcong
      exact hcong
    · have hcH : c * H < d := by
        have := (hcm 1 le_rfl (by omega)).1
        rwa [one_mul, Nat.mod_eq_of_lt ha1d, ← hc] at this
      -- `m c H < d` for `1 ≤ m ≤ d - n - 1`
      have hind : ∀ m, 1 ≤ m → m + 1 ≤ d - n → m * c * H < d := by
        intro m hm1
        induction m, hm1 using Nat.le_induction with
        | base => intro _; rw [one_mul]; exact hcH
        | succ m hm ih =>
          intro hm2
          have h1 := ih (by omega)
          have h2 : (m + 1) * c < d := by
            have : (m * c + c) * 2 ≤ (m * c + c) * H := Nat.mul_le_mul_left _ hH
            rw [add_mul, add_mul] at this
            rw [add_mul, one_mul]
            omega
          have h3 := hcm (m + 1) (by omega) hm2
          rw [Nat.mod_eq_of_lt h2] at h3
          rw [h3.2]
          exact h3.1
      have h1 := hind (d - n - 1) (by omega) (by omega)
      have h2 : (d - n) * c < d := by
        have : (d - n - 1) * c * 2 ≤ (d - n - 1) * c * H := Nat.mul_le_mul_left _ hH
        have e : (d - n) * c = (d - n - 1) * c + c := by
          rw [← add_one_mul, Nat.sub_add_cancel (by omega)]
        have : c * 2 ≤ c * H := Nat.mul_le_mul_left _ hH
        omega
      rw [Nat.mod_eq_of_lt h2] at hcong
      exact hcong
  · intro hX
    have := (hcm 1 le_rfl (by omega)).1
    rwa [one_mul, Nat.mod_eq_of_lt ha1d, ← hc] at this

/-- `R`-additivity: `[i v]_d + [i' v]_d ≡ [(i + i') v]_d`. -/
lemma res_sub_eq {d v i i' : ℕ} (hd : 0 < d) (hii : i' ≤ i) (hle : (i' * v) % d ≤ (i * v) % d) :
    ((i - i') * v) % d = (i * v) % d - (i' * v) % d := by
  apply mod_cancel (x := (i' * v) % d) (Nat.mod_lt _ hd) (by have := Nat.mod_lt (i * v) hd; omega)
  rw [Nat.sub_add_cancel hle, Nat.mod_mod, n_add, Nat.sub_add_cancel hii]

lemma res_sub_wrap {d v i i' : ℕ} (hd : 0 < d) (hii : i' ≤ i) (hlt : (i * v) % d < (i' * v) % d) :
    ((i - i') * v) % d = (i * v) % d + d - (i' * v) % d := by
  have h1 := Nat.mod_lt (i' * v) hd
  apply mod_cancel (x := (i' * v) % d) (Nat.mod_lt _ hd) (by omega)
  rw [show (i * v) % d + d - (i' * v) % d + (i' * v) % d = (i * v) % d + d by omega,
    Nat.add_mod_right, Nat.mod_mod, n_add, Nat.sub_add_cancel hii]

/-- **Sections 8–9 of the note.** If P1 fails, P3 fails, and some `j` with
`(j-1) H < n_j ≤ j H` has `n_j > h` (P2 fails), we reach a contradiction. -/
theorem no_gap {d H h v : ℕ} (hd : 2 ≤ d) (hH : 2 ≤ H) (hh : Nat.Coprime h d) (hhd : h < d)
    (hv : Nat.Coprime v d) (hhv : (h + v) % d = H % d)
    (hP1 : ∀ i, 1 ≤ i → i < d → ¬ (i * H < (i * h) % d ∧ (i * h) % d ≤ (i + 1) * H))
    (hP3 : ∀ i, 1 ≤ i → i < d → (i - 1) * H < (i * h) % d → (i * h) % d < i * H →
      ∀ a, 1 ≤ a → a < d → d ≤ (d - a) * H → d ≤ (a * h) % d + (i * h) % d)
    {j : ℕ} (hj1 : 1 ≤ j) (hjd : j < d) (hjlo : (j - 1) * H < (j * h) % d)
    (hjhi : (j * h) % d ≤ j * H) (hjh : h < (j * h) % d) : False := by
  have hd0 : 0 < d := by omega
  obtain ⟨a1, ha1d, ha1⟩ := Nat.exists_mul_mod_eq_one_of_coprime hh (by omega)
  have hnmod : ∀ i, (i * h) % d < d := fun i => Nat.mod_lt _ hd0
  have hRmod : ∀ i, (i * v) % d < d := fun i => Nat.mod_lt _ hd0
  have hmulH : ∀ i, 1 ≤ i → (i - 1) * H + H = i * H := fun i hi => by
    rw [← add_one_mul, Nat.sub_add_cancel hi]
  have hhit : ∀ i, 1 ≤ i → i < d → (i - 1) * H < (i * h) % d → (i * h) % d < i * H →
      (d - (i * h) % d) * (d - a1) = i ∧ (2 ≤ d - (i * h) % d → (d - a1) * H < d) :=
    fun i hi1 hid hlo hhi => hit_eq hd hH ha1d ha1 hid (hP3 i hi1 hid hlo hhi)
  have hjlt : (j * h) % d < j * H := lt_of_le_of_ne hjhi (n_ne_mul hv hhv hj1 hjd)
  obtain ⟨hjc, -⟩ := hhit j hj1 hjd hjlo hjlt
  have h1h : (1 * h) % d = h := by rw [one_mul, Nat.mod_eq_of_lt hhd]
  have hj2 : 2 ≤ j := by
    by_contra h0
    have : j = 1 := by omega
    subst this
    rw [h1h] at hjh
    omega
  have ha10 : 1 ≤ a1 := by
    rcases Nat.eq_zero_or_pos a1 with h0 | h0
    · rw [h0, mul_zero, Nat.zero_mod] at ha1; omega
    · exact h0
  have hc1 : 1 ≤ d - a1 := by omega
  have hjdn : (j - 1) * H < d := lt_trans hjlo (hnmod j)
  -- no hit before `j`
  have hnohit : ∀ i, 1 ≤ i → i < j → (i - 1) * H < (i * h) % d → (i * h) % d < i * H →
      False := by
    intro i hi1 hij hlo hhi
    obtain ⟨hic, -⟩ := hhit i hi1 (by omega) hlo hhi
    have h1 : i * H ≤ (j - 1) * H := Nat.mul_le_mul_right H (by omega)
    have h2 : d - (j * h) % d < d - (i * h) % d := by have := hnmod j; omega
    have h3 := Nat.mul_lt_mul_of_pos_right h2 (show 0 < d - a1 by omega)
    rw [hjc, hic] at h3
    omega
  have hh1 : 1 ≤ h := by
    rcases Nat.eq_zero_or_pos h with h0 | h0
    · rw [h0, Nat.coprime_zero_left] at hh; omega
    · exact h0
  have hHh : H < h := by
    by_contra hle
    push Not at hle
    rcases Nat.lt_or_ge h H with hlt | hge
    · exact hnohit 1 le_rfl (by omega) (by rw [h1h]; omega) (by rw [h1h]; omega)
    · exact n_ne_mul hv hhv le_rfl (by omega) (by rw [h1h]; omega)
  -- the points `R_i = [i v]_d`, `1 ≤ i < j`
  have hRgt : ∀ i, 1 ≤ i → i < j → H < (i * v) % d := by
    intro i hi1 hij
    have hiH : i * H ≤ (j - 1) * H := Nat.mul_le_mul_right H (by omega)
    have hmi := hmulH i hi1
    have hR0 := res_ne_zero hv hi1 (show i < d by omega)
    by_contra hle
    push Not at hle
    rcases Nat.lt_or_ge ((i * v) % d) H with hlt | hge
    · have e := m_eq_sub (g := i) hd0 hhv (by omega) (by omega)
      exact hnohit i hi1 hij (by rw [e]; omega) (by rw [e]; omega)
    · have hRH : (i * v) % d = H := by omega
      have e := m_eq_sub (g := i) hd0 hhv (by omega) (by omega)
      rw [hRH] at e
      have hji : ((j - i) * h) % d = (j * h) % d - (i * h) % d := by
        apply mod_cancel (x := (i * h) % d) (hnmod _) (by have := hnmod j; omega)
        rw [Nat.sub_add_cancel (by rw [e]; omega), Nat.mod_mod, n_add,
          Nat.sub_add_cancel hij.le]
      have e1 : (j - i) * H + (i - 1) * H = (j - 1) * H := by
        rw [← add_mul]; congr 1; omega
      have e2 : (j - i + 1) * H + (i - 1) * H = j * H := by
        rw [← add_mul]; congr 1; omega
      apply hP1 (j - i) (by omega) (by omega)
      rw [hji, e]
      constructor <;> omega
  have hRbig : ∀ i, 1 ≤ i → i < j → d ≤ (i * v) % d + H → i + 1 = j ∧ (i * v) % d < i * H := by
    intro i hi1 hij hbig
    have hR0 := res_ne_zero hv hi1 (show i < d by omega)
    have hRd := hRmod i
    rcases Nat.lt_or_ge (i * H) ((i * v) % d) with hlt | hge
    · have e := m_eq_add (g := i) hd0 hhv hlt
      exact absurd ⟨by rw [e]; omega, by rw [e, add_mul, one_mul]; omega⟩ (hP1 i hi1 (by omega))
    · have hne : (i * v) % d ≠ i * H := by
        intro heq
        have hz : (i * h) % d = 0 := by
          apply mod_cancel (x := (i * v) % d) (hnmod _) hd0
          rw [res_split hhv, zero_add, heq]
        exact res_ne_zero hh hi1 (by omega) hz
      have hlt : (i * v) % d < i * H := lt_of_le_of_ne hge hne
      refine ⟨?_, hlt⟩
      have h1 : (j - 1) * H < (i + 1) * H := by rw [add_mul, one_mul]; omega
      have h2 := Nat.lt_of_mul_lt_mul_right h1
      omega
  by_cases hexc : (( j - 1) * v) % d + H < d
  · -- no exception: `j - 1` points pairwise `H + 1` apart in `[H + 1, d - H - 1]`
    have hall : ∀ i, 1 ≤ i → i < j → H < (i * v) % d ∧ (i * v) % d + H < d := by
      intro i hi1 hij
      refine ⟨hRgt i hi1 hij, ?_⟩
      by_contra hge
      push Not at hge
      have := (hRbig i hi1 hij hge).1
      have : i = j - 1 := by omega
      subst this
      omega
    have hsep : ∀ i i', 1 ≤ i' → i' < i → i < j →
        H < (i * v) % d - (i' * v) % d ∨ H < (i' * v) % d - (i * v) % d := by
      intro i i' hi' hii hij
      obtain ⟨g1, g2⟩ := hall (i - i') (by omega) (by omega)
      rcases le_or_gt ((i' * v) % d) ((i * v) % d) with hle | hlt
      · left; rw [← res_sub_eq hd0 hii.le hle]; exact g1
      · right
        have := res_sub_wrap hd0 hii.le hlt
        omega
    obtain ⟨K, hK⟩ : ∃ K, K = (d - H - 1) / (H + 1) := ⟨_, rfl⟩
    have hmaps : Set.MapsTo (fun i => ((i * v) % d - (H + 1)) / (H + 1)) (Icc 1 (j - 1) : Finset ℕ)
        (range K) := by
      intro i hi
      rw [coe_Icc, Set.mem_Icc] at hi
      rw [coe_range, Set.mem_Iio]
      obtain ⟨g1, g2⟩ := hall i hi.1 (by omega)
      show ((i * v) % d - (H + 1)) / (H + 1) < K
      have e : ((i * v) % d - (H + 1)) / (H + 1) + 1 = ((i * v) % d - (H + 1) + (H + 1)) / (H + 1) :=
        (Nat.add_div_right _ (by omega)).symm
      have : ((i * v) % d - (H + 1) + (H + 1)) / (H + 1) ≤ (d - H - 1) / (H + 1) :=
        Nat.div_le_div_right (show (i * v) % d - (H + 1) + (H + 1) ≤ d - H - 1 by omega)
      rw [← hK] at this
      omega
    have hinj : Set.InjOn (fun i => ((i * v) % d - (H + 1)) / (H + 1)) (Icc 1 (j - 1) : Finset ℕ) := by
      intro i hi i' hi' heq
      rw [coe_Icc, Set.mem_Icc] at hi hi'
      simp only at heq
      have hc1 := hall i hi.1 (by omega)
      have hc2 := hall i' hi'.1 (by omega)
      have e1 := Nat.div_add_mod ((i * v) % d - (H + 1)) (H + 1)
      have e2 := Nat.div_add_mod ((i' * v) % d - (H + 1)) (H + 1)
      have r1 := Nat.mod_lt ((i * v) % d - (H + 1)) (show 0 < H + 1 by omega)
      have r2 := Nat.mod_lt ((i' * v) % d - (H + 1)) (show 0 < H + 1 by omega)
      rw [heq] at e1
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · rcases hsep i' i hi.1 hlt (by omega) with h | h <;> omega
      · rcases hsep i i' hi'.1 hlt (by omega) with h | h <;> omega
    have hcard := card_le_card_of_injOn _ hmaps hinj
    rw [Nat.card_Icc, card_range] at hcard
    have hjK : (j - 1) * (H + 1) ≤ d - H - 1 :=
      (Nat.le_div_iff_mul_le (by omega)).1 (by omega)
    have hx : d - (j * h) % d ≤ j := by
      calc d - (j * h) % d ≤ (d - (j * h) % d) * (d - a1) := Nat.le_mul_of_pos_right _ (by omega)
        _ = j := hjc
    have e : (j - 1) * (H + 1) + (H + 1) = j * H + j := by
      rw [← add_one_mul, Nat.sub_add_cancel hj1, mul_add, mul_one]
    omega
  · -- the exception `R_{j-1} ≥ d - H` (Section 9)
    push Not at hexc
    obtain ⟨-, hRj1⟩ := hRbig (j - 1) (by omega) (by omega) hexc
    obtain ⟨l, hl⟩ : ∃ l, l = d - ((j - 1) * v) % d := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, b = j * H - (j * h) % d := ⟨_, rfl⟩
    have hmj := hmulH j hj1
    have hl1 : 1 ≤ l := by have := hRmod (j - 1); omega
    have hlH : l ≤ H := by omega
    have hjH : d < j * H := by
      have := hmulH j hj1; omega
    -- `j ≥ 3`
    have hj3 : 3 ≤ j := by
      by_contra h0
      have hj : j = 2 := by omega
      subst hj
      have h2d : (2 * h) % d = 2 * h - d := by
        rw [show 2 * h = (2 * h - d) + d by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
        omega
      rw [h2d] at hjh
      omega
    have h2H : 2 * H < d := by
      have : 2 * H ≤ (j - 1) * H := Nat.mul_le_mul_right H (by omega)
      omega
    -- `R_j = b`
    have hRj : (j * v) % d = b := by
      apply mod_cancel (x := (j * h) % d) (hRmod _) (by omega)
      rw [add_comm, res_split hhv, hb, Nat.sub_add_cancel hjhi]
    -- `R_1 = b + l`
    have hR1 : (1 * v) % d = b + l := by
      apply mod_cancel (x := ((j - 1) * v) % d) (hRmod _) (by omega)
      rw [add_comm, n_add, Nat.sub_add_cancel hj1, hRj, hl,
        show b + (d - ((j - 1) * v) % d) + ((j - 1) * v) % d = b + d by
          have := hRmod (j - 1); omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    -- `R_1 = H + d - h`
    have hR1' : (1 * v) % d = H + d - h := by
      apply mod_cancel (x := h) (hRmod _) (by omega)
      rw [add_comm, ← h1h, res_split hhv, h1h, one_mul, Nat.mod_eq_of_lt (by omega),
        show H + d - h + h = H + d by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    -- `j (d - h) = d + (d - n_j)`
    have hW : j * (d - h) = d + (d - (j * h) % d) := by
      have hmod : (j * (d - h)) % d = d - (j * h) % d := by
        apply mod_cancel (x := (j * h) % d) (Nat.mod_lt _ hd0) (by omega)
        rw [Nat.mod_add_mod, Nat.add_mod_mod, ← mul_add, Nat.sub_add_cancel hhd.le,
          Nat.mul_mod_left, show d - (j * h) % d + (j * h) % d = d by have := hnmod j; omega,
          Nat.mod_self]
      have e := Nat.div_add_mod (j * (d - h)) d
      rw [hmod] at e
      obtain ⟨Q, hQ⟩ : ∃ Q, Q = j * (d - h) / d := ⟨_, rfl⟩
      rw [← hQ] at e
      have hw1 : d - h ≤ j * (d - h) := Nat.le_mul_of_pos_left _ (by omega)
      have hw2 : j * (d - h) < j * H := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      have hjH2 : j * H < 2 * d := by omega
      have hnj := hnmod j
      have hq1 : 1 ≤ Q := by
        by_contra h0
        have : Q = 0 := by omega
        rw [this, mul_zero, zero_add] at e
        omega
      have hq2 : Q < 2 := by
        by_contra h0
        have : d * 2 ≤ d * Q := Nat.mul_le_mul_left d (by omega)
        omega
      have : Q = 1 := by omega
      rw [this, mul_one] at e
      omega
    have hjv : j * (b + l) = 2 * d + b := by
      rw [← hR1, hR1', show H + d - h = H + (d - h) by omega, mul_add, hW]
      have := hnmod j
      omega
    have hRk : ∀ k, (k * v) % d = (k * (b + l)) % d := fun k => by
      rw [← hR1, one_mul, Nat.mul_mod_mod]
    obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' j
    · -- `j = 2k`: `R_k = b/2 < H`
      subst hk
      have hP : 2 * (k * (b + l)) = 2 * d + b := by rw [← hjv]; ring
      have hkv : (k * v) % d = k * (b + l) - d := by
        rw [hRk, show k * (b + l) = (k * (b + l) - d) + d by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
        omega
      have := hRgt k (by omega) (by omega)
      omega
    · -- `j = 2k + 1`: `R_k = d - l/2 ≥ d - H`
      subst hk
      have hP : 2 * (k * (b + l)) + l = 2 * d := by
        have : (2 * k + 1) * (b + l) = 2 * (k * (b + l)) + b + l := by ring
        omega
      have hkv : (k * v) % d = k * (b + l) := by
        rw [hRk, Nat.mod_eq_of_lt (by omega)]
      have := hRbig k (by omega) (by omega) (by omega)
      omega

end Gap

/-! ### `Φ_pq` for `q ≡ 1 (mod p)` and the sampled sum up to `d q + 1` -/

section Sample

variable {p q r s : ℕ}

lemma mod_add_q_plus {p q x : ℕ} (hp : 2 ≤ p) (hq : q % p = 1) :
    (x + q) % p = 1 ↔ x % p = 0 := by
  rw [Nat.add_mod, hq]
  have hx := Nat.mod_lt x (by omega : 0 < p)
  rcases Nat.lt_or_ge (x % p + 1) p with h | h
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [show x % p + 1 = p by omega, Nat.mod_self]; omega

/-- **`Φ_pq` for `q ≡ 1 (mod p)`, below `pq`:** `1` where `N ≡ 0 (mod p)`, `-1` where
`N mod q ≡ 1 (mod p)`. -/
lemma apq_plus (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hq1 : q % p = 1) {N : ℕ}
    (hN : N < p * q) :
    (cyclotomic (p * q) ℤ).coeff N
      = (if N % p = 0 then 1 else 0) - (if N % q % p = 1 then 1 else 0) := by
  rw [apq_sum hp hq hpq hN]
  have hterm : ∀ j, e p (q * j + N % q)
      = (fun j => if (q * j + N % q) % p = 1 then (1 : ℤ) else 0) (j + 1)
        - (fun j => if (q * j + N % q) % p = 1 then (1 : ℤ) else 0) j := by
    intro j
    simp only [e]
    rw [show q * (j + 1) + N % q = (q * j + N % q) + q by ring]
    simp only [mod_add_q_plus hp.two_le hq1]
  rw [sum_congr rfl fun j _ => hterm j,
    sum_range_sub (fun j => if (q * j + N % q) % p = 1 then (1 : ℤ) else 0)]
  simp only [mul_zero, zero_add]
  rw [show q * (N / q + 1) + N % q = N + q by
      rw [mul_add, mul_one]; have := Nat.div_add_mod N q; omega]
  simp only [mod_add_q_plus hp.two_le hq1]

/-- `N mod p` from the block `N / q` and the remainder `N mod q`, for `q ≡ 1 (mod p)`. -/
lemma mod_block {p q N : ℕ} (hq1 : q % p = 1) : N % p = (N / q + N % q) % p := by
  conv_lhs => rw [← Nat.div_add_mod N q]
  rw [Nat.add_mod, Nat.mul_mod, hq1, one_mul, Nat.mod_mod, ← Nat.add_mod]

/-- The sampled sum for `d (p-1) ≤ y = k + d z ≤ d q + 1`: a window of `p - z` values of
`Φ_pqrs`, plus `Φ_pqrs(y - dq)` once `y ≥ d q`. -/
lemma sample_gen (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (hpq : p < q)
    (hqr : q < r) (hrs : r < s) {d k z : ℕ} (hd : 2 ≤ d) (hzp : z < p)
    (hy1 : d * (p - 1) ≤ k + d * z) (hy2 : k + d * z ≤ d * q + 1) :
    ∑ i ∈ range (k + 1), (cyclotomic (p * q * r * s) ℤ).coeff i *
        (if d ∣ (k + d * z - i) then (psi (p * q * r * s)).coeff ((k + d * z - i) / d) else 0)
      = - ∑ u ∈ Ico z p, (cyclotomic (p * q * r * s) ℤ).coeff (k + d * z - d * u)
        + (if d * q ≤ k + d * z then (cyclotomic (p * q * r * s) ℤ).coeff (k + d * z - d * q)
          else 0) := by
  rw [sum_line (by omega)]
  set y := k + d * z with hy
  have hd0 : 0 < d := by omega
  have hyq : y / d ≤ q := by
    rw [Nat.div_le_iff_le_mul_add_pred hd0]; omega
  have hpy : p ≤ y / d + 1 := by
    have : p - 1 ≤ y / d := (Nat.le_div_iff_mul_le hd0).2 (by rw [mul_comm]; exact hy1)
    omega
  rw [← sum_Ico_consecutive _ hzp.le hpy, ← sum_neg_distrib]
  congr 1
  · refine sum_congr rfl fun u hu => ?_
    rw [mem_Ico] at hu
    rw [psi_M_lt_q hp hq hr hs hpq hqr hrs (by omega), if_pos hu.2]
    ring
  · have hterm : ∀ u ∈ Ico p (y / d + 1),
        (cyclotomic (p * q * r * s) ℤ).coeff (y - d * u) * (psi (p * q * r * s)).coeff u
          = if u = q then (cyclotomic (p * q * r * s) ℤ).coeff (y - d * q) else 0 := by
      intro u hu
      rw [mem_Ico] at hu
      by_cases huq : u = q
      · rw [if_pos huq, huq, psi_M_q hp hq hr hs hpq hqr hrs, mul_one]
      · rw [if_neg huq, psi_M_lt_q hp hq hr hs hpq hqr hrs (by omega), if_neg (by omega),
          mul_zero]
    rw [sum_congr rfl hterm, sum_ite_eq']
    congr 1
    rw [mem_Ico, eq_iff_iff]
    constructor
    · intro h
      have : q ≤ y / d := by omega
      have := (Nat.le_div_iff_mul_le hd0).1 this
      rw [mul_comm]; exact this
    · intro h
      have h' : q * d ≤ y := by rw [mul_comm]; exact h
      have := (Nat.le_div_iff_mul_le hd0).2 h'
      constructor <;> omega

end Sample

/-- **From a sampled window of size two to non-flatness**, any step `d`. -/
theorem not_flat_of_window {p q r s t d k z : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (ht : t.Prime) (hpq : p < q) (hqr : q < r) (hrs : r < s) (hd2 : 2 ≤ d)
    (hdp : d + 2 ≤ p) (hdr : d * q < r)
    (hE : d * (psi (p * q * r * s)).natDegree + 1 < p * q * r * s)
    (hdt : (d * t) % (p * q * r * s) = 1 ∨ (d * t) % (p * q * r * s) = p * q * r * s - 1)
    (hzp : z < p) (hy1 : d * (p - 1) ≤ k + d * z) (hy2 : k + d * z ≤ d * q + 1) (hkr : k < r)
    (hF : 2 ≤ |- ∑ u ∈ Ico z p, (cyclotomic (p * q) ℤ).coeff (k + d * z - d * u)
        + (if d * q ≤ k + d * z then (cyclotomic (p * q) ℤ).coeff (k + d * z - d * q) else 0)|) :
    ¬ ∀ x, |(cyclotomic (p * q * r * s * t) ℤ).coeff x| ≤ 1 := by
  intro hflat
  have hp2 := hp.two_le
  have hsum := sample_gen hp hq hr hs hpq hqr hrs (k := k) hd2 hzp hy1 hy2
  have hlow : ∑ u ∈ Ico z p, (cyclotomic (p * q * r * s) ℤ).coeff (k + d * z - d * u)
      = ∑ u ∈ Ico z p, (cyclotomic (p * q) ℤ).coeff (k + d * z - d * u) := by
    refine sum_congr rfl fun u hu => ?_
    rw [mem_Ico] at hu
    have : d * z ≤ d * u := Nat.mul_le_mul_left d hu.1
    exact aM_lt_r hp hq hr hs hpq hqr hrs (by omega)
  have hlast : (if d * q ≤ k + d * z then (cyclotomic (p * q * r * s) ℤ).coeff (k + d * z - d * q)
      else 0) = (if d * q ≤ k + d * z then (cyclotomic (p * q) ℤ).coeff (k + d * z - d * q)
      else 0) := by
    split_ifs with h
    · exact aM_lt_r hp hq hr hs hpq hqr hrs (by omega)
    · rfl
  rw [hlow, hlast] at hsum
  have hM : 2 ≤ p * q * r * s :=
    le_trans (two_le_mul3 hp hq hr) (Nat.le_mul_of_pos_right _ hs.pos)
  have hp5 : 5 ≤ p := by
    by_contra h0
    push Not at h0
    have h4 : p = 4 := by omega
    rw [h4] at hp
    norm_num at hp
  obtain ⟨hEq, -⟩ := E_bounds hp hq hr hs hp5 hpq hqr hrs
  have hqE : q + 1 ≤ (psi (p * q * r * s)).natDegree := by
    have : q * 3 ≤ q * (r * s) :=
      Nat.mul_le_mul_left q (le_trans (by omega : 3 ≤ r) (Nat.le_mul_of_pos_right _ hs.pos))
    rw [← mul_assoc] at this
    omega
  have hdqE : d * (q + 1) ≤ d * (psi (p * q * r * s)).natDegree := Nat.mul_le_mul_left d hqE
  have hdq1 : d * (q + 1) = d * q + d := by ring
  have hdiv : ¬ t ∣ p * q * r * s := by
    intro hdvd
    have hts : t ≤ s := by
      rcases (Nat.Prime.dvd_mul ht).1 hdvd with h | h
      · rcases (Nat.Prime.dvd_mul ht).1 h with h | h
        · rcases (Nat.Prime.dvd_mul ht).1 h with h | h
          · rw [(Nat.prime_dvd_prime_iff_eq ht hp).1 h]; omega
          · rw [(Nat.prime_dvd_prime_iff_eq ht hq).1 h]; omega
        · rw [(Nat.prime_dvd_prime_iff_eq ht hr).1 h]; omega
      · rw [(Nat.prime_dvd_prime_iff_eq ht hs).1 h]
    have h1 : d * t ≤ p * s := Nat.mul_le_mul (by omega) hts
    have h2 : 2 * (p * s) ≤ p * q * r * s := by
      have : 2 ≤ q * r := le_trans hq.two_le (Nat.le_mul_of_pos_right _ hr.pos)
      calc 2 * (p * s) ≤ (q * r) * (p * s) := Nat.mul_le_mul_right _ this
        _ = p * q * r * s := by ring
    have h3 : 4 ≤ d * t := Nat.mul_le_mul hd2 ht.two_le
    rw [Nat.mod_eq_of_lt (by omega)] at hdt
    omega
  -- `t > deg ψ`
  have htM : p * q * r * s - 1 ≤ d * t := by
    rcases hdt with h | h
    · by_contra hlt
      push Not at hlt
      rw [Nat.mod_eq_of_lt (by omega)] at h
      have := Nat.mul_le_mul hd2 ht.two_le
      omega
    · rw [← h]; exact Nat.mod_le _ _
  have htE : (psi (p * q * r * s)).natDegree < t := by
    by_contra h0
    push Not at h0
    have := Nat.mul_le_mul_left d h0
    omega
  rcases hdt with h1 | h1
  · have hc := coeff_inv_one hM ht hdiv h1 (by omega) k z (by omega) (by omega)
    have := hflat (t * k + z)
    rw [hc, abs_neg, hsum] at this
    linarith
  · have hc := coeff_inv_neg hM ht hdiv h1 (by omega) k z (by omega) (by omega) (by omega)
      (by omega)
    have := hflat (t * k + ((psi (p * q * r * s)).natDegree - z))
    rw [hc, hsum] at this
    linarith

/-! ### The three witnesses -/

section Witness

variable {p q : ℕ}

/-- The window value at `y = k + d z`, in terms of `Φ_pq`. -/
noncomputable def Fw (p q d y z : ℕ) : ℤ :=
  - ∑ u ∈ Ico z p, (cyclotomic (p * q) ℤ).coeff (y - d * u)
    + (if d * q ≤ y then (cyclotomic (p * q) ℤ).coeff (y - d * q) else 0)

lemma q_mod_of_H {H : ℕ} (hp : 2 ≤ p) (hH : q = H * p + 1) : q % p = 1 := by
  rw [hH, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

/-- `d ∣ n p + i` for `n = [i h]_d`, `h ≡ -p⁻¹`. -/
lemma dvd_np {d h i : ℕ} (hph : (p * h + 1) % d = 0) : d ∣ (i * h) % d * p + i := by
  apply Nat.dvd_of_mod_eq_zero
  have h1 : (i * h) % d * p + i ≡ i * h * p + i [MOD d] :=
    (Nat.ModEq.mul_right p (Nat.mod_modEq (i * h) d)).add_right i
  unfold Nat.ModEq at h1
  rw [h1, show i * h * p + i = i * (p * h + 1) by ring, Nat.mul_mod, hph, mul_zero, Nat.zero_mod]

/-- A coefficient with `N ≢ 0 (mod p)` is at most `0`. -/
lemma f_nonpos (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hq1 : q % p = 1) {N : ℕ}
    (hN : N < p * q) (h0 : N % p ≠ 0) : (cyclotomic (p * q) ℤ).coeff N ≤ 0 := by
  rw [apq_plus hp hq hpq hq1 hN, if_neg h0]
  split_ifs <;> norm_num

/-- `N mod p` at an index with `N mod q ≡ 1 (mod p)`. -/
lemma mod_of_neg_index {N : ℕ} (hq1 : q % p = 1) (h1 : N % q % p = 1) (hc : N / q + 1 < p) :
    N % p = N / q + 1 := by
  rw [mod_block hq1, ← Nat.add_mod_mod, h1, Nat.mod_eq_of_lt hc]

/-- **P1.** If `i H < n_i ≤ (i+1) H`, row `d q - n_i p - i` at `y = d q` gives `U ≤ -2`. -/
lemma wit_P1 (hp : p.Prime) (hq : q.Prime) (hpq : p < q) {d H h i : ℕ} (hd2 : 2 ≤ d)
    (hdp : d + 2 ≤ p) (hH : q = H * p + 1) (hph : (p * h + 1) % d = 0) (hi1 : 1 ≤ i)
    (hid : i < d) (hlo : i * H < (i * h) % d) (hhi : (i * h) % d ≤ (i + 1) * H) :
    ∃ k z, z < p ∧ d * (p - 1) ≤ k + d * z ∧ k + d * z ≤ d * q + 1 ∧ k < d * q ∧
      2 ≤ |Fw p q d (k + d * z) z| := by
  have hp2 := hp.two_le
  have hq1 := q_mod_of_H hp2 hH
  obtain ⟨e, he⟩ := dvd_np (i := i) hph
  obtain ⟨n, hn⟩ : ∃ n, n = (i * h) % d := ⟨_, rfl⟩
  rw [← hn] at hlo hhi he
  have hnd : n < d := by rw [hn]; exact Nat.mod_lt _ (by omega)
  have hH1 : 1 ≤ H := by
    rcases Nat.eq_zero_or_pos H with h0 | h0
    · rw [h0, zero_mul, zero_add] at hH; omega
    · exact h0
  have hiH : H ≤ i * H := Nat.le_mul_of_pos_left H hi1
  have hnp : 2 * p ≤ n * p := Nat.mul_le_mul_right p (by omega)
  have he2 : 2 ≤ e := by
    by_contra h0
    have : d * e ≤ d * 1 := Nat.mul_le_mul_left d (by omega)
    omega
  have hep : e < p := by
    have h1 : n * p ≤ (d - 1) * p := Nat.mul_le_mul_right p (by omega)
    have h2 : (d - 1) * p + (d - 1) < d * p := by
      obtain ⟨D, rfl⟩ : ∃ D, d = D + 1 := ⟨d - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      rw [add_mul, one_mul]; omega
    by_contra h0
    push Not at h0
    have := Nat.mul_le_mul_left d h0
    omega
  have hdeq : d * e ≤ d * q := Nat.mul_le_mul_left d (by omega)
  have hde0 : 0 < d * e := Nat.mul_pos (by omega) (by omega)
  refine ⟨d * q - d * e, e, hep, ?_, ?_, ?_, ?_⟩
  · rw [Nat.sub_add_cancel hdeq]; exact Nat.mul_le_mul_left d (by omega)
  · omega
  · omega
  rw [Nat.sub_add_cancel hdeq]
  have hpq2 : d * q < p * q := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  -- the term at `u = e`
  obtain ⟨c, hc⟩ : ∃ c, c + i + 1 = d := ⟨d - i - 1, by omega⟩
  obtain ⟨m, hm⟩ : ∃ m, m + n = (i + 1) * H := ⟨(i + 1) * H - n, by omega⟩
  have hmH : m < H := by rw [add_mul, one_mul] at hm; omega
  have hN : d * q - d * e = q * c + (m * p + 1) := by
    have e1 : q * c + (m * p + 1) + (n * p + i) = d * q := by
      rw [← hc, hH]
      have : m * p + n * p = (i + 1) * H * p := by rw [← add_mul, hm]
      nlinarith
    omega
  have hw : m * p + 1 < q := by
    have : m * p < H * p := Nat.mul_lt_mul_of_pos_right hmH (by omega)
    omega
  have hfe : (cyclotomic (p * q) ℤ).coeff (d * q - d * e) = -1 := by
    rw [apq_plus hp hq hpq.ne hq1 (by omega)]
    have hmq : (d * q - d * e) % q = m * p + 1 := by
      rw [hN, Nat.mul_add_mod, Nat.mod_eq_of_lt hw]
    have hmp : (d * q - d * e) % p = c + 1 := by
      have e2 : d * q - d * e = p * (c * H + m) + (c + 1) := by
        rw [hN, hH]; ring
      rw [e2, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [hmq, hmp, if_neg (by omega), Nat.add_mod, Nat.mul_mod_left, zero_add,
      Nat.mod_mod, Nat.mod_eq_of_lt hp.one_lt, if_pos rfl]
    norm_num
  -- the other terms are `≤ 0`
  have hrest : ∀ u ∈ Ico (e + 1) p, (cyclotomic (p * q) ℤ).coeff (d * q - d * u) ≤ 0 := by
    intro u hu
    rw [mem_Ico] at hu
    have hdu : d * u ≤ d * q := Nat.mul_le_mul_left d (by omega)
    apply f_nonpos hp hq hpq.ne hq1 (by omega)
    intro h0
    rw [← Nat.mul_sub] at h0
    have h1 : p ∣ d * (q - u) := Nat.dvd_of_mod_eq_zero h0
    rcases (Nat.Prime.dvd_mul hp).1 h1 with h | h
    · exact absurd (Nat.le_of_dvd (by omega) h) (by omega)
    · have h2 : p ∣ q - 1 := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq (by
        rw [hq1, Nat.mod_eq_of_lt hp.one_lt]))
      have h3 : p ∣ (q - 1) - (q - u) := Nat.dvd_sub h2 h
      rw [show q - 1 - (q - u) = u - 1 by omega] at h3
      exact absurd (Nat.le_of_dvd (by omega) h3) (by omega)
  have hsum : ∑ u ∈ Ico e p, (cyclotomic (p * q) ℤ).coeff (d * q - d * u) ≤ -1 := by
    rw [sum_eq_sum_Ico_succ_bot hep, hfe]
    have := sum_nonpos hrest
    linarith
  unfold Fw
  rw [if_pos le_rfl, Nat.sub_self, cyclotomic_coeff_zero ℤ (by nlinarith)]
  have : 2 ≤ - ∑ u ∈ Ico e p, (cyclotomic (p * q) ℤ).coeff (d * q - d * u) + 1 := by linarith
  exact le_trans this (le_abs_self _)

/-- **P2.** If every `i` with `(i-1) H < n_i ≤ i H` has `n_i ≤ h`, row `(d H - h) p` at
`y = d q + 1` gives `U ≥ 2`. -/
lemma wit_P2 (hp : p.Prime) (hq : q.Prime) (hpq : p < q) {d H h : ℕ} (hd2 : 2 ≤ d)
    (hdp : d + 2 ≤ p) (hH : q = H * p + 1) (hph : (p * h + 1) % d = 0) (hhd : h < d)
    (hP2 : ∀ i, 1 ≤ i → i < d → (i - 1) * H < (i * h) % d → (i * h) % d ≤ i * H →
      (i * h) % d ≤ h) :
    ∃ k z, z < p ∧ d * (p - 1) ≤ k + d * z ∧ k + d * z ≤ d * q + 1 ∧ k < d * q ∧
      2 ≤ |Fw p q d (k + d * z) z| := by
  have hp2 := hp.two_le
  have hq1 := q_mod_of_H hp2 hH
  have hH1 : 1 ≤ H := by
    rcases Nat.eq_zero_or_pos H with h0 | h0
    · rw [h0, zero_mul, zero_add] at hH; omega
    · exact h0
  obtain ⟨α, hα⟩ := Nat.dvd_of_mod_eq_zero hph
  have hαp : α + 1 < p := by
    have h1 : p * h ≤ p * (d - 1) := Nat.mul_le_mul_left p (by omega)
    have h2 : p * (d - 1) + 1 < d * (p - 1) := by
      obtain ⟨D, rfl⟩ : ∃ D, d = D + 1 := ⟨d - 1, by omega⟩
      obtain ⟨P, rfl⟩ : ∃ P, p = P + 1 := ⟨p - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      nlinarith
    by_contra h0
    push Not at h0
    have := Nat.mul_le_mul_left d (show p - 1 ≤ α by omega)
    omega
  have hdq1 : d * (α + 1) ≤ d * q + 1 := by
    have := Nat.mul_le_mul_left d (show α + 1 ≤ q by omega); omega
  have hdp1 : d * (p - 1) ≤ d * q := Nat.mul_le_mul_left d (by omega)
  have hpq2 : d * q < p * q := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have hdα : d * (α + 1) = p * h + 1 + d := by rw [mul_add, mul_one, ← hα]
  refine ⟨d * q + 1 - d * (α + 1), α + 1, hαp, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega
  rw [Nat.sub_add_cancel hdq1]
  -- the term at `u = α + 1`: a multiple of `p`
  have hN0 : d * q + 1 - d * (α + 1) = p * (d * H - h) := by
    have hdH : h ≤ d * H := le_trans hhd.le (Nat.le_mul_of_pos_right d hH1)
    have e1 : p * (d * H - h) + p * h = d * (H * p) := by
      rw [← mul_add, Nat.sub_add_cancel hdH]; ring
    have e2 : d * q = d * (H * p) + d := by rw [hH]; ring
    omega
  have hf0 : (cyclotomic (p * q) ℤ).coeff (d * q + 1 - d * (α + 1)) = 1 := by
    rw [apq_plus hp hq hpq.ne hq1 (by omega)]
    have hm0 : (d * q + 1 - d * (α + 1)) % p = 0 := by rw [hN0, Nat.mul_mod_right]
    rw [hm0, if_pos rfl, if_neg]
    · norm_num
    intro h1
    have hc : (d * q + 1 - d * (α + 1)) / q < d := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
    have := mod_of_neg_index hq1 h1 (by omega)
    rw [hm0] at this
    exact Nat.succ_ne_zero _ this.symm
  -- the other terms are `≥ 0`
  have hrest : ∀ u ∈ Ico (α + 1 + 1) p, 0 ≤ (cyclotomic (p * q) ℤ).coeff (d * q + 1 - d * u) := by
    intro u hu
    rw [mem_Ico] at hu
    have hdu : d * (α + 2) ≤ d * u := Nat.mul_le_mul_left d (by omega)
    have hdu2 : d * u ≤ d * (p - 1) := Nat.mul_le_mul_left d (by omega)
    have hdα2 : d * (α + 2) = d * (α + 1) + d := by ring
    set N := d * q + 1 - d * u with hNdef
    have hNdq : N < d * q := by omega
    rw [apq_plus hp hq hpq.ne hq1 (by omega)]
    suffices hs : ¬ N % q % p = 1 by
      rw [if_neg hs]; split_ifs <;> norm_num
    intro h1
    obtain ⟨c, hcdef⟩ : ∃ c, c = N / q := ⟨_, rfl⟩
    obtain ⟨a, hadef⟩ : ∃ a, a = N % q / p := ⟨_, rfl⟩
    have hNq := Nat.div_add_mod N q
    have hwp := Nat.div_add_mod (N % q) p
    rw [← hcdef] at hNq
    rw [← hadef, h1] at hwp
    have hwq := Nat.mod_lt N (show 0 < q by omega)
    have haH : a < H := by
      have h2 : p * a + 1 < H * p + 1 := by rw [← hH]; omega
      have : p * a < p * H := by rw [mul_comm p H]; omega
      exact Nat.lt_of_mul_lt_mul_left this
    have hcd : c < d := by
      by_contra h0
      push Not at h0
      have := Nat.mul_le_mul_left q h0
      rw [mul_comm q d] at this
      omega
    obtain ⟨c', hcc⟩ : ∃ c', c + c' = d := ⟨d - c, by omega⟩
    have hc'1 : 1 ≤ c' := by omega
    have hc'H : H ≤ c' * H := Nat.le_mul_of_pos_left H hc'1
    -- `d u = b p + c'` with `b = c' H - a`
    obtain ⟨b, hbdef⟩ : ∃ b, b + a = c' * H := ⟨c' * H - a, by omega⟩
    have hdu' : d * u = b * p + c' := by
      have e1 : N + d * u = d * q + 1 := by omega
      have e2 : d * q = q * c + q * c' := by rw [← mul_add, hcc, mul_comm]
      have e3 : q * c' = (b + a) * p + c' := by rw [hbdef, hH]; ring
      have e4 : (b + a) * p = b * p + p * a := by ring
      omega
    have hb1 : 1 ≤ b := by
      have : (c' - 1) * H + H = c' * H := by rw [← add_one_mul, Nat.sub_add_cancel hc'1]
      omega
    have hbd : b < d := by
      have h1 : b * p < d * p := by
        have : d * (p - 1) + d = d * p := by
          rw [← mul_add_one, Nat.sub_add_cancel (by omega)]
        omega
      exact Nat.lt_of_mul_lt_mul_right h1
    -- `n_{c'} = b`
    have hcong : (c' * h) % d = b := by
      have e1 : (b + b * p * h) % d = 0 := by
        rw [show b + b * p * h = b * (p * h + 1) by ring, Nat.mul_mod, hph, mul_zero,
          Nat.zero_mod]
      have e2 : (c' * h + b * p * h) % d = 0 := by
        rw [show c' * h + b * p * h = h * (b * p + c') by ring, ← hdu', mul_left_comm,
          Nat.mul_mod_right]
      have : b ≡ c' * h [MOD d] := Nat.ModEq.add_right_cancel' (b * p * h) (by
        unfold Nat.ModEq; rw [e1, e2])
      unfold Nat.ModEq at this
      rw [← this, Nat.mod_eq_of_lt hbd]
    have hc'd : c' < d := by
      by_contra h0
      have : c' = d := by omega
      rw [this, Nat.mul_mod_right] at hcong
      omega
    have hlo : (c' - 1) * H < (c' * h) % d := by
      have : (c' - 1) * H + H = c' * H := by rw [← add_one_mul, Nat.sub_add_cancel hc'1]
      omega
    have hle := hP2 c' hc'1 hc'd hlo (by omega)
    rw [hcong] at hle
    have : h * p < b * p := by
      have : p * h = h * p := mul_comm p h
      omega
    have := Nat.lt_of_mul_lt_mul_right this
    omega
  have hsum : 1 ≤ ∑ u ∈ Ico (α + 1) p, (cyclotomic (p * q) ℤ).coeff (d * q + 1 - d * u) := by
    rw [sum_eq_sum_Ico_succ_bot hαp, hf0]
    have := sum_nonneg hrest
    linarith
  unfold Fw
  have hf1 : (cyclotomic (p * q) ℤ).coeff 1 = -1 := by
    rw [apq_plus hp hq hpq.ne hq1 (by nlinarith), Nat.mod_eq_of_lt hp.one_lt,
      Nat.mod_eq_of_lt (show 1 < q by omega), Nat.mod_eq_of_lt hp.one_lt]
    norm_num
  rw [if_pos (by omega), show d * q + 1 - d * q = 1 by omega, hf1]
  have : 2 ≤ -(- ∑ u ∈ Ico (α + 1) p, (cyclotomic (p * q) ℤ).coeff (d * q + 1 - d * u) + -1) := by
    linarith
  exact le_trans this (neg_le_abs _)

/-- **P3.** For a hit `i` and `1 ≤ a` with `d ≤ (d - a) H` and `[a h]_d + n_i < d`, the window
from `(a-1) q + b p + 1` to `(a+i-1) q + 1`, `b = i H - n_i`, gives `U ≤ -2`. -/
lemma wit_P3 (hp : p.Prime) (hq : q.Prime) (hpq : p < q) {d H h i a : ℕ} (hd2 : 2 ≤ d)
    (hdp : d + 2 ≤ p) (hH : q = H * p + 1) (hph : (p * h + 1) % d = 0) (hi1 : 1 ≤ i)
    (hid : i < d) (hlo : (i - 1) * H < (i * h) % d) (hhi : (i * h) % d < i * H) (ha1 : 1 ≤ a)
    (had : a < d) (haH : d ≤ (d - a) * H) (hgap : (a * h) % d + (i * h) % d < d) :
    ∃ k z, z < p ∧ d * (p - 1) ≤ k + d * z ∧ k + d * z ≤ d * q + 1 ∧ k < d * q ∧
      2 ≤ |Fw p q d (k + d * z) z| := by
  have hp2 := hp.two_le
  have hq1 := q_mod_of_H hp2 hH
  obtain ⟨e0, he0⟩ := dvd_np (i := i) hph
  obtain ⟨n, hn⟩ : ∃ n, n = (i * h) % d := ⟨_, rfl⟩
  rw [← hn] at hlo hhi he0 hgap
  have hnd : n < d := by rw [hn]; exact Nat.mod_lt _ (by omega)
  have hH1 : 1 ≤ H := by
    rcases Nat.eq_zero_or_pos H with h0 | h0
    · rw [h0, zero_mul, zero_add] at hH; omega
    · exact h0
  obtain ⟨b, hb⟩ : ∃ b, b + n = i * H := ⟨i * H - n, by omega⟩
  have hiH : (i - 1) * H + H = i * H := by rw [← add_one_mul, Nat.sub_add_cancel hi1]
  have hbH : b < H := by omega
  have hb1 : 1 ≤ b := by omega
  -- `i + a ≤ d`
  have hia : i + a ≤ d := by
    have h1 : (i - 1) * H < (d - a) * H := by omega
    have := Nat.lt_of_mul_lt_mul_right h1
    omega
  -- `1 ≤ e0 ≤ p - 1`
  have he1 : 1 ≤ e0 := by
    rcases Nat.eq_zero_or_pos e0 with h0 | h0
    · rw [h0, mul_zero] at he0; omega
    · exact h0
  have hep : e0 < p := by
    have h1 : n * p ≤ (d - 1) * p := Nat.mul_le_mul_right p (by omega)
    have h2 : (d - 1) * p + (d - 1) < d * p := by
      obtain ⟨D, rfl⟩ : ∃ D, d = D + 1 := ⟨d - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      rw [add_mul, one_mul]; omega
    by_contra h0
    push Not at h0
    have := Nat.mul_le_mul_left d h0
    omega
  -- the two ends `A` and `K = A + d e0`
  obtain ⟨a', ha'⟩ : ∃ a', a' + 1 = a := ⟨a - 1, by omega⟩
  obtain ⟨A, hA⟩ : ∃ A, A = q * a' + (b * p + 1) := ⟨_, rfl⟩
  have hK : q * (a' + i) + 1 = A + d * e0 := by
    rw [hA, ← he0, mul_add, hH]
    have : (b + n) * p = i * H * p := by rw [hb]
    nlinarith
  have hAp : A = p * (a' * H + b) + a := by rw [hA, hH, ← ha']; ring
  have hKp : q * (a' + i) + 1 = p * ((a' + i) * H) + (a + i) := by rw [hH, ← ha']; ring
  have hbq : b * p + 1 < q := by
    have : b * p < H * p := Nat.mul_lt_mul_of_pos_right hbH (by omega)
    omega
  -- `A + d (p - 1) < d q`
  have hy : A + d * (p - 1) < d * q := by
    have h1 : b * p + 1 + p ≤ q := by
      have : (b + 1) * p ≤ H * p := Nat.mul_le_mul_right p hbH
      rw [add_mul, one_mul] at this; omega
    have h2 : d * p ≤ (d - a) * H * p := Nat.mul_le_mul_right p haH
    have h3 : d * q = q * a' + q * (d - a) + q := by
      have e : a' + (d - a) + 1 = d := by omega
      calc d * q = (a' + (d - a) + 1) * q := by rw [e]
        _ = q * a' + q * (d - a) + q := by ring
    have h4 : q * (d - a) = (d - a) * H * p + (d - a) := by rw [hH]; ring
    have h5 : d * (p - 1) + d = d * p := by rw [← mul_add_one, Nat.sub_add_cancel (by omega)]
    omega
  have hzde : d * (p - 1 - e0) + d * e0 = d * (p - 1) := by
    rw [← mul_add, Nat.sub_add_cancel (by omega)]
  have hyK : q * (a' + i) + 1 + d * (p - 1 - e0) = A + d * (p - 1) := by omega
  refine ⟨q * (a' + i) + 1, p - 1 - e0, by omega, by omega, by omega, ?_, ?_⟩
  · have : q * (a' + i) + q ≤ d * q := by
      rw [← mul_add_one, mul_comm]; exact Nat.mul_le_mul_right q (by omega)
    omega
  rw [hyK]
  have hpq2 : d * q < p * q := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  -- every term is `≤ 0`
  have hterm : ∀ u ∈ Ico (p - 1 - e0) p,
      (cyclotomic (p * q) ℤ).coeff (A + d * (p - 1) - d * u) ≤ 0 := by
    intro u hu
    rw [mem_Ico] at hu
    have hdu : d * u ≤ d * (p - 1) := Nat.mul_le_mul_left d (by omega)
    apply f_nonpos hp hq hpq.ne hq1 (by omega)
    intro h0
    obtain ⟨jj, hjj⟩ : ∃ jj, jj = p - 1 - u := ⟨_, rfl⟩
    have hjj' : A + d * (p - 1) - d * u = p * (a' * H + b) + (a + d * jj) := by
      have e : d * (p - 1) = d * jj + d * u := by rw [← mul_add]; congr 1; omega
      omega
    rw [hjj', Nat.mul_add_mod] at h0
    obtain ⟨w, hw⟩ := Nat.dvd_of_mod_eq_zero h0
    have hjje : d * jj ≤ d * e0 := Nat.mul_le_mul_left d (by omega)
    have hw1 : 1 ≤ w := by
      rcases Nat.eq_zero_or_pos w with h0 | h0
      · rw [h0, mul_zero] at hw; omega
      · exact h0
    have hwn : w ≤ n := by
      by_contra h0
      push Not at h0
      have : p * (n + 1) ≤ p * w := Nat.mul_le_mul_left p h0
      rw [mul_add, mul_one, mul_comm p n] at this
      omega
    have hz : (w + (a * h) % d) % d = 0 := by
      have e1 : (w + a * h + d * jj * h) % d = 0 := by
        rw [show w + a * h + d * jj * h = w + (a + d * jj) * h by ring, hw,
          show w + p * w * h = w * (p * h + 1) by ring, Nat.mul_mod, hph, mul_zero,
          Nat.zero_mod]
      have e2 : w + a * h + d * jj * h ≡ 0 + d * jj * h [MOD d] := by
        unfold Nat.ModEq
        rw [e1, zero_add, mul_assoc, Nat.mul_mod_right]
      have e3 := Nat.ModEq.add_right_cancel' (d * jj * h) e2
      unfold Nat.ModEq at e3
      rw [Nat.add_mod_mod, e3, Nat.zero_mod]
    rw [Nat.mod_eq_of_lt (by omega)] at hz
    omega
  -- the two ends are `-1`
  have hfK : (cyclotomic (p * q) ℤ).coeff (A + d * (p - 1) - d * (p - 1 - e0)) = -1 := by
    rw [show A + d * (p - 1) - d * (p - 1 - e0) = q * (a' + i) + 1 by omega,
      apq_plus hp hq hpq.ne hq1 (by omega), Nat.mul_add_mod, Nat.mod_eq_of_lt (show 1 < q by omega),
      Nat.mod_eq_of_lt hp.one_lt, hKp, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega),
      if_neg (by omega), if_pos rfl]
    norm_num
  have hfA : (cyclotomic (p * q) ℤ).coeff (A + d * (p - 1) - d * (p - 1)) = -1 := by
    rw [Nat.add_sub_cancel, apq_plus hp hq hpq.ne hq1 (by omega)]
    have h1 : A % q % p = 1 := by
      rw [hA, Nat.mul_add_mod, Nat.mod_eq_of_lt hbq, Nat.add_mod, Nat.mul_mod_left, zero_add,
        Nat.mod_mod, Nat.mod_eq_of_lt hp.one_lt]
    have h2 : A % p = a := by rw [hAp, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2, if_neg (by omega), if_pos rfl]
    norm_num
  have hz1 : p - 1 - e0 < p - 1 := by omega
  have hsum : ∑ u ∈ Ico (p - 1 - e0) p, (cyclotomic (p * q) ℤ).coeff (A + d * (p - 1) - d * u)
      ≤ -2 := by
    have hIco : Ico (p - 1 - e0 + 1) p = Ico (p - 1 - e0 + 1) (p - 1 + 1) := by
      rw [Nat.sub_add_cancel (by omega : 1 ≤ p)]
    rw [sum_eq_sum_Ico_succ_bot (by omega), hfK, hIco, sum_Ico_succ_top (by omega), hfA]
    have := sum_nonpos (s := Ico (p - 1 - e0 + 1) (p - 1))
      (f := fun u => (cyclotomic (p * q) ℤ).coeff (A + d * (p - 1) - d * u))
      (fun u hu => hterm u (by rw [mem_Ico] at hu ⊢; omega))
    linarith
  unfold Fw
  rw [if_neg (by omega), add_zero]
  have : (2 : ℤ) ≤ - ∑ u ∈ Ico (p - 1 - e0) p,
      (cyclotomic (p * q) ℤ).coeff (A + d * (p - 1) - d * u) := by linarith
  exact le_trans this (le_abs_self _)

end Witness

/-! ### The theorem -/

/-- **Variable inverse steps, `q ≡ 1 (mod p)`.** For primes `p < q < r < s` with
`q ≡ 1 (mod p)`, a step `2 ≤ d ≤ p - 2` with `d q < r` and `d · deg ψ_pqrs + 1 < pqrs`, and a
prime `t` with `d t ≡ ±1 (mod pqrs)`, the polynomial `Φ_pqrst` is not flat. -/
theorem not_flat_inv_plus {p q r s t d : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (ht : t.Prime) (hpq : p < q) (hqr : q < r) (hrs : r < s) (hd2 : 2 ≤ d)
    (hdp : d + 2 ≤ p) (hq1 : q % p = 1) (hdr : d * q < r)
    (hE : d * (psi (p * q * r * s)).natDegree + 1 < p * q * r * s)
    (hdt : (d * t) % (p * q * r * s) = 1 ∨ (d * t) % (p * q * r * s) = p * q * r * s - 1) :
    ¬ ∀ x, |(cyclotomic (p * q * r * s * t) ℤ).coeff x| ≤ 1 := by
  have hp2 := hp.two_le
  obtain ⟨H, hH⟩ : ∃ H, q = H * p + 1 :=
    ⟨q / p, by have := Nat.div_add_mod q p; rw [hq1] at this; rw [mul_comm]; omega⟩
  have hH2 : 2 ≤ H := by
    by_contra h0
    have hpo := (Nat.Prime.eq_two_or_odd hp).resolve_left (by omega)
    have hqo := (Nat.Prime.eq_two_or_odd hq).resolve_left (by omega)
    interval_cases H
    · rw [zero_mul, zero_add] at hH; omega
    · rw [one_mul] at hH; omega
  -- `h = [-p⁻¹]_d` and `v = [H - h]_d`
  have hpd : Nat.Coprime p d :=
    (Nat.Prime.coprime_iff_not_dvd hp).2 fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega)
  have hqd : Nat.Coprime q d :=
    (Nat.Prime.coprime_iff_not_dvd hq).2 fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega)
  obtain ⟨p', hp'd, hpp'⟩ := Nat.exists_mul_mod_eq_one_of_coprime hpd (by omega)
  have hp'1 : 1 ≤ p' := by
    rcases Nat.eq_zero_or_pos p' with h0 | h0
    · rw [h0, mul_zero, Nat.zero_mod] at hpp'; omega
    · exact h0
  obtain ⟨h, hhdef⟩ : ∃ h, h = d - p' := ⟨_, rfl⟩
  have hhd : h < d := by omega
  have hph : (p * h + 1) % d = 0 := by
    have e1 : (p * h + 1 + p * p') % d = (0 + p * p') % d := by
      rw [show p * h + 1 + p * p' = p * d + 1 by rw [hhdef]; zify [hp'd.le]; ring,
        zero_add, hpp', Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod,
        Nat.mod_eq_of_lt (by omega)]
    have := Nat.ModEq.add_right_cancel' (p * p') e1
    unfold Nat.ModEq at this
    rwa [Nat.zero_mod] at this
  have hhc : Nat.Coprime h d := by
    have g1 : Nat.gcd h d ∣ p * h + 1 :=
      (Nat.gcd_dvd_right h d).trans (Nat.dvd_of_mod_eq_zero hph)
    have g2 : Nat.gcd h d ∣ p * h := (Nat.gcd_dvd_left h d).mul_left p
    exact Nat.dvd_one.1 ((Nat.dvd_add_right g2).1 g1)
  have hp'c : Nat.Coprime p' d :=
    Nat.coprime_of_mul_modEq_one p (by unfold Nat.ModEq; rw [mul_comm, hpp',
      Nat.mod_eq_of_lt (by omega)])
  obtain ⟨v, hvdef⟩ : ∃ v, v = (q * p') % d := ⟨_, rfl⟩
  have hvc : Nat.Coprime v d := by
    rw [hvdef]
    unfold Nat.Coprime
    rw [← Nat.gcd_rec]
    exact (Nat.coprime_mul_iff_left.2 ⟨hqd, hp'c⟩).symm
  have hhv : (h + v) % d = H % d := by
    have e1 : (p * (h + v) + 1) % d = q % d := by
      rw [show p * (h + v) + 1 = (p * h + 1) + p * v by ring, Nat.add_mod, hph, zero_add,
        Nat.mod_mod, hvdef, Nat.mul_mod_mod, show p * (q * p') = q * (p * p') by ring,
        ← Nat.mul_mod_mod, hpp', mul_one]
    have e2 : (p * H + 1) % d = q % d := by rw [hH, mul_comm]
    have : p * (h + v) ≡ p * H [MOD d] := Nat.ModEq.add_right_cancel' 1 (e1.trans e2.symm)
    exact Nat.ModEq.cancel_left_of_coprime hpd.symm this
  -- one of the three witnesses
  suffices hw : ∃ k z, z < p ∧ d * (p - 1) ≤ k + d * z ∧ k + d * z ≤ d * q + 1 ∧ k < d * q ∧
      2 ≤ |Fw p q d (k + d * z) z| by
    obtain ⟨k, z, h1, h2, h3, h4, h5⟩ := hw
    exact not_flat_of_window hp hq hr hs ht hpq hqr hrs hd2 hdp hdr hE hdt h1 h2 h3 (by omega) h5
  by_cases hP1 : ∃ i, 1 ≤ i ∧ i < d ∧ i * H < (i * h) % d ∧ (i * h) % d ≤ (i + 1) * H
  · obtain ⟨i, hi1, hid, hlo, hhi⟩ := hP1
    exact wit_P1 hp hq hpq hd2 hdp hH hph hi1 hid hlo hhi
  by_cases hP2 : ∀ i, 1 ≤ i → i < d → (i - 1) * H < (i * h) % d → (i * h) % d ≤ i * H →
      (i * h) % d ≤ h
  · exact wit_P2 hp hq hpq hd2 hdp hH hph hhd hP2
  push Not at hP2
  obtain ⟨j, hj1, hjd, hjlo, hjhi, hjh⟩ := hP2
  by_cases hP3 : ∃ i a, 1 ≤ i ∧ i < d ∧ (i - 1) * H < (i * h) % d ∧ (i * h) % d < i * H ∧
      1 ≤ a ∧ a < d ∧ d ≤ (d - a) * H ∧ (a * h) % d + (i * h) % d < d
  · obtain ⟨i, a, hi1, hid, hlo, hhi, ha1, had, haH, hgap⟩ := hP3
    exact wit_P3 hp hq hpq hd2 hdp hH hph hi1 hid hlo hhi ha1 had haH hgap
  exfalso
  refine no_gap hd2 hH2 hhc hhd hvc hhv ?_ ?_ hj1 hjd hjlo hjhi hjh
  · intro i hi1 hid hP
    exact hP1 ⟨i, hi1, hid, hP.1, hP.2⟩
  · intro i hi1 hid hlo hhi a ha1 had haH
    by_contra hlt
    push Not at hlt
    exact hP3 ⟨i, a, hi1, hid, hlo, hhi, ha1, had, haH, hlt⟩

/-- **Row I of the note, both classes.** For primes `p < q < r < s` with `q ≡ ±1 (mod p)`, a step
`2 ≤ d ≤ p - 2` with `d q < r` and `d · deg ψ_pqrs + 1 < pqrs`, and a prime `t` with
`d t ≡ ±1 (mod pqrs)`, the polynomial `Φ_pqrst` is not flat. -/
theorem not_flat_inv_row_one {p q r s t d : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (ht : t.Prime) (hpq : p < q) (hqr : q < r) (hrs : r < s) (hd2 : 2 ≤ d)
    (hdp : d + 2 ≤ p) (hqp : q % p = 1 ∨ q % p = p - 1) (hdr : d * q < r)
    (hE : d * (psi (p * q * r * s)).natDegree + 1 < p * q * r * s)
    (hdt : (d * t) % (p * q * r * s) = 1 ∨ (d * t) % (p * q * r * s) = p * q * r * s - 1) :
    ¬ ∀ x, |(cyclotomic (p * q * r * s * t) ℤ).coeff x| ≤ 1 := by
  rcases hqp with h1 | h1
  · exact not_flat_inv_plus hp hq hr hs ht hpq hqr hrs hd2 hdp h1 hdr hE hdt
  · exact not_flat_inv_minus hp hq hr hs ht hpq hqr hrs hd2 hdp h1 hdr (by omega) hdt

end InvVar

end Quinary
