import Run
/-!
# Decidable checks on the levels, run by the kernel
-/
open Finset MolRed MolCert MolDfs

namespace MolProof

/-- trial division up to 55 (valid below `56^2 = 3136`) -/
def isPrimeB (p : ℕ) : Bool :=
  Nat.ble 2 p && Nat.blt p 3136 &&
    (List.range 56).all fun d => Nat.blt d 2 || Nat.blt p (d * d) || !(Nat.beq (p % d) 0)

theorem isPrimeB_sound {p : ℕ} (h : isPrimeB p = true) : p.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨h2, h3⟩, h4⟩ := h
  by_contra hp
  have hsq := Nat.minFac_sq_le_self (by omega) hp
  have hm2 : 2 ≤ p.minFac := (Nat.minFac_prime (by omega)).two_le
  have hm : p.minFac < 56 := by nlinarith
  rcases h4 _ hm with (h5 | h5) | h5
  · omega
  · nlinarith
  · have := Nat.minFac_dvd p
    have : p % p.minFac = 0 := Nat.mod_eq_zero_of_dvd this
    simp [this] at h5

theorem isPrimeB_complete {p : ℕ} (hp : p.Prime) (h : p < 3136) : isPrimeB p = true := by
  simp only [isPrimeB, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true']
  refine ⟨⟨hp.two_le, h⟩, fun d _ => ?_⟩
  by_cases hd : d < 2
  · exact Or.inl (Or.inl hd)
  by_cases hdd : p < d * d
  · exact Or.inl (Or.inr hdd)
  right
  apply Bool.eq_false_iff.2
  intro hb
  have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hb)
  rcases (Nat.prime_def.1 hp).2 d hdvd with h1 | h1
  · omega
  · subst h1; nlinarith

def batchOKb (L : ℕ) : List (ℕ × ℕ) → List ℕ → Bool
  | [], _ => true
  | (q, _) :: bt, R => (batchPrimes bt ++ R).all (fun r => Nat.blt L (r * q)) && batchOKb L bt R

theorem batchOKb_sound (L : ℕ) : ∀ (bt : List (ℕ × ℕ)) (R : List ℕ), batchOKb L bt R = true → BatchOK L bt R
  | [], _, _ => trivial
  | (q, sh) :: bt, R, h => by
    simp only [batchOKb, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at h
    exact ⟨h.1, batchOKb_sound L bt R h.2⟩

def wflB (L : ℕ) : List Level → Bool
  | [] => false
  | lv :: rest => batchOKb L lv.batch (lv.branch.toList ++ allPrimes rest) &&
      match lv.branch with
      | none => rest.isEmpty
      | some _ => wflB L rest

theorem wflB_sound (L : ℕ) : ∀ lvs : List Level, wflB L lvs = true → WFl L lvs
  | [], h => by simp [wflB] at h
  | lv :: rest, h => by
    simp only [wflB, Bool.and_eq_true] at h
    refine ⟨batchOKb_sound L _ _ h.1, ?_⟩
    have h2 := h.2
    cases hb : lv.branch with
    | none => rw [hb] at h2; simpa using h2
    | some p => rw [hb] at h2; exact wflB_sound L rest h2

def lvOKb (L W : ℕ) : ℕ → List Level → Bool
  | _, [] => true
  | m, lv :: rest => lv.batch.all (fun e => Nat.blt 0 e.1 && Nat.ble e.1 L && Nat.blt e.2 W &&
        Nat.ble (16 * (L / e.1 + 1 + 2)) (W * e.1)) &&
      match lv.branch with
      | none => true
      | some p => Nat.ble m p && Nat.ble (L / p + 1) lv.need && Nat.ble (needOf rest) lv.need &&
          Nat.ble (needOf rest) (L + 1) && lvOKb L W p rest

theorem lvOKb_sound (L W : ℕ) : ∀ (m : ℕ) (lvs : List Level), lvOKb L W m lvs = true → LvOK L W m lvs
  | _, [], _ => trivial
  | m, lv :: rest, h => by
    simp only [lvOKb, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq, Nat.ble_eq] at h
    refine ⟨fun e he => ?_, ?_⟩
    · obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h.1 e he
      exact ⟨h1, h2, h3, h4⟩
    · have h2 := h.2
      cases hb : lv.branch with
      | none => simp [hb]
      | some p =>
        rw [hb] at h2
        simp only [Bool.and_eq_true, Nat.ble_eq] at h2
        obtain ⟨⟨⟨⟨h3, h4⟩, h5⟩, h6⟩, h7⟩ := h2
        simp only [hb]
        exact ⟨h3, h4, h5, h6, lvOKb_sound L W p rest h7⟩

def allBranchB : ℕ → List Level → Bool
  | 0, _ => true
  | _ + 1, [] => false
  | d + 1, lv :: rest => lv.branch.isSome && allBranchB d rest

theorem allBranchB_sound : ∀ (d : ℕ) (lvs : List Level), allBranchB d lvs = true → AllBranch d lvs
  | 0, _, _ => trivial
  | _ + 1, [], h => by simp [allBranchB] at h
  | d + 1, lv :: rest, h => by
    simp only [allBranchB, Bool.and_eq_true, Option.isSome_iff_ne_none] at h
    exact ⟨h.1, allBranchB_sound d rest h.2⟩

/-! ## Sets of small numbers as bit masks (linear-time checks in the kernel) -/

def maskOf : List ℕ → ℕ
  | [] => 0
  | p :: ps => Nat.lor (maskOf ps) (Nat.shiftLeft 1 p)

theorem testBit_maskOf (x : ℕ) : ∀ l : List ℕ, (maskOf l).testBit x = decide (x ∈ l)
  | [] => by simp [maskOf]
  | p :: ps => by
    show (maskOf ps ||| 1 <<< p).testBit x = _
    rw [Nat.testBit_or, testBit_maskOf x ps, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
    by_cases h : x = p
    · subst h; simp
    · simp [h, Ne.symm h]

def nodupM : List ℕ → ℕ → Bool
  | [], _ => true
  | p :: ps, acc => Nat.beq (Nat.land (Nat.shiftRight acc p) 1) 0 && nodupM ps (Nat.lor acc (Nat.shiftLeft 1 p))

theorem nodupM_sound : ∀ (l : List ℕ) (acc : ℕ), nodupM l acc = true → l.Nodup
  | [], _, _ => List.nodup_nil
  | p :: ps, acc, h => by
    simp only [nodupM, Bool.and_eq_true] at h
    refine List.nodup_cons.2 ⟨fun hp => ?_, nodupM_sound ps _ h.2⟩
    have key : ∀ (l : List ℕ) (acc : ℕ), nodupM l acc = true → (acc.testBit p) → p ∉ l := by
      intro l
      induction l with
      | nil => intros; simp
      | cons r rs ih =>
        intro acc h hb hr
        simp only [nodupM, Bool.and_eq_true] at h
        rcases List.mem_cons.1 hr with rfl | hr
        · have h1 : (acc >>> p) &&& 1 = 0 := Nat.eq_of_beq_eq_true h.1
          unfold Nat.testBit at hb
          rw [Nat.and_comm, h1] at hb
          simp at hb
        · refine ih _ h.2 ?_ hr
          show (acc ||| 1 <<< r).testBit p = true
          rw [Nat.testBit_or, hb, Bool.true_or]
    exact key ps _ h.2 (by
      show (acc ||| 1 <<< p).testBit p = true
      rw [Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_self, Bool.or_true]) hp

/-- odd numbers `x ≤ N` passing trial division, as a mask -/
def primesUpTo : ℕ → ℕ
  | 0 => 0
  | x + 1 => bif isPrimeB (x + 1) && !(Nat.beq (x + 1) 2) then
      Nat.lor (primesUpTo x) (Nat.shiftLeft 1 (x + 1)) else primesUpTo x

theorem testBit_primesUpTo (y : ℕ) : ∀ N : ℕ,
    (primesUpTo N).testBit y = (decide (y ≤ N) && isPrimeB y && !(Nat.beq y 2))
  | 0 => by
    by_cases h : y = 0
    · subst h; simp [primesUpTo, isPrimeB]
    · simp [primesUpTo, h]
  | x + 1 => by
    unfold primesUpTo
    by_cases hy : y = x + 1
    · subst hy
      cases h : (isPrimeB (x + 1) && !(Nat.beq (x + 1) 2))
      · simp only [cond_false]; rw [testBit_primesUpTo]
        have : decide (x + 1 ≤ x) = false := by simp
        rw [this, Bool.false_and, Bool.false_and, Bool.and_assoc, h, Bool.and_false]
      · simp only [cond_true]
        show (primesUpTo x ||| 1 <<< (x + 1)).testBit (x + 1) = _
        rw [Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_self, Bool.or_true,
          Bool.and_assoc, h]
        simp
    · have e : decide (y ≤ x + 1) = decide (y ≤ x) := by
        by_cases h : y ≤ x
        · simp [h]; omega
        · simp [h]; omega
      cases (isPrimeB (x + 1) && !(Nat.beq (x + 1) 2))
      · simp only [cond_false]; rw [testBit_primesUpTo, e]
      · simp only [cond_true]
        show (primesUpTo x ||| 1 <<< (x + 1)).testBit y = _
        rw [Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, testBit_primesUpTo, e]
        simp [Ne.symm hy]

/-- the list of odd primes is right (checked once): `maskOf oddPrimes3076 = primesUpTo 3076` -/
theorem mem_oddPrimes (h : maskOf oddPrimes3076 = primesUpTo 3076) (x : ℕ) :
    x ∈ oddPrimes3076 ↔ x ≤ 3076 ∧ x.Prime ∧ x ≠ 2 := by
  have e : (maskOf oddPrimes3076).testBit x = (primesUpTo 3076).testBit x := by rw [h]
  rw [testBit_maskOf, testBit_primesUpTo] at e
  rw [← decide_eq_true_iff (p := x ∈ oddPrimes3076), e]
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, isPrimeB_sound h2, ?_⟩
    intro h4; subst h4; simp at h3
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, isPrimeB_complete h2 (by omega)⟩, Bool.eq_false_iff.2 fun h4 => h3 (Nat.eq_of_beq_eq_true h4)⟩

theorem mem_filterLe (L x : ℕ) : ∀ l : List ℕ, x ∈ filterLe L l ↔ x ∈ l ∧ x ≤ L
  | [] => by simp [filterLe]
  | p :: ps => by
    unfold filterLe
    by_cases h : p ≤ L
    · have : Nat.ble p L = true := by rw [Nat.ble_eq]; exact h
      rw [this]; simp only [cond_true, List.mem_cons, mem_filterLe L x ps]
      constructor
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨Or.inl rfl, h⟩
        · exact ⟨Or.inr h1, h2⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h1, h2⟩
    · have : Nat.ble p L = false := Bool.eq_false_iff.2 (fun h' => h (by rw [Nat.ble_eq] at h'; exact h'))
      rw [this]; simp only [cond_false, List.mem_cons, mem_filterLe L x ps]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact absurd h2 h
        · exact ⟨h1, h2⟩

/-- all checks on the levels of one divisor `t` -/
def lvCheck (n t W F D : ℕ) : Bool :=
  let L := n / t
  let lv := (setup n t W F true).2.1
  lvOKb L W 0 lv && wflB L lv && allBranchB D lv && nodupM (allPrimes lv) 0 &&
    Nat.ble (needOf lv) (M0of L + 1) &&
    Nat.beq (maskOf (allPrimes lv)) (maskOf (filterLe L oddPrimes3076))

theorem setup_lv (n t W F : ℕ) (z : Bool) : (setup n t W F z).2.1 = (setup n t W F true).2.1 := rfl

theorem lvCheck_sound {t W F D : ℕ} (z : Bool) (hP : maskOf oddPrimes3076 = primesUpTo 3076)
    (h : lvCheck 3076 t W F D = true) :
    LvOK (3076 / t) W 0 (setup 3076 t W F z).2.1 ∧ WFl (3076 / t) (setup 3076 t W F z).2.1 ∧
    AllBranch D (setup 3076 t W F z).2.1 ∧ (∀ r ∈ allPrimes (setup 3076 t W F z).2.1, r.Prime) ∧
    (allPrimes (setup 3076 t W F z).2.1).Nodup ∧ needOf (setup 3076 t W F z).2.1 ≤ M0of (3076 / t) + 1 ∧
    (allPrimes (setup 3076 t W F z).2.1).toFinset = Aset 3076 (3076 / t) := by
  rw [setup_lv]
  simp only [lvCheck, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h6⟩, h7⟩ := h
  have hmem : ∀ x, x ∈ allPrimes (setup 3076 t W F true).2.1 ↔ x ≤ 3076 / t ∧ x.Prime ∧ x ≠ 2 := by
    intro x
    have e := congrArg (fun N => N.testBit x) (Nat.eq_of_beq_eq_true h7)
    simp only [testBit_maskOf, decide_eq_decide] at e
    rw [e, mem_filterLe, mem_oddPrimes hP]
    have : 3076 / t ≤ 3076 := Nat.div_le_self _ _
    constructor
    · rintro ⟨⟨_, h2, h3⟩, h4⟩; exact ⟨h4, h2, h3⟩
    · rintro ⟨h4, h2, h3⟩; exact ⟨⟨by omega, h2, h3⟩, h4⟩
  refine ⟨lvOKb_sound _ _ _ _ h1, wflB_sound _ _ h2, allBranchB_sound _ _ h3,
    fun r hr => ((hmem r).1 hr).2.1, nodupM_sound _ _ h4, h6, ?_⟩
  ext x
  rw [List.mem_toFinset, hmem]
  simp only [Aset, Pset, mem_filter, mem_range]
  have : 3076 / t ≤ 3076 := Nat.div_le_self _ _
  constructor
  · rintro ⟨h4, h2, h3⟩; exact ⟨⟨by omega, h2⟩, h3, h4⟩
  · rintro ⟨⟨_, h2⟩, h3, h4⟩; exact ⟨h4, h2, h3⟩

end MolProof
