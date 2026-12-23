import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A4. Choosing a displacement in the sign strip

Companion to §4.5 of notes/coordinated-proof/README.md.
Proof supplied by a model of OpenAI.

The arithmetic here starts after splitting the reciprocal coefficients into
blocks. The paper derives the possible interfering terms from those blocks.
The two conclusions are 'twoPositions' and 'threePositions'. All quantities
are integers, including the scale R, slope numerator S and error bound B.
-/

namespace Quinary.SignStripBlocks

variable {p q n g k R S B h f h' f' i j a d : ℤ}

def Near (R S B h f : ℤ) : Prop :=
  -B < R*f-S*h ∧ R*f-S*h < B

structure Scale (R S B k : ℤ) : Prop where
  pos : 0 < B
  small : 2*B < R
  low : k*R ≤ S
  high : S ≤ (k+1)*R
  hk : 1 ≤ k

theorem limits (H : Scale R S B k) (hh : 0 ≤ h) (hf : Near R S B h f) :
    k*h ≤ f ∧ f ≤ (k+1)*h := by
  have hp : 0 < R := by linarith [H.pos,H.small]
  rcases hf with ⟨hl,hu⟩
  constructor
  · by_contra! bad
    have := mul_le_mul_of_nonneg_left (show f ≤ k*h-1 by omega) hp.le
    linarith [mul_le_mul_of_nonneg_right H.low hh,H.small,H.pos]
  · by_contra! bad
    have := mul_le_mul_of_nonneg_left (show (k+1)*h+1 ≤ f by omega) hp.le
    linarith [mul_le_mul_of_nonneg_right H.high hh,H.small,H.pos]

theorem spacing (H : Scale R S B k) (u : Near R S B h f)
    (v : Near R S B h' f') (lt : f < f') :
    h < h' ∧ k*(h'-h) ≤ f'-f ∧ f'-f ≤ (k+1)*(h'-h) := by
  have hp : 0 < R := by linarith [H.pos,H.small]
  have hs : 0 ≤ S := by
    linarith [H.low,mul_le_mul_of_nonneg_right H.hk hp.le]
  rcases u with ⟨ul,uu⟩
  rcases v with ⟨vl,vu⟩
  have inc : h < h' := by
    by_contra! bad
    linarith [mul_le_mul_of_nonneg_left (show f+1 ≤ f' by omega) hp.le,
      mul_le_mul_of_nonneg_left bad hs,H.small]
  have hd : 0 ≤ h'-h := by omega
  refine ⟨inc,?_,?_⟩
  · by_contra! bad
    have := mul_le_mul_of_nonneg_left (show f'-f ≤ k*(h'-h)-1 by omega) hp.le
    linarith [mul_le_mul_of_nonneg_right H.low hd,H.small]
  · by_contra! bad
    have := mul_le_mul_of_nonneg_left (show (k+1)*(h'-h)+1 ≤ f'-f by omega) hp.le
    linarith [mul_le_mul_of_nonneg_right H.high hd,H.small]

/-- A wrap with nonnegative original sum. The second block number
is n-d-h-i. The first displacement is a and the second is a-d. -/
def Wrap (n g R S B a d i h : ℤ) : Prop :=
  0 ≤ i ∧ 0 ≤ h ∧ h+i+d ≤ n ∧ Near R S B h (g+a+i)

/-- The only two other possible sources of interference are the
unwrapped h=1 case and the contribution near the top numerator degree. -/
def Risk (n g k R S B a d : ℤ) : Prop :=
  (∃ i h, Wrap n g R S B a d i h) ∨
  (d = 0 ∧ a = k+1 ∧ Near R S B 1 k) ∨
  (d = 1 ∧ ∃ L : ℤ, Near R S B (g-1) (L*(g+n)+a))

theorem initial (hk : 1 ≤ k) (bad : Risk n g k R S B 0 0) :
    ∃ i h, Wrap n g R S B 0 0 i h := by
  rcases bad with b | ⟨_,e,_⟩ | ⟨e,_⟩
  · exact b
  · omega
  · omega

theorem nextWrap (H : Scale R S B k) (u : Wrap n g R S B 0 0 i h)
    (v : Wrap n g R S B (i+1) d j h') :
    h < h' ∧ k*(h'-h) ≤ j+1 ∧ j+1 ≤ (k+1)*(h'-h) ∧ j+1+d ≤ n-h := by
  obtain ⟨inc,lo,hi⟩ := spacing H u.2.2.2 v.2.2.2 (by have := v.1; omega)
  rw [show g+(i+1)+j-(g+0+i) = j+1 by ring] at lo hi
  exact ⟨inc,lo,hi,by have := v.2.2.1; omega⟩

/-- If the first position has any wrap, use its first block i. -/
theorem twoPositions (H : Scale R S B k) (size : (k+1)*n-g < k*(k+1)) :
    ¬ Risk n g k R S B 0 0 ∨
      ∃ a, 1 ≤ a ∧ a ≤ k ∧ ¬ Risk n g k R S B a 0 := by
  by_cases bad : Risk n g k R S B 0 0
  · obtain ⟨i,h,u⟩ := initial H.hk bad
    have hi := u.1
    have hh := u.2.2.1
    have short : n-h < k := by
      by_contra! e
      have := mul_le_mul_of_nonneg_left e (show 0 ≤ k+1 by linarith [H.hk])
      linarith [(limits H u.2.1 u.2.2.2).2]
    refine Or.inr ⟨i+1,by omega,by omega,?_⟩
    rintro (⟨j,h',v⟩ | ⟨_,e,_⟩ | ⟨e,_⟩)
    · obtain ⟨inc,lo,_,ub⟩ := nextWrap H u v
      linarith [mul_le_mul_of_nonneg_left (show 1 ≤ h'-h by omega)
        (show 0 ≤ k by linarith [H.hk])]
    · omega
    · omega
  · exact Or.inl bad

/-- Integer points close to the same line have a small determinant. -/
theorem determinant (u : Near R S B h f) (v : Near R S B h' f')
    (hh : 0 < h) (hh' : 0 ≤ h') :
    -(h+h')*B < R*(f*h'-f'*h) ∧ R*(f*h'-f'*h) < (h+h')*B := by
  rcases u with ⟨ul,uu⟩
  rcases v with ⟨vl,vu⟩
  constructor
  · linarith [mul_le_mul_of_nonneg_right ul.le hh',mul_lt_mul_of_pos_right vu hh]
  · linarith [mul_le_mul_of_nonneg_right uu.le hh',mul_lt_mul_of_pos_right vl hh]

theorem parallel (H : Scale R S B k) (large : 2*n*B < R)
    (u : Near R S B h f) (v : Near R S B h' f')
    (hh : 0 < h) (hh' : 0 ≤ h') (hn : h ≤ n) (hn' : h' ≤ n) :
    f*h' = f'*h := by
  obtain ⟨hl,hu⟩ := determinant u v hh hh'
  have hR : 0 < R := by linarith [H.pos,H.small]
  have := mul_le_mul_of_nonneg_right (show h+h' ≤ 2*n by omega) H.pos.le
  rcases lt_trichotomy (f*h') (f'*h) with l | e | r
  · linarith [mul_le_mul_of_nonneg_left (show f*h'-f'*h ≤ -1 by omega) hR.le]
  · exact e
  · linarith [mul_le_mul_of_nonneg_left (show 1 ≤ f*h'-f'*h by omega) hR.le]

/-- The point near the top degree is allowed a much larger abscissa. -/
theorem exactHigh (H : Scale R S B k) (large : 2*n*B < R)
    (u : Near R S B h (a*h)) (v : Near R S B (g-1) f')
    (hh : 0 < h) (hg : 1 ≤ g) (bound : h+(g-1) ≤ 2*n*h) :
    f' = a*(g-1) := by
  obtain ⟨hl,hu⟩ := determinant u v hh (by omega)
  have hR : 0 < R := by linarith [H.pos,H.small]
  have cost := mul_le_mul_of_nonneg_right bound H.pos.le
  have gain := mul_lt_mul_of_pos_right large hh
  rcases lt_trichotomy f' (a*(g-1)) with l | e | r
  · have := mul_le_mul_of_nonneg_left (show 1 ≤ a*(g-1)-f' by omega)
      (mul_nonneg hR.le hh.le)
    linarith
  · exact e
  · have := mul_le_mul_of_nonneg_left (show a*(g-1)-f' ≤ -1 by omega)
      (mul_nonneg hR.le hh.le)
    linarith

structure Base (p q n g k : ℤ) : Prop where
  hp : 5 ≤ p
  gap : p+2 ≤ q
  hk : 1 ≤ k
  hkp : k ≤ p-3
  hn : n = p+q-1
  hg : g = (p-1)*(q-1)

theorem maxSize (P : Base p q n g k) :
    (k+1)*n-g ≤ (k+1)*(k+2)-3 := by
  rcases P with ⟨hp,gap,hk,hkp,rfl,rfl⟩
  have := mul_le_mul_of_nonneg_right (show 1 ≤ p-k-2 by omega)
    (show 0 ≤ q-k-2 by omega)
  linarith

theorem initialSize (P : Base p q n g k) (H : Scale R S B k)
    (u : Wrap n g R S B 0 0 i h) :
    n-h ≤ k+1 ∧ i ≤ k ∧ q+1 ≤ h := by
  have ub := (limits H u.2.1 u.2.2.2).2
  have hsize := maxSize P
  have hk := H.hk
  have hi := u.1
  have hh := u.2.2.1
  have len : n-h ≤ k+1 := by
    by_contra! l
    linarith [mul_le_mul_of_nonneg_left (show k+2 ≤ n-h by omega)
      (show 0 ≤ k+1 by omega)]
  have bound : i ≤ k := by
    by_contra! l
    linarith [mul_le_mul_of_nonneg_left (show k+1 ≤ n-h by omega)
      (show 0 ≤ k+1 by omega)]
  exact ⟨len,bound,by have := P.hkp; have := P.hn; omega⟩

/-- Two low wraps one block apart determine an integral slope. -/
theorem integralSlope (P : Base p q n g k) (H : Scale R S B k)
    (large : 2*n*B < R)
    (u : Wrap n g R S B 0 0 i h) (v : Wrap n g R S B (i+1) d j h')
    (hd : 0 ≤ d) :
    d = 0 ∧ g+i = (n-h)*h ∧ k ≤ n-h := by
  obtain ⟨len,_,low⟩ := initialSize P H u
  have hp := P.hp
  have gap := P.gap
  have hk := H.hk
  have hi := u.1
  have hn := u.2.2.1
  obtain ⟨inc,lo,_,ub⟩ := nextWrap H u v
  have hk2 : 2 ≤ k := by
    by_contra! h1
    have he : k = 1 := by omega
    have ha := P.hn
    have hb := P.hg
    have := mul_le_mul_of_nonneg_right (show 2 ≤ p-3 by omega) (show 0 ≤ q-3 by omega)
    subst k
    linarith [(limits H u.2.1 u.2.2.2).2,
      mul_le_mul_of_nonneg_left (show 1 ≤ h'-h by omega) (show (0 : ℤ) ≤ 1 by omega)]
  have step : h' = h+1 := by
    by_contra! ne
    linarith [mul_le_mul_of_nonneg_left (show 2 ≤ h'-h by omega) (show 0 ≤ k by omega)]
  rw [step] at lo
  have eq := parallel H large u.2.2.2 v.2.2.2 (by omega) v.2.1 (by omega)
    (by have := v.2.2.1; have := v.1; omega)
  rw [step] at eq
  have slope : g+i = (j+1)*h := by linarith
  have jl : k ≤ j+1 := by linarith
  have same : j+1 = n-h := by
    by_contra! ne
    have eqj : j+1 = k := by omega
    have eqh : h = n-(k+1) := by omega
    rw [eqj,eqh,P.hn,P.hg] at slope
    have := mul_pos (show 0 < p-k-1 by have := P.hkp; omega)
      (show 0 < q-k-1 by have := P.hkp; omega)
    linarith
  rw [same] at slope
  exact ⟨by omega,slope,by omega⟩

theorem noUnwrapped (P : Base p q n g k) (H : Scale R S B k)
    (large : 2*n*B < R)
    (u : Wrap n g R S B 0 0 i h) (e : i+1 = k+1) (v : Near R S B 1 k) : False := by
  obtain ⟨_,_,low⟩ := initialSize P H u
  have hp := P.hp
  have gap := P.gap
  have hk := P.hk
  have hkp := P.hkp
  have hn := u.2.2.1
  have eq := parallel H large u.2.2.2 v (by omega) (by omega) (by omega) (by omega)
  have hm := mul_le_mul_of_nonneg_left (show h ≤ n-k by omega) (show 0 ≤ k by omega)
  rw [P.hn] at hm
  rw [P.hg] at eq
  have := mul_pos (show 0 < p-k-1 by omega) (show 0 < q-k-1 by omega)
  linarith

/-- At the integral slope l the required multiple lies strictly between
two successive multiples of pq. Here l = n-h. -/
theorem noMultiple {l L : ℤ} (P : Base p q n g k)
    (hl : k ≤ l) (hu : l ≤ k+1) (hi : 0 ≤ i)
    (eq : g+i = l*(n-l)) (hit : L*(g+n)+(i+1) = l*(g-1)) : False := by
  rcases P with ⟨hp,gap,hk,hkp,rfl,rfl⟩
  have prod : i = l-(p-l-1)*(q-l-1) := by linarith
  have h₁ : 1 ≤ p-l-1 := by omega
  have h₂ : 3 ≤ q-l-1 := by omega
  have big := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ q-l-1 by omega)
  have hl3 : 3 ≤ l := by linarith
  have hi' : i ≤ l := by linarith
  have sm := mul_nonneg (show 0 ≤ p-l-2 by omega) (show 0 ≤ q-l-2 by omega)
  have hn : p+q-1 ≤ 3*l+2 := by linarith
  have hd : p+q-1-l*(l+1)-2*i-1 < 0 := by
    linarith [mul_le_mul_of_nonneg_right hl3 (show 0 ≤ l by omega)]
  have hm := mul_le_mul_of_nonneg_right (show l+2 ≤ p by omega)
    (show 0 ≤ q by omega)
  have hq := mul_le_mul_of_nonneg_left (show l+4 ≤ q by omega)
    (show 0 ≤ l+2 by omega)
  have hb : -(p*q) < p+q-1-l*(l+1)-2*i-1 := by linarith
  have pos := mul_nonneg (show 0 ≤ p by omega) (show 0 ≤ q by omega)
  have key : (L-(l-1))*(p*q) = p+q-1-l*(l+1)-2*i-1 := by linarith
  rcases le_or_gt (l-1) L with h | h
  · linarith [mul_nonneg (show 0 ≤ L-(l-1) by omega) pos]
  · linarith [mul_le_mul_of_nonneg_right (show L-(l-1) ≤ -1 by omega) pos]

theorem noHigh {L : ℤ} (P : Base p q n g k) (H : Scale R S B k)
    (large : 2*n*B < R) (u : Wrap n g R S B 0 0 i h)
    (eq : g+i = (n-h)*h) (hl : k ≤ n-h)
    (v : Near R S B (g-1) (L*(g+n)+(i+1))) : False := by
  obtain ⟨hu,_,low⟩ := initialSize P H u
  have hp := P.hp
  have gap := P.gap
  have hg : 1 ≤ g := by
    rw [P.hg]
    linarith [mul_le_mul_of_nonneg_right (show 1 ≤ p-1 by omega) (show 0 ≤ q-1 by omega)]
  have bound : h+(g-1) ≤ 2*n*h := by
    rw [P.hg,P.hn]
    have := mul_le_mul_of_nonneg_left (show q ≤ h by omega) (show 0 ≤ p by omega)
    linarith [mul_nonneg (show 0 ≤ 2*q-3 by omega) (show 0 ≤ h by omega),
      mul_nonneg (show 0 ≤ p by omega) (show 0 ≤ h by omega)]
  have w := u.2.2.2
  rw [add_zero,eq] at w
  have hit := exactHigh H large w v (by omega) hg bound
  exact noMultiple P hl hu u.1 (by rw [show n-(n-h)=h by ring]; exact eq) hit

/-- At most three positions are required for any 1 ≤ k ≤ p-3.
Choose an arbitrary wrap at (0,0), with first block i.
Try (i+1,0) and, if necessary, (i+1,1). The coordinates are (a,d). -/
theorem threePositions (P : Base p q n g k) (H : Scale R S B k)
    (large : 2*n*B < R) :
    ¬ Risk n g k R S B 0 0 ∨
      ∃ a, 1 ≤ a ∧ a ≤ k+1 ∧
        (¬ Risk n g k R S B a 0 ∨ ¬ Risk n g k R S B a 1) := by
  by_cases bad : Risk n g k R S B 0 0
  · obtain ⟨i,h,u⟩ := initial H.hk bad
    obtain ⟨_,ub,_⟩ := initialSize P H u
    have hi := u.1
    refine Or.inr ⟨i+1,by omega,by omega,?_⟩
    by_cases next : Risk n g k R S B (i+1) 0
    · right
      rcases next with ⟨j,h',v⟩ | ⟨_,e,v⟩ | ⟨e,_⟩
      · obtain ⟨_,eq,hl⟩ := integralSlope P H large u v (by omega)
        rintro (⟨j',h'',v'⟩ | ⟨e,_⟩ | ⟨_,L,w⟩)
        · have := (integralSlope P H large u v' (by omega)).1
          omega
        · omega
        · exact noHigh P H large u eq hl w
      · exact False.elim (noUnwrapped P H large u e v)
      · omega
    · exact Or.inl next
  · exact Or.inl bad

/-- Classification of all possible block pairs. The conclusion identifies
the two blocks containing the prescribed edge terms. -/
theorem classify {L : ℤ} (P : Base p q n g k) (H : Scale R S B k)
    (hd : 0 ≤ d) (hd1 : d ≤ 1) (ha : d ≤ a) (hak : a ≤ k+1)
    (hi : 0 ≤ i) (hin : i ≤ n) (hj : 0 ≤ j) (hjn : j ≤ n)
    (hh : 0 ≤ h) (hhg : h ≤ g-1) (hL : 0 ≤ L)
    (sum : h+i+j+d = n ∨ h+i+j+d = n+(g+n))
    (point : Near R S B h (L*(g+n)+i-n+a))
    (safe : ¬ Risk n g k R S B a d) :
    h = 0 ∧ L = 0 ∧ i = n-a ∧ j = a-d := by
  have hk := H.hk
  rcases sum with small | big
  · obtain ⟨lo,up⟩ := limits H hh point
    rcases lt_trichotomy L 1 with zero | one | two
    · have hl : L = 0 := by omega
      rw [hl,zero_mul] at point lo up
      by_cases h0 : h = 0
      · rw [h0,mul_zero] at lo up
        exact ⟨h0,hl,by omega,by omega⟩
      have kh := mul_le_mul_of_nonneg_left (show 1 ≤ h by omega) (show 0 ≤ k by omega)
      have one : h = 1 := by linarith [show 1 ≤ h by omega]
      rw [one] at small lo point
      simp only [mul_one] at lo
      rw [show 0+i-n+a = k by omega] at point
      exact False.elim (safe (Or.inr (Or.inl ⟨by omega,by omega,point⟩)))
    · rw [one,show 1*(g+n)+i-n+a = g+a+i by ring] at point
      exact False.elim (safe (Or.inl ⟨i,h,hi,hh,by omega,point⟩))
    · have size := maxSize P
      have sq : (k+1)*(k+2) ≤ g+n := by
        have hkp := P.hkp
        have gap := P.gap
        rw [P.hg,P.hn]
        have x := mul_le_mul_of_nonneg_right (show k+1 ≤ p by omega)
          (show 0 ≤ k+2 by omega)
        have y := mul_le_mul_of_nonneg_left (show k+2 ≤ q by omega)
          (show 0 ≤ p by omega)
        linarith
      have hlow := mul_le_mul_of_nonneg_right (show 2 ≤ L by omega)
        (show 0 ≤ g+n by omega)
      have hhigh := mul_le_mul_of_nonneg_left (show h ≤ n by omega)
        (show 0 ≤ k+1 by omega)
      linarith
  · rw [show h = g-1 by omega,show L*(g+n)+i-n+a = L*(g+n)+a by omega] at point
    exact False.elim (safe (Or.inr (Or.inr ⟨by omega,L,point⟩)))

/-- The integer w is the sum of the two quotients on reduction modulo m.
The numerator range forces w = 0 or w = -1. -/
theorem level {r e e₀ w : ℤ}
    (gn : 0 < g) (ng : 0 < n) (rg : g < r)
    (he : 0 ≤ e) (hed : e ≤ g*(r-1))
    (he₀ : 1-g ≤ e₀) (he₁ : e₀ < r) (eq : e = h*r+e₀)
    (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (hi : 0 ≤ i) (hin : i ≤ n) (hj : 0 ≤ j) (hjn : j ≤ n)
    (sum : h+i+j+d = n-w*(g+n)) :
    0 ≤ h ∧ h ≤ g-1 ∧ (h+i+j+d = n ∨ h+i+j+d = n+(g+n)) := by
  have hh : 0 ≤ h := by
    by_contra! bad
    linarith [mul_le_mul_of_nonneg_right (show h ≤ -1 by omega) (show 0 ≤ r by omega)]
  have hgh : h ≤ g-1 := by
    by_contra! bad
    linarith [mul_le_mul_of_nonneg_right (show g ≤ h by omega) (show 0 ≤ r by omega)]
  have gw : 0 ≤ g+n := by omega
  have wu : w ≤ 0 := by
    by_contra! bad
    linarith [mul_le_mul_of_nonneg_right (show 1 ≤ w by omega) gw]
  have wl : -1 ≤ w := by
    by_contra! bad
    linarith [mul_le_mul_of_nonneg_right (show w ≤ -2 by omega) gw]
  refine ⟨hh,hgh,?_⟩
  rcases (show w = 0 ∨ w = -1 by omega) with rfl | rfl
  · left
    linarith
  · right
    linarith

/-- Obtain the strip about the common line from the first block equation
and the two-sided bound on the Bézout parameter z. -/
theorem nearFromIndices {r s U G e e₀ u z : ℤ}
    (hs : 0 < s) (hU : 0 ≤ U) (hu : U ≤ s)
    (hk : 1 ≤ k) (hkg : k ≤ g) (hG : G = g+p-1)
    (hu₀ : 0 ≤ u) (hug : u ≤ g)
    (lo : -G ≤ e₀) (up : e₀ ≤ G) (eq : e = h*r+e₀)
    (zlo : -(p-2)*s < z*s-U*e) (zup : z*s-U*e < (p-2)*s)
    (first : r*f = g-k-u+k*e+z) :
    Near (r*s) ((k*s+U)*r) (s*(k+2)*G) h f := by
  have gp : 0 ≤ G := by omega
  have kp : 0 ≤ k*s+U := by
    linarith [mul_nonneg (show 0 ≤ k by omega) hs.le]
  have cost := mul_le_mul_of_nonneg_right hu gp
  have id : r*s*f-(k*s+U)*r*h =
      s*(g-k-u)+(k*s+U)*e₀+(z*s-U*e) := by
    rw [show r*s*f=s*(r*f) by ring,first,eq]
    ring
  unfold Near
  rw [id]
  have bd : s*G = s*g+s*(p-1) := by rw [hG]; ring
  constructor
  · linarith [mul_le_mul_of_nonneg_left (show -g ≤ g-k-u by omega) hs.le,
      mul_le_mul_of_nonneg_left lo kp]
  · linarith [mul_le_mul_of_nonneg_left (show g-k-u ≤ g by omega) hs.le,
      mul_le_mul_of_nonneg_left up kp]

/-- The slope estimate uses both original nonnegative reciprocal indices. -/
theorem bezoutError {s t D E U V I J K e c z : ℤ}
    (hp : 5 ≤ p) (hs : 2*(D+E)-1 ≤ s) (ht : 2*(D+E)-1 ≤ t)
    (hD : p ≤ D) (hE : p ≤ E) (hU : U < s)
    (hI : I ≤ U+E) (hJ : J ≤ E) (hK : K ≤ p-3)
    (he : 0 ≤ e) (hed : e ≤ D) (hc : 0 ≤ c) (bez : -1 ≤ U*t-V*s)
    (left : 0 ≤ I-e*U+z*s) (right : 0 ≤ J+e*V+(K-c-z)*t) :
    -(p-2)*s < z*s-U*e ∧ z*s-U*e < (p-2)*s := by
  have sp : 0 < s := by omega
  have tp : 0 < t := by omega
  constructor
  · linarith [mul_le_mul_of_nonneg_right (show 2 ≤ p-2 by omega) sp.le]
  · by_contra! fail
    have jb := mul_le_mul_of_nonneg_right (show J+1 ≤ t by omega) sp.le
    have kb := mul_le_mul_of_nonneg_right (show K-c ≤ p-3 by omega)
      (mul_nonneg sp.le tp.le)
    linarith [mul_le_mul_of_nonneg_right fail tp.le, mul_nonneg right sp.le,
      mul_le_mul_of_nonneg_left bez he]

/-- From the two exact block decompositions and admissibility to the
only possible pair of blocks at a position free of interference. -/
theorem blockPair {s t r U V I J K e c z u v L M : ℤ}
    (P : Base p q n g k) (hr : 2*(k+2)*(g+p-1) < r)
    (hs : 2*((g+n)*r)-1 ≤ s) (ht : 2*((g+n)*r)-1 ≤ t)
    (hpD : p ≤ g*(r-1)) (hpE : p ≤ n*r+g)
    (hU : 0 < U) (hus : U < s) (hI : I ≤ U+(n*r+g)) (hJ : J ≤ n*r+g)
    (hK : K ≤ p-3) (bez : -1 ≤ U*t-V*s)
    (hd : 0 ≤ d) (hd1 : d ≤ 1) (ha : d ≤ a) (hak : a ≤ k+1)
    (he : 0 ≤ e) (hed : e ≤ g*(r-1)) (hc : 0 ≤ c) (hcp : c ≤ p-2)
    (left : 0 ≤ I-e*U+z*s) (right : 0 ≤ J+e*V+(K-c-z)*t)
    (hi : 0 ≤ i) (hin : i ≤ n) (hj : 0 ≤ j) (hjn : j ≤ n)
    (hu : 0 ≤ u) (hug : u ≤ g) (hv : 0 ≤ v) (hvg : v ≤ g)
    (hL : 0 ≤ L)
    (b₁ : (n-a)*r+g-k+k*e+z = L*((g+n)*r)+i*r+u)
    (b₂ : (a-d)*r+p+k-1-(k+1)*e-c-z = M*((g+n)*r)+j*r+v)
    (safe : ¬ Risk n g k (r*s) ((k*s+U)*r) (s*(k+2)*(g+p-1)) a d) :
    i = n-a ∧ j = a-d ∧ u = g-k+k*e+z ∧ v = p+k-1-(k+1)*e-c-z := by
  have hp := P.hp
  have hk := P.hk
  have hkp := P.hkp
  have hn : 0 < n := by have := P.hn; have := P.gap; omega
  have hkg : k ≤ g := by
    rw [P.hg]
    have gap := P.gap
    linarith [mul_le_mul_of_nonneg_left (show 1 ≤ q-1 by omega) (show 0 ≤ p-1 by omega)]
  have rg : g+p-1 < r := by
    linarith [mul_le_mul_of_nonneg_right (show 1 ≤ 2*(k+2) by omega)
      (show 0 ≤ g+p-1 by omega)]
  have sp : 0 < s := by omega
  have rp : 0 < r := by omega
  have H : Scale (r*s) ((k*s+U)*r) (s*(k+2)*(g+p-1)) k := by
    refine ⟨mul_pos (mul_pos sp (by omega)) (by omega),?_,?_,?_,hk⟩
    · linarith [mul_lt_mul_of_pos_right hr sp]
    · linarith [mul_pos hU rp]
    · linarith [mul_lt_mul_of_pos_right hus rp]
  have s₁ : 2*(g*(r-1)+(n*r+g))-1 ≤ s := by linarith
  have t₁ : 2*(g*(r-1)+(n*r+g))-1 ≤ t := by linarith
  obtain ⟨zl,zu⟩ := bezoutError hp s₁ t₁ hpD hpE hus hI hJ hK he hed hc bez left right
  let H₀ := n-d-i-j-(L+M)*(g+n)
  let e₀ := g+p-1-c-u-v
  have eq : e = H₀*r+e₀ := by unfold H₀ e₀; linarith
  have el : 1-g ≤ e₀ := by unfold e₀; omega
  have eu : e₀ ≤ g+p-1 := by unfold e₀; omega
  obtain ⟨hh,hhg,sum⟩ := level (by omega : 0 < g) hn (by omega : g < r) he hed
    el (by omega) eq hd hd1 hi hin hj hjn (w := L+M) (by unfold H₀; ring)
  have point := nearFromIndices sp hU.le hus.le hk hkg (G := g+p-1) rfl hu hug
    (by omega) eu eq zl zu (f := L*(g+n)+i-n+a) (by linarith)
  obtain ⟨h0,l0,ib,jb⟩ := classify P H hd hd1 ha hak hi hin hj hjn hh hhg hL sum point safe
  rw [h0,zero_mul,zero_add] at eq
  rw [l0,ib] at b₁
  unfold e₀ at eq
  exact ⟨ib,jb,by linarith,by linarith⟩

/-- Apply the two zero intervals of the binary polynomial at the local
offsets supplied by blockPair. The remaining bounds are from SignStrip.bounds. -/
theorem edges {e c z u v : ℤ}
    (hk : 1 ≤ k) (hkp : k ≤ p-3)
    (he : 0 ≤ e) (hc : 0 ≤ c) (hz : -1 ≤ z) (hez : 0 < e → 0 ≤ z)
    (hzc : z ≤ p-3+e-c) (hlast : e = 1 → z = 0 → c ≤ p-3)
    (hug : u ≤ g) (hu : ¬ (2 ≤ g-u ∧ g-u < p)) (hv : ¬ (2 ≤ v ∧ v < p))
    (one : u = g-k+k*e+z) (two : v = p+k-1-(k+1)*e-c-z) :
    (e = 0 ∧ c = 0 ∧ z = k-1 ∧ u = g-1 ∧ v = p) ∨
    (e = 1 ∧ c = p-3 ∧ z = 0 ∧ u = g ∧ v = 1) := by
  by_cases h0 : e = 0
  · subst e
    simp only [mul_zero] at one two
    left
    omega
  · have hz0 := hez (by omega)
    have he1 : e = 1 := by
      linarith [mul_le_mul_of_nonneg_right hk (show 0 ≤ e-1 by omega),
        show 1 ≤ e by omega]
    subst e
    simp only [mul_one] at one two
    have := hlast rfl (by omega)
    right
    omega

end Quinary.SignStripBlocks
