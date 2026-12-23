import Math.NumberTheory.Cyclotomic.Quinary.SignStripGap

/-!
# A4. Halving the cutoff for the inverse interval

Companion to §4.7 of notes/coordinated-proof/README.md.
Proof supplied by a model of OpenAI.

The angle split replaces the former assumption 4*B < R by the condition
2*B < R in Scale. As in §4.6 the coordinates are the two displacements
(a,b). The theorem chooseHalf selects the blocks, and halfPair recovers
the offsets under the two block decompositions.
-/

namespace Quinary.SignStripBlocks

variable {p q n g k R S B h h' i j a b v w L : ℤ}

/-- In the upper half of the slope interval we may also use a = q+k. -/
def Allowed (p q n k R S a b : ℤ) : Prop :=
  Position p q n k a b ∨
    ((2*k+1)*R ≤ 2*S ∧ a = q+k ∧ 0 ≤ b ∧ b ≤ 2*k+1 ∧ (b ≤ p-1 ∨ q ≤ b))

theorem allowedBounds (P : Base p q n g k) (pos : Allowed p q n k R S a b) :
    0 ≤ b ∧ b ≤ a ∧ a ≤ n ∧ (a ≤ p-1 ∨ q ≤ a) ∧ (b ≤ p-1 ∨ q ≤ b) := by
  have := P.hkp
  have := P.gap
  have := P.hn
  have := P.hk
  unfold Allowed Position at pos
  omega

theorem halfUnwrapped (P : Base p q n g k) (H : Scale R S B k)
    (pos : Allowed p q n k R S a b) (hh : 0 ≤ h) (hj : 0 ≤ j)
    (gap : i ≤ p-1 ∨ q ≤ i) (sum : h+i+j+a-b = n)
    (u : Near R S B h (i-n+a)) : h = 0 ∧ i = n-a ∧ j = b := by
  rcases pos with base | ⟨half,ea,_,ub,_⟩
  · exact unwrapped P H base hh hj gap sum u
  have hk := H.hk
  have hn := P.hn
  have diff := P.gap
  obtain ⟨lo,up⟩ := limits H hh u
  by_cases z : h = 0
  · rw [z,mul_zero] at lo up
    omega
  have st : h = 1 := by
    by_contra ne
    have two : 2 ≤ h := by omega
    linarith [mul_le_mul_of_nonneg_left two (show 0 ≤ k by omega)]
  rw [st,mul_one] at lo up
  rw [st,show i-n+a = k by omega] at u
  linarith [u.1,H.small]

/-- The second low point lies one step to the right and k steps up. -/
theorem lowStep (P : Base p q n g k) (H : Scale R S B k)
    (u : Wrap n g R S B 0 0 i h) (m : Wrap n g R S B (i+1) 1 j h') :
    n-h = k+1 ∧ Near R S B (h+1) (g+i+k) := by
  obtain ⟨len,_,_⟩ := initialSize P H u
  have hk := H.hk
  obtain ⟨inc,lo,_,endpt⟩ := nextWrap H u m
  have lb := mul_le_mul_of_nonneg_left (show 1 ≤ h'-h by omega) (show 0 ≤ k by omega)
  have sj : j+1 = k := by linarith
  have st : h' = h+1 := by
    by_contra ne
    linarith [mul_le_mul_of_nonneg_left (show 2 ≤ h'-h by omega) (show 0 ≤ k by omega)]
  have a₁ := m.2.2.2
  rw [st,show g+(i+1)+j=g+i+k by omega] at a₁
  exact ⟨by omega,a₁⟩

/-- A later high point cannot jump by a full period in this window. -/
theorem noLater (P : Base p q n g k) (H : Scale R S B k)
    {v₀ w₀ L₀ : ℤ} (old : Near R S B (g-v₀) (L₀*(g+n)+w₀))
    (new : Near R S B (g-v) (L*(g+n)+w))
    (vl : v₀ ≤ v) (vu : v-v₀ ≤ q-2) (wl : 0 ≤ w₀) (inc : w₀ < w)
    (wu : w ≤ q+k) : False := by
  have hp := P.hp
  have hk := H.hk
  have hkp := P.hkp
  have gap := P.gap
  have ga : g+n = p*q := by rw [P.hg,P.hn]; ring
  have bn : (k+1)*(q-2)+w < g+n := by
    rw [ga]
    linarith [mul_le_mul_of_nonneg_right (show k+1 ≤ p-2 by omega)
      (show 0 ≤ q-2 by omega)]
  have posg : 0 ≤ g+n := by
    rw [ga]
    exact mul_nonneg (by omega) (by omega)
  rcases le_or_gt L₀ L with le | lt
  · have lf := mul_le_mul_of_nonneg_right le posg
    have := (spacing H old new (by omega)).1
    omega
  · have less := mul_le_mul_of_nonneg_right (show L+1 ≤ L₀ by omega) posg
    have ku := mul_nonneg (show 0 ≤ k+1 by omega) (show 0 ≤ q-2 by omega)
    have dec : L*(g+n)+w < L₀*(g+n)+w₀ := by linarith
    have bnd := (spacing H new old dec).2.2
    linarith [mul_le_mul_of_nonneg_left vu (show 0 ≤ k+1 by omega)]

/-- All high obstructions at level g-1 with a small offset are harmless. -/
theorem farShift (P : Base p q n g k) (H : Scale R S B k)
    (u : Wrap n g R S B 0 0 i h)
    (pt : Near R S B (g-1) (L*(g+n)+w)) (wl : 0 ≤ w) (wu : w ≤ k+1) :
    ∃ a b, Allowed p q n k R S a b ∧ Clear n g R S B a b := by
  obtain ⟨len,ub,_⟩ := initialSize P H u
  have hi := u.1
  have hp := P.hp
  have gap := P.gap
  have hk := H.hk
  have hkp := P.hkp
  have hn := P.hn
  refine ⟨q+k-1,k+1,Or.inl (by unfold Position; omega),?_,?_⟩
  · rintro ⟨j,h',m⟩
    obtain ⟨inc,lo,up,last⟩ := compareWrap H u m (by omega)
    have st : h'-h ≤ 2 := by
      by_contra ne
      have three : 3 ≤ h'-h := by omega
      linarith [mul_le_mul_of_nonneg_left three (show 0 ≤ k by omega)]
    by_cases e : h'-h = 1
    · rw [e] at up
      linarith [m.1]
    · rw [show h'-h=2 by omega] at up lo last
      have iz : i = 0 := by linarith
      linarith [m.1]
  · rintro ⟨v,w',L',vl,vu,wl',wu',new⟩
    exact noLater P H pt new vl (by omega) wl (by omega) (by omega)

/-- Sizes forced by a low step. With i positive the bound on q is
even, so oddness of q improves it by one. -/
theorem lowSizes (P : Base p q n g k) (H : Scale R S B k)
    (u : Wrap n g R S B 0 0 i h) (len : n-h = k+1)
    (pos : 1 ≤ i) (odd : q ≠ 2*k+2) :
    i ≤ k-2 ∧ q ≤ 2*k+1 := by
  have up := (limits H u.2.1 u.2.2.2).2
  have sz := maxSize P
  rw [show h=n-(k+1) by omega] at up
  have ib : i ≤ k-2 := by linarith
  rcases P with ⟨hp,gap,hk,hkp,hn,hg⟩
  rw [hg,hn] at up
  have := mul_le_mul_of_nonneg_right (show 1 ≤ p-k-2 by omega)
    (show 0 ≤ q-k-2 by omega)
  have qb : q ≤ 2*k+2 := by linarith
  omega

/-- Below the half slope the area estimate of §4.6 still applies.
The integer i supplies an extra unit in the upper estimate. -/
theorem lowerHalf (P : Base p q n g k) (H : Scale R S B k)
    (u : Wrap n g R S B 0 0 i h) (len : n-h = k+1) (hi : 1 ≤ i)
    (half : 2*S < (2*k+1)*R) : ¬ High n g R S B (i+1) (i-1) := by
  have rp : 0 < R := by linarith [H.pos,H.small]
  have a₀ := u.2.2.2
  have tiny : 2*(g+i-k*h) ≤ h := by
    by_contra! fail
    have := mul_le_mul_of_nonneg_left (show h+1 ≤ 2*(g+i-k*h) by omega) rp.le
    linarith [mul_le_mul_of_nonneg_right half.le u.2.1,a₀.2,H.small]
  have area := lowArea P u.1 len tiny
  rintro ⟨v,w,L,vl,vu,wl,wu,pt⟩
  obtain ⟨_,ub,_⟩ := initialSize P H u
  have hn := P.hn
  have hp := P.hp
  have gap := P.gap
  have hk := H.hk
  have hkp := P.hkp
  have gn : g+n = p*q := by rw [P.hg,P.hn]; ring
  have gl : k*(k+3)+1 ≤ g+n := by
    rw [gn]
    have ma := mul_le_mul_of_nonneg_right (show k+3 ≤ q by omega) (show 0 ≤ k by omega)
    have mb := mul_le_mul_of_nonneg_right (show k+1 ≤ p by omega) (show 0 ≤ q by omega)
    linarith
  have posg : 0 ≤ g+n := by
    rw [gn]
    exact mul_nonneg (by omega) (by omega)
  have ht : 0 ≤ h+(g-v) := by
    linarith [mul_nonneg (show 0 ≤ k by omega) (show 0 ≤ k by omega),
      show v ≤ 2 by omega]
  rcases lt_or_ge L (k-1) with ll | lr
  · have lmul := mul_le_mul_of_nonneg_right (show L ≤ k-2 by omega) posg
    have below : (g+0+i)+(L*(g+n)+w)+1 ≤ k*(h+(g-v)) := by
      rw [show h+(g-v) = g+n-(k+1+v) by omega]
      linarith [mul_le_mul_of_nonneg_left (show v ≤ 2 by omega) (show 0 ≤ k by omega),
        show i+w ≤ n by omega]
    linarith [mul_le_mul_of_nonneg_left below rp.le,
      mul_le_mul_of_nonneg_right H.low ht,a₀.1,pt.1,H.small]
  · have lmul := mul_le_mul_of_nonneg_right lr posg
    have above : (2*k+1)*(h+(g-v))+2 ≤ 2*((g+0+i)+(L*(g+n)+w)) := by
      rw [show h+(g-v) = g+n-(k+1+v) by omega]
      linarith [mul_le_mul_of_nonneg_left vl (show 0 ≤ 2*k+1 by omega),
        show 2 ≤ i+w by omega]
    linarith [mul_le_mul_of_nonneg_left above rp.le,
      mul_le_mul_of_nonneg_right half.le ht,a₀.2,pt.2,H.small]

/-- Comparing two high points in consecutive rows. -/
theorem highNeighbor (P : Base p q n g k) (H : Scale R S B k)
    (ub : i ≤ k) (hi : 0 ≤ i)
    (old : Near R S B (g-2) (L*(g+n)+(i+1))) {M : ℤ}
    (new : Near R S B (g-1) (M*(g+n)+w)) (wl : i < w) (wu : w ≤ q+k) :
    i+k+1 ≤ w ∧ w ≤ i+k+2 := by
  have hp := P.hp
  have gap := P.gap
  have hk := H.hk
  have hkp := P.hkp
  have gn : g+n = p*q := by rw [P.hg,P.hn]; ring
  have big : q+2*k+2 < g+n := by
    rw [gn]
    linarith [mul_le_mul_of_nonneg_right hp (show 0 ≤ q by omega)]
  have rp : 0 < R := by linarith [H.pos,H.small]
  let d := M*(g+n)+w-(L*(g+n)+(i+1))
  have pt : Near R S (2*B) 1 d := by
    unfold Near d
    constructor <;> linarith [old.1,old.2,new.1,new.2]
  have dl : k ≤ d := by
    by_contra! bad
    linarith [pt.1,H.small,H.low,mul_le_mul_of_nonneg_left (show d ≤ k-1 by omega) rp.le]
  have du : d ≤ k+1 := by
    by_contra! bad
    linarith [pt.2,H.small,H.high,mul_le_mul_of_nonneg_left (show k+2 ≤ d by omega) rp.le]
  unfold d at dl du
  have gp : 0 ≤ g+n := by omega
  rcases lt_trichotomy M L with l | e | r
  · linarith [mul_le_mul_of_nonneg_right (show M+1 ≤ L by omega) gp]
  · subst M
    omega
  · linarith [mul_le_mul_of_nonneg_right (show L+1 ≤ M by omega) gp]

/-- In the upper half a further low wrap two levels up has a unique
increment. The selected positions exclude it on at least one side. -/
theorem wideLow (H : Scale R S B k) (u : Wrap n g R S B 0 0 i h)
    (len : n-h = k+1) (hi : 1 ≤ i) (step : Near R S B (h+1) (g+i+k))
    (half : (2*k+1)*R ≤ 2*S) (ai : i+k < a) (bu : b ≤ 2*k+1)
    (avoid : b ≤ i+k+1 ∨ i+2*k+1 < a) :
    ¬ ∃ j h', Wrap n g R S B a (a-b) j h' := by
  rintro ⟨j,h',m⟩
  have hk := H.hk
  have mj := m.1
  obtain ⟨inc,lo,_,last⟩ := compareWrap H u m (by omega)
  have jump := spacing H step m.2.2.2 (by omega)
  have st : h' = h+2 := by
    by_contra ne
    have three : 3 ≤ h'-h := by have := jump.1; omega
    linarith [mul_le_mul_of_nonneg_left three (show 0 ≤ k by omega)]
  have eq : a+j-i = 2*k+1 := by
    have up := jump.2.2
    rw [st,show h+2-(h+1)=1 by ring] at up
    have low : 2*k+1 ≤ a+j-i := by
      by_contra! bad
      have rp : 0 < R := by linarith [H.pos,H.small]
      have cost := mul_le_mul_of_nonneg_left (show a+j-i ≤ 2*k by omega) rp.le
      have pt := m.2.2.2.1
      rw [st] at pt
      linarith [u.2.2.2.2,H.small]
    linarith
  omega

/-- A high point at g-2 with offset i+1 leaves two possible offsets
at g-1. Choose a displacement according to the binary support gap. -/
theorem upperHalf (P : Base p q n g k) (H : Scale R S B k)
    (u : Wrap n g R S B 0 0 i h) (len : n-h = k+1) (hi : 1 ≤ i)
    (step : Near R S B (h+1) (g+i+k)) (half : (2*k+1)*R ≤ 2*S)
    (odd : q ≠ 2*k+2)
    (pt : Near R S B (g-2) (L*(g+n)+(i+1))) :
    ∃ a b, Allowed p q n k R S a b ∧ Clear n g R S B a b := by
  obtain ⟨ib,qb⟩ := lowSizes P H u len hi odd
  have hp := P.hp
  have gap := P.gap
  have hk := H.hk
  have hkp := P.hkp
  have hn := P.hn
  let D := i+k+1
  by_cases support : D ≤ p-1 ∨ q ≤ D
  · have pos : Position p q n k D i := by unfold Position; unfold D at *; omega
    have low := wideLow H u len hi step half (a := D) (b := i)
      (by unfold D; omega) (by omega) (by unfold D; omega)
    by_cases high : High n g R S B D i
    · obtain ⟨v,w,M,vl,vu,wl,wu,new⟩ := high
      have e : v = 1 := by
        by_contra ne
        exact noLater P H pt new (by omega) (by unfold D at *; omega)
          (by omega) (by omega) (by unfold D at *; omega)
      rw [e] at new
      have we : w = D := by
        have := highNeighbor P H (by omega) (by omega) pt new (by omega)
          (by unfold D at *; omega)
        unfold D at *
        omega
      refine ⟨q+k,D,Or.inr ⟨half,rfl,by unfold D; omega,by unfold D; omega,support⟩,
        wideLow H u len hi step half (by omega) (by unfold D; omega)
          (by unfold D; omega),?_⟩
      rintro ⟨v',w',M',vl',vu',wl',wu',last⟩
      exact noLater P H new last vl' (by unfold D at *; omega)
        (by omega) (by omega) wu'
    · exact ⟨D,i,Or.inl pos,low,high⟩
  · have miss : i+k+1 < q := by unfold D at *; omega
    refine ⟨q+k,q,Or.inr ⟨half,rfl,by omega,qb,Or.inr le_rfl⟩,
      wideLow H u len hi step half (by omega) qb (by omega),?_⟩
    rintro ⟨v,w,M,vl,vu,wl,wu,new⟩
    by_cases e : v = 1
    · rw [e] at new
      have := highNeighbor P H (by omega) (by omega) pt new (by omega) wu
      omega
    · exact noLater P H pt new (by omega) (by omega) (by omega) (by omega) wu

/-- Complete the case distinction after the second low obstruction. -/
theorem afterLow (P : Base p q n g k) (H : Scale R S B k)
    (odd : q ≠ 2*k+2)
    (u : Wrap n g R S B 0 0 i h) (m : Wrap n g R S B (i+1) 1 j h') :
    ∃ a b, Allowed p q n k R S a b ∧ Clear n g R S B a b := by
  obtain ⟨len,step⟩ := lowStep P H u m
  have hi := u.1
  have ib := (initialSize P H u).2.1
  have hp := P.hp
  have gap := P.gap
  have hk := H.hk
  have hkp := P.hkp
  have hn := P.hn
  by_cases e : i = 0
  · subst i
    by_cases high : High n g R S B (k+1) k
    · obtain ⟨v,w,L,vl,vu,wl,wu,pt⟩ := high
      rw [show v = 1 by omega] at pt
      exact farShift P H u pt (by omega) wu
    refine ⟨k+1,k,Or.inl (by unfold Position; omega),?_,high⟩
    rintro ⟨j',h'',m'⟩
    obtain ⟨_,lo,_,last⟩ := compareWrap H u m' (by omega)
    have inc := (spacing H step m'.2.2.2 (by have := m'.1; omega)).1
    have two : 2 ≤ h''-h := by omega
    linarith [mul_le_mul_of_nonneg_left two (show 0 ≤ k by omega)]
  · have pos : 1 ≤ i := by omega
    by_cases high : High n g R S B (i+1) (i-1)
    · have half : (2*k+1)*R ≤ 2*S := by
        by_contra! bad
        exact lowerHalf P H u len pos bad high
      obtain ⟨v,w,L,vl,vu,wl,wu,pt⟩ := high
      by_cases ev : v = 1
      · rw [ev] at pt
        exact farShift P H u pt (by omega) (by omega)
      · rw [show v = 2 by omega,show w = i+1 by omega] at pt
        exact upperHalf P H u len pos step half odd pt
    refine ⟨i+1,i-1,Or.inl (by unfold Position; omega),?_,high⟩
    rintro ⟨j',h'',v⟩
    obtain ⟨inc,lo,_,last⟩ := compareWrap H u v (by omega)
    linarith [mul_le_mul_of_nonneg_left (show 1 ≤ h''-h by omega) (show 0 ≤ k by omega)]

/-- The new selection theorem. Scale only requires 2*B < R.
The condition on q follows from oddness. -/
theorem chooseHalf (P : Base p q n g k) (H : Scale R S B k) (odd : q ≠ 2*k+2) :
    ∃ a b, Allowed p q n k R S a b ∧ Clear n g R S B a b := by
  have hp := P.hp
  have hk := H.hk
  have hkp := P.hkp
  have hn := P.hn
  have gap := P.gap
  by_cases first : ∃ i h, Wrap n g R S B 0 0 i h
  · obtain ⟨i,h,u⟩ := first
    have hi := u.1
    have ub := (initialSize P H u).2.1
    by_cases low : ∃ j h', Wrap n g R S B (i+1) 1 j h'
    · obtain ⟨j,h',m⟩ := low
      exact afterLow P H odd u m
    by_cases high : High n g R S B (i+1) i
    · obtain ⟨a,pos,safe⟩ := escapeHigh P H u high
      exact ⟨a,i+1,Or.inl pos,safe⟩
    · refine ⟨i+1,i,Or.inl (by unfold Position; omega),?_,high⟩
      rwa [show i+1-i=1 by ring]
  · refine ⟨0,0,Or.inl (by unfold Position; omega),?_,?_⟩
    · rwa [sub_zero]
    · rintro ⟨v,w,L,vl,vu,_⟩
      omega

/-- Both alternatives for the modular quotient sum, now for arbitrary
nonnegative displacement difference a-b. -/
theorem halfBlocks (P : Base p q n g k) (H : Scale R S B k)
    (pos : Allowed p q n k R S a b) (clear : Clear n g R S B a b)
    (hi : 0 ≤ i) (hin : i ≤ n) (gap : i ≤ p-1 ∨ q ≤ i)
    (hj : 0 ≤ j) (hjn : j ≤ n)
    (hh : 0 ≤ h) (hhg : h ≤ g-1) (hL : 0 ≤ L)
    (sum : h+i+j+(a-b) = n ∨ h+i+j+(a-b) = n+(g+n))
    (pt : Near R S B h (L*(g+n)+i-n+a)) :
    h = 0 ∧ L = 0 ∧ i = n-a ∧ j = b := by
  have hk := H.hk
  obtain ⟨hb,ba,_⟩ := allowedBounds P pos
  rcases sum with low | high
  · rcases lt_trichotomy L 1 with zero | one | two
    · have z : L = 0 := by omega
      rw [z,zero_mul,zero_add] at pt
      obtain ⟨h0,ib,jb⟩ := halfUnwrapped P H pos hh hj gap (by omega) pt
      exact ⟨h0,z,ib,jb⟩
    · rw [one,show 1*(g+n)+i-n+a = g+a+i by ring] at pt
      exact False.elim (clear.1 ⟨i,h,hi,hh,by omega,pt⟩)
    · have size := maxSize P
      have sq : (k+1)*(k+2) ≤ g+n := by
        have hkp := P.hkp
        have diff := P.gap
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
      linarith [(limits H hh pt).2]
  · apply False.elim
    apply clear.2
    refine ⟨g-h,i-n+a,L,by omega,by omega,by omega,by omega,?_⟩
    rwa [show g-(g-h) = h by ring,show L*(g+n)+(i-n+a) = L*(g+n)+i-n+a by ring]

/-- Apply the gap argument to the exact block decompositions. -/
theorem halfPair {s t r U V I J K e c z u v L M : ℤ}
    (P : Base p q n g k) (hr : 2*(k+2)*(g+p-1) < r)
    (hs : 2*((g+n)*r)-1 ≤ s) (ht : 2*((g+n)*r)-1 ≤ t)
    (hpD : p ≤ g*(r-1)) (hpE : p ≤ n*r+g)
    (hU : 0 < U) (hus : U < s) (hI : I ≤ U+(n*r+g)) (hJ : J ≤ n*r+g)
    (hK : K ≤ p-3) (bez : -1 ≤ U*t-V*s)
    (pos : Allowed p q n k (r*s) ((k*s+U)*r) a b) (gap : i ≤ p-1 ∨ q ≤ i)
    (he : 0 ≤ e) (hed : e ≤ g*(r-1)) (hc : 0 ≤ c) (hcp : c ≤ p-2)
    (left : 0 ≤ I-e*U+z*s) (right : 0 ≤ J+e*V+(K-c-z)*t)
    (hi : 0 ≤ i) (hin : i ≤ n) (hj : 0 ≤ j) (hjn : j ≤ n)
    (hu : 0 ≤ u) (hug : u ≤ g) (hv : 0 ≤ v) (hvg : v ≤ g)
    (hL : 0 ≤ L)
    (b₁ : (n-a)*r+g-k+k*e+z = L*((g+n)*r)+i*r+u)
    (b₂ : b*r+p+k-1-(k+1)*e-c-z = M*((g+n)*r)+j*r+v)
    (safe : Clear n g (r*s) ((k*s+U)*r) (s*(k+2)*(g+p-1)) a b) :
    i = n-a ∧ j = b ∧ u = g-k+k*e+z ∧ v = p+k-1-(k+1)*e-c-z := by
  obtain ⟨hb,ba,an,_⟩ := allowedBounds P pos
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
  let H₀ := n-(a-b)-i-j-(L+M)*(g+n)
  let e₀ := g+p-1-c-u-v
  have eq : e = H₀*r+e₀ := by unfold H₀ e₀; linarith
  have el : 1-g ≤ e₀ := by unfold e₀; omega
  have eu : e₀ ≤ g+p-1 := by unfold e₀; omega
  obtain ⟨hh,hhg,sum⟩ := gapLevel (by omega : 0 < g) hn (by omega : g < r) he hed
    el (by omega) eq (a := a) (b := b) (by omega) (by omega) hi hin hj hjn (W := L+M) (by unfold H₀; ring)
  have point := nearFromIndices sp hU.le hus.le hk hkg (G := g+p-1) rfl hu hug
    (by omega) eu eq zl zu (f := L*(g+n)+i-n+a) (by linarith)
  obtain ⟨h0,l0,ib,jb⟩ :=
    halfBlocks P H pos safe hi hin gap hj hjn hh hhg hL sum point
  rw [h0,zero_mul,zero_add] at eq
  rw [l0,ib] at b₁
  unfold e₀ at eq
  exact ⟨ib,jb,by linarith,by linarith⟩

end Quinary.SignStripBlocks
