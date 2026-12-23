import Math.NumberTheory.Cyclotomic.Quinary.SignStripBlocks

/-!
# A4. Using the gap between the two families of binary blocks

Companion to §4.6 of notes/coordinated-proof/README.md.
Proof supplied by a model of OpenAI.

The coordinates here are (a,b) with b = a-d in SignStripBlocks.
The hypotheses still describe the block model, before instantiation
from the primes and the cyclotomic identities.
-/
namespace Quinary.SignStripBlocks

variable {p q n g k R S B h h' i j a b v w L : ℤ}

def High (n g R S B a b : ℤ) : Prop :=
  ∃ v w L : ℤ, 1 ≤ v ∧ v ≤ a-b ∧ b+v ≤ w ∧ w ≤ a ∧
    Near R S B (g-v) (L*(g+n)+w)

def Clear (n g R S B a b : ℤ) : Prop :=
  (¬ ∃ j h', Wrap n g R S B a (a-b) j h') ∧ ¬ High n g R S B a b

/-- The other first block lies either before p or at or after q. -/
def Position (p q n k a b : ℤ) : Prop :=
  0 ≤ b ∧ b ≤ a ∧ a ≤ n ∧ (a ≤ p-1 ∨ q ≤ a) ∧
    (b ≤ k ∨ (b = k+1 ∧ a = q+k-1))

/-- In every proposed position an unwrapped term belongs to the
desired blocks. The last case uses the missing block p. -/
theorem unwrapped (P : Base p q n g k) (H : Scale R S B k)
    (pos : Position p q n k a b) (hh : 0 ≤ h) (hj : 0 ≤ j)
    (gap : i ≤ p-1 ∨ q ≤ i) (sum : h+i+j+a-b = n)
    (u : Near R S B h (i-n+a)) : h = 0 ∧ i = n-a ∧ j = b := by
  have hk := H.hk
  have hn := P.hn
  have diff := P.gap
  obtain ⟨lo,up⟩ := limits H hh u
  by_cases z : h = 0
  · rw [z,mul_zero] at lo up
    omega
  have he : 1 ≤ h := by omega
  have := mul_le_mul_of_nonneg_left he (show 0 ≤ k by omega)
  have hb := pos.2.2.2.2
  rw [mul_one] at this
  omega

theorem compareWrap (H : Scale R S B k) (u : Wrap n g R S B 0 0 i h)
    (m : Wrap n g R S B a (a-b) j h') (ai : i < a) :
    h < h' ∧ k*(h'-h) ≤ a+j-i ∧ a+j-i ≤ (k+1)*(h'-h) ∧
      a+j-i ≤ n-h-(h'-h)+b-i := by
  obtain ⟨inc,lo,hi⟩ := spacing H u.2.2.2 m.2.2.2 (by have := m.1; omega)
  rw [show g+a+j-(g+0+i)=a+j-i by ring] at lo hi
  exact ⟨inc,lo,hi,by have := m.2.2.1; omega⟩

/-- If a high term occurs at (i+1,i), moving the first offset to the far
group and the second to i+1 avoids all high terms and all low wraps. -/
theorem escapeHigh (P : Base p q n g k) (H : Scale R S B k)
    (u : Wrap n g R S B 0 0 i h) (bad : High n g R S B (i+1) i) :
    ∃ a, Position p q n k a (i+1) ∧ Clear n g R S B a (i+1) := by
  obtain ⟨len,ub,_⟩ := initialSize P H u
  have hi := u.1
  have hp := P.hp
  have gap := P.gap
  have hk := H.hk
  have hkp := P.hkp
  have hn := P.hn
  obtain ⟨v,w,L,vl,vu,wl,wu,pt⟩ := bad
  rw [show v = 1 by omega,show w = i+1 by omega] at pt
  let a := q+max 0 (i-1)
  have pos : Position p q n k a (i+1) := by unfold Position a; omega
  have ai : i+k+1 < a := by unfold a; omega
  have da : a-(i+1) ≤ q-1 := by unfold a; omega
  have ga : g+n = p*q := by rw [P.hg,P.hn]; ring
  refine ⟨a,pos,?_,?_⟩
  · rintro ⟨j,h',m⟩
    obtain ⟨inc,lo,up,endpt⟩ := compareWrap H u m (by omega)
    have step : h' = h+1 := by
      by_contra ne
      linarith [show 2 ≤ h'-h by omega,mul_le_mul_of_nonneg_left (show 2 ≤ h'-h by omega) (show 0 ≤ k by omega)]
    rw [step] at up
    linarith [m.1]
  · rintro ⟨v',w',L',vl',vu',wl',wu',pt'⟩
    have bn : (k+1)*(q-2)+a < g+n := by
      rw [ga]
      have ma : a ≤ q+p-4 := by unfold a; omega
      linarith [mul_le_mul_of_nonneg_right (show k+1 ≤ p-2 by omega)
        (show 0 ≤ q-2 by omega)]
    have posg : 0 ≤ g+n := by
      rw [ga]
      exact mul_nonneg (by omega) (by omega)
    rcases le_or_gt L L' with le | lt
    · have lf := mul_le_mul_of_nonneg_right le posg
      have := (spacing H pt pt' (by omega)).1
      omega
    · have less := mul_le_mul_of_nonneg_right (show L'+1 ≤ L by omega) posg
      have ku := mul_nonneg (show 0 ≤ k+1 by omega) (show 0 ≤ q-2 by omega)
      have old : L'*(g+n)+w' < L*(g+n)+(i+1) := by linarith
      have bnd := (spacing H pt' pt old).2.2
      linarith [mul_le_mul_of_nonneg_left (show v'-1 ≤ q-2 by omega)
        (show 0 ≤ k+1 by omega)]

/-- The only way another low wrap can occur at (i+1,i). -/
theorem lowShape (P : Base p q n g k) (H : Scale R S B k) (small : 4*B < R)
    (u : Wrap n g R S B 0 0 i h) (m : Wrap n g R S B (i+1) 1 j h') :
    n-h = k+1 ∧ 2*S < (2*k+1)*R ∧ 2*(g+i-k*h) ≤ h := by
  obtain ⟨len,_,ub⟩ := initialSize P H u
  have hk := H.hk
  have hp := P.hp
  have gap := P.gap
  obtain ⟨inc,lo,_,endpt⟩ := nextWrap H u m
  have lb := mul_le_mul_of_nonneg_left (show 1 ≤ h'-h by omega) (show 0 ≤ k by omega)
  have sj : j+1 = k := by linarith
  have st : h' = h+1 := by
    by_contra ne
    linarith [mul_le_mul_of_nonneg_left (show 2 ≤ h'-h by omega) (show 0 ≤ k by omega)]
  have a₀ := u.2.2.2
  have a₁ := m.2.2.2
  rw [st] at a₁
  rw [show g+(i+1)+j=g+0+i+k by omega] at a₁
  have half : 2*S < (2*k+1)*R := by linarith [a₀.2,a₁.1]
  refine ⟨by omega,half,?_⟩
  by_contra! fail
  have rp : 0 < R := by linarith [H.pos]
  have scaled := mul_le_mul_of_nonneg_left (show h+1 ≤ 2*(g+i-k*h) by omega) rp.le
  linarith [mul_lt_mul_of_pos_right half (show 0 < h by omega),a₀.2]

/-- The half-slope condition bounds both p and q relative to k. -/
theorem lowArea (P : Base p q n g k) (hi : 0 ≤ i)
    (len : n-h = k+1) (small : 2*(g+i-k*h) ≤ h) :
    g+n+2*n ≤ (2*k+1)*(k+2)+1 := by
  rcases P with ⟨hp,gap,hk,hkp,rfl,rfl⟩
  let c := p-k-1
  let d := q-k-1
  have cl : 2 ≤ c := by unfold c; omega
  have dl : 4 ≤ d := by unfold d; omega
  have he : h = k+c+d := by unfold c d; omega
  have eq : (p-1)*(q-1)+i-k*h = c*d+i := by rw [he]; unfold c d; ring
  rw [eq] at small
  have l₁ := mul_le_mul_of_nonneg_right cl (show 0 ≤ d by omega)
  have l₂ := mul_le_mul_of_nonneg_left dl (show 0 ≤ c by omega)
  have cd : 5*(c*d) ≤ 4*k := by omega
  have sm : 5*(c+d) ≤ 3*k := by omega
  have hk10 : 10 ≤ k := by omega
  have big := mul_le_mul_of_nonneg_right hk10 (show 0 ≤ k by omega)
  have terms := mul_le_mul_of_nonneg_right sm (show 0 ≤ k+3 by omega)
  have ex : (p-1)*(q-1)+(p+q-1)+2*(p+q-1) =
      k*k+6*k+3+(c+d)*(k+3)+c*d := by unfold c d; ring
  linarith

/-- A wrap at the low end precludes a high return within two blocks
of the far end and a small offset, by a gap between multiples of pq. -/
theorem noSmallHigh (P : Base p q n g k) (H : Scale R S B k) (small : 4*B < R)
    (u : Wrap n g R S B 0 0 i h) (len : n-h = k+1)
    (half : 2*S < (2*k+1)*R) (area : g+n+2*n ≤ (2*k+1)*(k+2)+1)
    (a₁ : a ≤ k+1) (b₀ : 0 ≤ b) (width : a-b ≤ 2) :
    ¬ High n g R S B a b := by
  rintro ⟨v,w,L,vl,vu,wl,wu,pt⟩
  obtain ⟨_,ub,_⟩ := initialSize P H u
  have hi := u.1
  have hn := P.hn
  have hp := P.hp
  have gap := P.gap
  have hk := H.hk
  have hkp := P.hkp
  have rp : 0 < R := by linarith [H.pos]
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
  have a₀ := u.2.2.2
  rcases lt_or_ge L (k-1) with ll | lr
  · have lmul := mul_le_mul_of_nonneg_right (show L ≤ k-2 by omega) posg
    have below : (g+0+i)+(L*(g+n)+w)+1 ≤ k*(h+(g-v)) := by
      rw [show h+(g-v) = g+n-(k+1+v) by omega]
      linarith [mul_le_mul_of_nonneg_left (show v ≤ 2 by omega) (show 0 ≤ k by omega),
        show i+w ≤ n by omega]
    linarith [mul_le_mul_of_nonneg_left below rp.le,
      mul_le_mul_of_nonneg_right H.low ht,a₀.1,pt.1,H.pos]
  · have lmul := mul_le_mul_of_nonneg_right lr posg
    have above : (2*k+1)*(h+(g-v))+1 ≤ 2*((g+0+i)+(L*(g+n)+w)) := by
      rw [show h+(g-v) = g+n-(k+1+v) by omega]
      linarith [mul_le_mul_of_nonneg_left vl (show 0 ≤ 2*k+1 by omega),
        show 1 ≤ i+w by omega]
    linarith [mul_le_mul_of_nonneg_left above rp.le,
      mul_le_mul_of_nonneg_right half.le ht,a₀.2,pt.2]

/-- After a low wrap at the second position use (k+1,k) if i = 0,
and (i+1,i-1) otherwise. -/
theorem escapeLow (P : Base p q n g k) (H : Scale R S B k) (small : 4*B < R)
    (u : Wrap n g R S B 0 0 i h) (m : Wrap n g R S B (i+1) 1 j h') :
    ∃ a b, Position p q n k a b ∧ Clear n g R S B a b := by
  obtain ⟨len,half,tiny⟩ := lowShape P H small u m
  have hi := u.1
  have area := lowArea P hi len tiny
  have bound := (initialSize P H u).2.1
  have hp := P.hp
  have gap := P.gap
  have hk := H.hk
  have hkp := P.hkp
  have hn := P.hn
  by_cases eq : i = 0
  · subst i
    refine ⟨k+1,k,by unfold Position; omega,?_,
      noSmallHigh P H small u len half area (by omega) (by omega) (by omega)⟩
    rintro ⟨j',h'',v⟩
    obtain ⟨inc,lo,_,endpt⟩ := compareWrap H u v (by omega)
    have st : h'' = h+1 := by
      by_contra ne
      have two : 2 ≤ h''-h := by omega
      linarith [mul_le_mul_of_nonneg_left two (show 0 ≤ k by omega)]
    have z := v.2.2.2
    rw [st] at z
    have rp : 0 < R := by linarith [H.pos]
    have sz := mul_nonneg rp.le v.1
    linarith [u.2.2.2.1,z.2]
  · refine ⟨i+1,i-1,by unfold Position; omega,?_,
      noSmallHigh P H small u len half area (by omega) (by omega) (by omega)⟩
    rintro ⟨j',h'',v⟩
    obtain ⟨inc,lo,_,endpt⟩ := compareWrap H u v (by omega)
    linarith [mul_le_mul_of_nonneg_left (show 1 ≤ h''-h by omega) (show 0 ≤ k by omega)]

/-- After a wrap at zero, try (i+1,i). The two escape lemmas each
produce one further position if that fails. -/
theorem chooseGap (P : Base p q n g k) (H : Scale R S B k) (small : 4*B < R) :
    ∃ a b, Position p q n k a b ∧ Clear n g R S B a b := by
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
      exact escapeLow P H small u m
    by_cases high : High n g R S B (i+1) i
    · obtain ⟨a,pos,safe⟩ := escapeHigh P H u high
      exact ⟨a,i+1,pos,safe⟩
    · refine ⟨i+1,i,by unfold Position; omega,?_,high⟩
      rwa [show i+1-i=1 by ring]
  · refine ⟨0,0,by unfold Position; omega,?_,?_⟩
    · rwa [sub_zero]
    · rintro ⟨v,w,L,vl,vu,_⟩
      omega

/-- Both alternatives for the modular quotient sum, now for arbitrary
nonnegative displacement difference a-b. -/
theorem gapBlocks (P : Base p q n g k) (H : Scale R S B k)
    (pos : Position p q n k a b) (clear : Clear n g R S B a b)
    (hi : 0 ≤ i) (hin : i ≤ n) (gap : i ≤ p-1 ∨ q ≤ i)
    (hj : 0 ≤ j) (hjn : j ≤ n)
    (hh : 0 ≤ h) (hhg : h ≤ g-1) (hL : 0 ≤ L)
    (sum : h+i+j+(a-b) = n ∨ h+i+j+(a-b) = n+(g+n))
    (pt : Near R S B h (L*(g+n)+i-n+a)) :
    h = 0 ∧ L = 0 ∧ i = n-a ∧ j = b := by
  have hk := H.hk
  have hb := pos.1
  have ba := pos.2.1
  rcases sum with low | high
  · rcases lt_trichotomy L 1 with zero | one | two
    · have z : L = 0 := by omega
      rw [z,zero_mul,zero_add] at pt
      obtain ⟨h0,ib,jb⟩ := unwrapped P H pos hh hj gap (by omega) pt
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

/-- The total quotient restriction still holds when a-b is as large as n.
The block number and the common-line estimate use the same definitions
as in blockPair. -/
theorem gapLevel {r e e₀ W : ℤ}
    (gn : 0 < g) (ng : 0 < n) (rg : g < r)
    (he : 0 ≤ e) (hed : e ≤ g*(r-1))
    (he₀ : 1-g ≤ e₀) (he₁ : e₀ < r) (eq : e = h*r+e₀)
    (hd : 0 ≤ a-b) (hdn : a-b ≤ n)
    (hi : 0 ≤ i) (hin : i ≤ n) (hj : 0 ≤ j) (hjn : j ≤ n)
    (sum : h+i+j+(a-b) = n-W*(g+n)) :
    0 ≤ h ∧ h ≤ g-1 ∧ (h+i+j+(a-b) = n ∨ h+i+j+(a-b) = n+(g+n)) := by
  have hh : 0 ≤ h := by
    by_contra! bad
    linarith [mul_le_mul_of_nonneg_right (show h ≤ -1 by omega) (show 0 ≤ r by omega)]
  have hgh : h ≤ g-1 := by
    by_contra! bad
    linarith [mul_le_mul_of_nonneg_right (show g ≤ h by omega) (show 0 ≤ r by omega)]
  have gw : 0 ≤ g+n := by omega
  have wu : W ≤ 0 := by
    by_contra! bad
    linarith [mul_le_mul_of_nonneg_right (show 1 ≤ W by omega) gw]
  have wl : -1 ≤ W := by
    by_contra! bad
    linarith [mul_le_mul_of_nonneg_right (show W ≤ -2 by omega) gw]
  refine ⟨hh,hgh,?_⟩
  rcases (show W = 0 ∨ W = -1 by omega) with rfl | rfl
  · left
    linarith
  · right
    linarith

/-- Apply the gap argument to the exact block decompositions. -/
theorem gapPair {s t r U V I J K e c z u v L M : ℤ}
    (P : Base p q n g k) (hr : 4*(k+2)*(g+p-1) < r)
    (hs : 2*((g+n)*r)-1 ≤ s) (ht : 2*((g+n)*r)-1 ≤ t)
    (hpD : p ≤ g*(r-1)) (hpE : p ≤ n*r+g)
    (hU : 0 < U) (hus : U < s) (hI : I ≤ U+(n*r+g)) (hJ : J ≤ n*r+g)
    (hK : K ≤ p-3) (bez : -1 ≤ U*t-V*s)
    (pos : Position p q n k a b) (gap : i ≤ p-1 ∨ q ≤ i)
    (he : 0 ≤ e) (hed : e ≤ g*(r-1)) (hc : 0 ≤ c) (hcp : c ≤ p-2)
    (left : 0 ≤ I-e*U+z*s) (right : 0 ≤ J+e*V+(K-c-z)*t)
    (hi : 0 ≤ i) (hin : i ≤ n) (hj : 0 ≤ j) (hjn : j ≤ n)
    (hu : 0 ≤ u) (hug : u ≤ g) (hv : 0 ≤ v) (hvg : v ≤ g)
    (hL : 0 ≤ L)
    (b₁ : (n-a)*r+g-k+k*e+z = L*((g+n)*r)+i*r+u)
    (b₂ : b*r+p+k-1-(k+1)*e-c-z = M*((g+n)*r)+j*r+v)
    (safe : Clear n g (r*s) ((k*s+U)*r) (s*(k+2)*(g+p-1)) a b) :
    i = n-a ∧ j = b ∧ u = g-k+k*e+z ∧ v = p+k-1-(k+1)*e-c-z := by
  have hb := pos.1
  have ba := pos.2.1
  have an := pos.2.2.1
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
    · have c := mul_pos (mul_pos sp (show 0 < k+2 by omega)) (show 0 < g+p-1 by omega)
      linarith [mul_lt_mul_of_pos_right hr sp]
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
    gapBlocks P H pos safe hi hin gap hj hjn hh hhg hL sum point
  rw [h0,zero_mul,zero_add] at eq
  rw [l0,ib] at b₁
  unfold e₀ at eq
  exact ⟨ib,jb,by linarith,by linarith⟩

end Quinary.SignStripBlocks
