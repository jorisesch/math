import Std

/-!
Arithmetic in the short windows of "Minimum width and the inverse of two".
Standalone Lean 4. The product expansion, rotation argument and conversion
from coefficients to windows are paper arguments. This file checks the
window evaluations (including the separate exceptional cut) for variable
integer parameters. No primality test or finite search is used.
-/
namespace WidthHalf

/-- The unique even distance in [0,2p) in a prescribed class modulo odd p. -/
def evenRep (p c : Int) : Int := if c % 2 = 0 then c else c+p

/-- The progression starts at j, z = y-j, lo = y-k. -/
def hit (p lo z c : Int) : Int :=
  if lo ≤ evenRep p c ∧ evenRep p c ≤ z then 1 else 0

/-- c is the least residue of y-j. The negative progression starts at j+1. -/
def block (p lo z c : Int) : Int :=
  hit p lo z c - hit p lo (z-1) (if c = 0 then p-1 else c-1)

variable {p q r c : Int}

theorem rep (hp : 5 ≤ p) (odd : p % 2 = 1) (hc : 0 ≤ c) (hlt : c < p) :
    0 ≤ evenRep p c ∧ evenRep p c < 2*p ∧ evenRep p c % 2 = 0 ∧
    evenRep p c % p = c := by
  have hm := Int.emod_eq_of_lt hc hlt
  have hm' : (c + p) % p = c := by
    simp [hm]
  unfold evenRep
  split <;> omega

theorem unique_rep (_hp : 5 ≤ p) (odd : p % 2 = 1)
    {v : Int} (h : 0 ≤ v) (h' : v < 2*p) (ev : v % 2 = 0) :
    evenRep p (v % p) = v := by
  by_cases hv : v < p
  · rw [Int.emod_eq_of_lt h hv]
    unfold evenRep
    split <;> omega
  · have he : v % p = v-p := by
      have := Int.add_mul_emod_self_left (v-p) p 1
      simpa [Int.emod_eq_of_lt (show 0 ≤ v-p by omega) (show v-p < p by omega)] using this
    rw [he]
    unfold evenRep
    split <;> omega

-- Each term below records p, y-k, y-j, (y-j) mod p in this order.
theorem rowA (hp : 5 ≤ p) (op : p % 2 = 1) (hq : p < q)
    (hc : 2 ≤ c) (hc' : c ≤ p-3) (he : c % 2 = 0) :
    block p (p-c-1) (q+p-c) 0 + block p (p-c-1) (p-c) (p-c) = -2 := by
  have eq0 : block p (p-c-1) (q+p-c) 0 = -1 := by
    unfold block hit evenRep
    repeat' first | omega | split
  have eq1 : block p (p-c-1) (p-c) (p-c) = -1 := by
    unfold block hit evenRep
    repeat' first | omega | split
  omega

theorem rowB (hp : 5 ≤ p) (op : p % 2 = 1) (hq : p < q) :
    block p 2 (q+2) 1 + block p 2 2 2 = 2 := by
  have eq0 : block p 2 (q+2) 1 = 1 := by
    unfold block hit evenRep
    repeat' first | omega | split
  have eq1 : block p 2 2 2 = 1 := by
    unfold block hit evenRep
    repeat' first | omega | split
  omega

theorem rowC (hp : 5 ≤ p) (op : p % 2 = 1) (hq : p < q)
    (hc : 3 ≤ c) (hc' : c ≤ p-2) (he : c % 2 = 1) :
    block p (p-1) (q+2*p-c) 0 + block p (p-1) (2*p-c) (p-c) = -2 := by
  have eq0 : block p (p-1) (q+2*p-c) 0 = -1 := by
    unfold block hit evenRep
    repeat' first | omega | split
  have eq1 : block p (p-1) (2*p-c) (p-c) = -1 := by
    unfold block hit evenRep
    repeat' first | omega | split
  omega

-- The isolated pair (i,h-index)=(1,q) contributes one.
theorem rowD (hp : 5 ≤ p) (op : p % 2 = 1) (hq : p < q) :
    block p (p+3) (2*q+1) 3 + block p (p+3) (q+1) 2 + 1 = 2 := by
  have eq0 : block p (p+3) (2*q+1) 3 = 1 := by
    unfold block hit evenRep
    repeat' first | omega | split
  have eq1 : block p (p+3) (q+1) 2 = 0 := by
    unfold block hit evenRep
    repeat' first | omega | split
  omega

theorem rowE (hp : 5 ≤ p) (op : p % 2 = 1) (hq : p < q)
    (hr : q+p+c-1 ≤ r)
    (hc : 2 ≤ c) (hc' : c ≤ p-3) (he : c % 2 = 0) :
    block p (p-c-1) (r+p-c) 0 + block p (p-c-1) (r+p-c-q) (p-1) +
    block p (p-c-1) (p-c) (p-c) = -2 := by
  have eq0 : block p (p-c-1) (r+p-c) 0 = -1 := by
    unfold block hit evenRep
    repeat' first | omega | split
  have eq1 : block p (p-c-1) (r+p-c-q) (p-1) = 0 := by
    unfold block hit evenRep
    repeat' first | omega | split
  have eq2 : block p (p-c-1) (p-c) (p-c) = -1 := by
    unfold block hit evenRep
    repeat' first | omega | split
  omega

theorem rowF (hp : 5 ≤ p) (op : p % 2 = 1) (hq : p < q)
    (hr : p+q < r)
    (hc : 1 ≤ c) (hc' : c ≤ p-2) (he : c % 2 = 1) :
    block p 2 (r+p+2-c) 2 + block p 2 (r+p+2-c-q) 1 +
    block p 2 (p+2-c) (if c = 1 then 1 else p+2-c) = 2 := by
  have eq0 : block p 2 (r+p+2-c) 2 = 0 := by
    unfold block hit evenRep
    repeat' first | omega | split
  have eq1 : block p 2 (r+p+2-c-q) 1 = 1 := by
    unfold block hit evenRep
    repeat' first | omega | split
  have eq2 : block p 2 (p+2-c) (if c = 1 then 1 else p+2-c) = 1 := by
    unfold block hit evenRep
    repeat' first | omega | split
  omega

-- At y=2r only i=0, i=k-2 and i=k meet either negative interval.
theorem rowG (hp : 5 ≤ p) (hr : p+q < r) (hb : r ≤ 2*q-p-2)
    {i k : Int} (hk : k = 2*(r-q-p+2)) (hi : 0 ≤ i)
    (hi' : i ≤ k) (he : i % 2 = 0) :
    0 < k ∧ k < r ∧ q ≤ r-i/2 ∧
    ((r-i/2 = r ∨ r-i/2 < q+p) ↔ i = 0 ∨ i = k-2 ∨ i = k) := by
  omega

-- The extra index k-2 is absent from the two progressions and their shifts.
theorem rowG_gap (hp : 5 ≤ p) {k : Int} (hk : k % p = 0) :
    (k-2) % p = p-2 ∧ 2 < (k-2) % p := by
  have h : (k-2) % p = p-2 := by
    rw [Int.sub_emod, hk, Int.emod_eq_of_lt (show 0 ≤ (2:Int) by omega)
         (show (2:Int) < p by omega)]
    have h' := Int.add_mul_emod_self_left (-2) p 1
    have h'' : (-2 : Int) + p * 1 = p-2 := by omega
    rw [h'', Int.emod_eq_of_lt (by omega) (by omega)] at h'
    rw [Int.zero_sub]
    exact h'.symm
  omega

end WidthHalf
