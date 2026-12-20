/-
The finite checks behind the constant 7/30 for four primes, in plain Lean (no Mathlib) so that
they can be compiled to native code (`precompileModules`) and run by `native_decide`.

* `checkP p`: the finite inequality for one odd prime p < 101 and every q > p. Write
  q = p·K + ρ. The column bound J is affine in K for a selection that depends only on ρ, so one
  check per class ρ covers every K ≥ `k0 p ρ`.
* `boxes`: the finite inequality for every p ≥ 101, by bisecting boxes in (m/p, B/p, d/p) with
  m = min(u, p − u), on the normalized bound `jup`.
-/

namespace STC

/-- `allB n f`: f i holds for every i < n. -/
@[specialize] def allB : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, f => allB n f && f n

/-! ## Odd primes below 101 -/

/-- The arc count A_t (as `QuaternaryBound.Acnt`). -/
def acnt (p q t : Nat) : Nat := (q * ((p - 1) / 2 - t) + (p + 1) / 2) / p

/-- Slope in K of the arc count for q = p·K + ρ. -/
def aslope (p t : Nat) : Nat := (p - 1) / 2 - t

/-- Slope and intercept in K of `posCnt` for q = p·K + ρ. -/
def pS (p b B w : Nat) : Nat :=
  (if w < b then aslope p (b - 1 - w) else 0) + (if w < B then aslope p (B - 1 - w) else 0)

def pI (p ρ b B w : Nat) : Nat :=
  (if w < b then acnt p ρ (b - 1 - w) else 0) + (if w < B then acnt p ρ (B - 1 - w) else 0)

def hgt (x y : Nat) : Nat := max x y - min x y

/-- The constants of J(bb, ·): L, M, C₀ and max(C₀, C₁). -/
def cL (b B : Nat) : Nat := max b B
def cM (p B b : Nat) : Nat := min (max b B) (p - B)
def cC0 (p d b B : Nat) : Nat := min (2 * d) (p - d + 2 * max (hgt b B) (hgt (p - b) B))
def cC1 (p B d b : Nat) : Nat := min (2 * cM p B b) (p - d + 2 * hgt b B)

/-- The deficit of position w, as slope and intercept in K, for a width W = sW·K + cW. -/
def dS (p b B sW w : Nat) : Int := (sW : Int) - pS p b B w
def dI (p ρ b B : Nat) (cW : Int) (w : Nat) : Int := cW - pI p ρ b B w

/-- Lexicographically positive deficit. -/
def dpos (p ρ b B sW : Nat) (cW : Int) (w : Nat) : Bool :=
  decide (0 < dS p b B sW w ∨ (dS p b B sW w = 0 ∧ 0 < dI p ρ b B cW w))

/-- The selected positions: the largest deficits for large K, at most L + M − C₀ of them. -/
def selL (p ρ B d b sW : Nat) (cW : Int) : List Nat :=
  (((List.range (cL b B)).filter (dpos p ρ b B sW cW)).mergeSort
    (fun x y => decide (dS p b B sW y < dS p b B sW x ∨
      (dS p b B sW y = dS p b B sW x ∧ dI p ρ b B cW y ≤ dI p ρ b B cW x)))).take
    (cL b B + cM p B b - cC0 p d b B)

/-- The two affine bounds (slope, intercept) on J(b, W) for W = sW·K + cW. -/
def opt1 (p B d b sW : Nat) (cW : Int) : Int × Int :=
  ((sW : Int) * max (cC0 p d b B) (cC1 p B d b), cW * max (cC0 p d b B) (cC1 p B d b))

def opt2 (p ρ B d b sW : Nat) (cW : Int) : Int × Int :=
  ((sW : Int) * (cL b B + cM p B b) - ((selL p ρ B d b sW cW).map (dS p b B sW)).sum,
    cW * (cL b B + cM p B b) - ((selL p ρ B d b sW cW).map (dI p ρ b B cW)).sum)

/-- One affine combination: u·J₁ + (p − u)·J₂ ≤ (7/15)p²q for all K ≥ K0. -/
def affOK (p ρ u K0 : Nat) (o o' : Int × Int) : Bool :=
  let sl : Int := 15 * ((u : Int) * o.1 + ((p - u : Nat) : Int) * o'.1) - 7 * (p : Int) ^ 3
  let ic : Int := 15 * ((u : Int) * o.2 + ((p - u : Nat) : Int) * o'.2) - 7 * (p : Int) ^ 2 * ρ
  decide (sl ≤ 0 ∧ ic + sl * K0 ≤ 0)

/-- The intercept of a = K·(p − u) + a₀. -/
def a0 (p ρ u : Nat) : Nat := (ρ * (p - u) + 1) / p

/-- The check for one configuration (ρ, u, B, d, b). -/
def cfgOK (p ρ u B d b K0 : Nat) : Bool :=
  let c1 : Int := a0 p ρ u
  let c2 : Int := (ρ : Int) - a0 p ρ u
  let o1 := opt1 p B d b (p - u) c1
  let o2 := opt2 p ρ B d b (p - u) c1
  let o1' := opt1 p B d (p - b) u c2
  let o2' := opt2 p ρ B d (p - b) u c2
  affOK p ρ u K0 o1 o1' || affOK p ρ u K0 o1 o2' || affOK p ρ u K0 o2 o1' ||
    affOK p ρ u K0 o2 o2'

/-- The least K checked for the class ρ: (3, 5) and (5, 7) are treated separately. -/
def k0 (p ρ : Nat) : Nat := if p = 3 ∧ ρ = 2 then 3 else if p = 5 ∧ ρ = 2 then 2 else 1

/-- The check for one odd prime p < 101 and every q > p. -/
def checkP (p : Nat) : Bool :=
  allB p fun ρ => allB p fun u => !(ρ * u % p == 1) ||
    allB ((p - 1) / 2) fun B' => allB (B' + 1) fun d' =>
      cfgOK p ρ u (B' + 1) (d' + 1) u (k0 p ρ) && cfgOK p ρ u (B' + 1) (d' + 1) (p - u) (k0 p ρ)

/-! ## Primes p ≥ 101: boxes

Lengths are normalized by p and widths by q. A box is n₁ ≤ m/p ≤ n₂, g₁ ≤ B/p ≤ g₂,
d₁ ≤ d/p ≤ d₂ with m = min(u, p − u). -/

/-- The error allowance 1/101 ≥ 1/p and the width error 1/101² ≥ 1/(pq). -/
def eps : Rat := 1 / 101
def pad : Rat := 1 / 10201

/-- Lower and upper bounds of |z| for lo ≤ z ≤ hi. -/
def absLo (lo hi : Rat) : Rat := max 0 (max lo (-hi))
def absHi (lo hi : Rat) : Rat := max hi (-lo)

/-- The selected lengths (x, y) before and after fitting them into the budget κ. -/
def fitXY (x0 y0 kap : Rat) : Rat × Rat :=
  if x0 + y0 ≤ kap then (x0, y0)
  else if 0 < kap then (x0 * kap / (x0 + y0), y0 * kap / (x0 + y0)) else (0, 0)

/-- Upper bound for J(b, W)/(p q) when b/p ∈ [b₁, b₂], B/p ∈ [g₁, g₂], d/p ∈ [d₁, d₂] and
W/q ≤ w. -/
def jup (b1 b2 g1 g2 d1 d2 w : Rat) : Rat :=
  let Lh := max b2 g2
  let Ll := max b1 g1
  let ll := min b1 g1
  let hl := absLo (b1 - g2) (b2 - g1)
  let hh := absHi (b1 - g2) (b2 - g1)
  let Mh := min Lh (1 - g1)
  let Ml := min Ll (1 - g2)
  let Hh := max hh (absHi (1 - b2 - g2) (1 - b1 - g1))
  let C0h := min (2 * d2) (1 - d1 + 2 * Hh)
  let C1h := min (2 * Mh) (1 - d1 + 2 * hh)
  let kap := Ll + Ml - C0h
  let A := w - max 0 (1 / 2 - hl) - eps / 2
  let Bp := w - max 0 (1 / 2 - Ll) - max 0 (1 / 2 - ll) - eps
  let xy := fitXY (max 0 (min hl A)) (max 0 (min ll (Bp / 2))) kap
  min (w * max C0h C1h)
    (w * (Lh + Mh) - max 0 (xy.1 - eps) * (A - xy.1 / 2) - max 0 (xy.2 - eps) * (Bp - xy.2))

/-- The finite inequality holds on a box (or the box has no point with d ≤ B). -/
def boxOK (n1 n2 g1 g2 d1 d2 : Rat) : Bool :=
  decide (g2 < d1) ||
    (decide (n2 * jup n1 n2 g1 g2 d1 d2 (1 - n1 + pad)
        + (1 - n1) * jup (1 - n2) (1 - n1) g1 g2 d1 d2 (n2 + pad) ≤ 7 / 15) &&
      decide (n2 * jup (1 - n2) (1 - n1) g1 g2 d1 d2 (1 - n1 + pad)
        + (1 - n1) * jup n1 n2 g1 g2 d1 d2 (n2 + pad) ≤ 7 / 15))

/-- Bisection along the widest side, at most `fuel` levels deep. -/
def tree : Nat → Rat → Rat → Rat → Rat → Rat → Rat → Bool
  | 0, n1, n2, g1, g2, d1, d2 => boxOK n1 n2 g1 g2 d1 d2
  | fuel + 1, n1, n2, g1, g2, d1, d2 =>
    boxOK n1 n2 g1 g2 d1 d2 ||
      (if g2 - g1 ≤ n2 - n1 ∧ d2 - d1 ≤ n2 - n1 then
        tree fuel n1 ((n1 + n2) / 2) g1 g2 d1 d2 && tree fuel ((n1 + n2) / 2) n2 g1 g2 d1 d2
      else if d2 - d1 ≤ g2 - g1 then
        tree fuel n1 n2 g1 ((g1 + g2) / 2) d1 d2 && tree fuel n1 n2 ((g1 + g2) / 2) g2 d1 d2
      else
        tree fuel n1 n2 g1 g2 d1 ((d1 + d2) / 2) && tree fuel n1 n2 g1 g2 ((d1 + d2) / 2) d2)

/-- The whole range 0 ≤ m/p, B/p, d/p ≤ 1/2. -/
def boxes : Bool := tree 40 0 (1 / 2) 0 (1 / 2) 0 (1 / 2)

/-- Number of boxes visited (for information). -/
def treeCount : Nat → Rat → Rat → Rat → Rat → Rat → Rat → Nat
  | 0, _, _, _, _, _, _ => 1
  | fuel + 1, n1, n2, g1, g2, d1, d2 =>
    if boxOK n1 n2 g1 g2 d1 d2 then 1 else 1 +
      (if g2 - g1 ≤ n2 - n1 ∧ d2 - d1 ≤ n2 - n1 then
        treeCount fuel n1 ((n1 + n2) / 2) g1 g2 d1 d2 + treeCount fuel ((n1 + n2) / 2) n2 g1 g2 d1 d2
      else if d2 - d1 ≤ g2 - g1 then
        treeCount fuel n1 n2 g1 ((g1 + g2) / 2) d1 d2 + treeCount fuel n1 n2 ((g1 + g2) / 2) g2 d1 d2
      else
        treeCount fuel n1 n2 g1 g2 d1 ((d1 + d2) / 2) + treeCount fuel n1 n2 g1 g2 ((d1 + d2) / 2) d2)

/-! ## The pair (p, q) = (5, 7)

By Kaplan's formula a coefficient T(k) of Φ_{35r} depends only on R = r⁻¹ mod 35,
z = R·k mod 35 and κ = ⌊k/r⌋. A split pair is T(k) + T(k + 7dr): there z grows by 7d and κ by
7d. In the lower half κ ≤ 11. -/

def fl35 : Array Int :=
  #[1, -1, 0, 0, 0, 1, -1, 1, -1, 0, 1, -1, 1, -1, 1, 0, -1, 1, -1, 1, 0, 0, 0, -1, 1]

/-- The retained binary term of Kaplan's formula. -/
def g57 (v κ : Nat) : Int := if v ≤ κ then fl35.getD v 0 else 0

/-- T(k) of Φ_{35r} from R, z = R·k mod 35 and κ = ⌊k/r⌋. -/
def tv57 (R z κ : Nat) : Int :=
  (List.range 5).foldr (fun m acc =>
    g57 ((z + 35 - R * m % 35) % 35) κ - g57 ((z + 35 - R * (m + 7) % 35) % 35) κ + acc) 0

/-- A split pair. -/
def sp57 (R d z κ : Nat) : Int := tv57 R z κ + tv57 R ((z + 7 * d) % 35) (κ + 7 * d)

def pairOK57 (R d : Nat) (X Y : Int) : Bool :=
  allB 35 fun z => allB 12 fun κ => decide (-Y ≤ sp57 R d z κ ∧ sp57 R d z κ ≤ X)

/-- For every unit R mod 35 and d ≤ ‖R‖₅, the split pairs lie in [−4, 5] or [−5, 4]. -/
def check57 : Bool :=
  allB 35 fun R => !(Nat.gcd R 35 == 1) ||
    allB (min (R % 5) (5 - R % 5)) fun d' => pairOK57 R (d' + 1) 5 4 || pairOK57 R (d' + 1) 4 5

end STC
