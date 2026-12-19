/-
The finite check behind M(3,5) = 10 and M(3,7) = 14, in plain Lean (no Mathlib) so that it can
be compiled to native code (`precompileModules`) and run by `native_decide`.

Notation as in the paper: P = pq, D = (p-1)(q-1), f = Φ_P (coefficients `fl`), g read mod P (`gz`).
A sample point (XN/W, YN/W) of a Farey cell gives, for e = 0..D, the floor `wv` and the key
(XN - e YN) mod W, whose order is the order of the B_e.
-/

namespace QuatC

/-- `allB n f`: f i holds for every i < n. -/
@[specialize] def allB : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, f => allB n f && f n

/-- `sumB n f` = f 0 + ... + f (n - 1). -/
@[specialize] def sumB : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumB n f + f n

def mkArr (n : Nat) (f : Nat → Int) : Array Int := Array.ofFn (n := n) fun i => f i

/-- g(z) read mod P = pq. -/
def gz (p q : Nat) (z : Int) : Int :=
  (if z % ((p * q : Nat) : Int) < p then 1 else 0) -
    (if (q : Int) ≤ z % ((p * q : Nat) : Int) ∧ z % ((p * q : Nat) : Int) < q + p then 1 else 0)

/-- the inner double sum T(r, s, A, B, Y). -/
def tv (p q : Nat) (fl : Array Int) (rr ss am bm : Int) (Y : Nat) : Int :=
  sumB (Y + 1) fun j => sumB (Y + 1 - j) fun t =>
    fl.getD t 0 * gz p q (bm + rr * j) * gz p q (am - ss * (j + t))

/-- the table of tv for fixed r, s: index (A * P + B) * (D + 1) + Y. -/
def table (p q D : Nat) (fl : Array Int) (rr ss : Int) : Array Int :=
  mkArr (p * q * (p * q) * (D + 1)) fun i =>
    tv p q fl rr ss ((i / (D + 1) / (p * q) : Nat) : Int) ((i / (D + 1) % (p * q) : Nat) : Int)
      (i % (D + 1))

def look (p q D : Nat) (tab : Array Int) (A B : Int) (Y : Nat) : Int :=
  tab.getD (((A.toNat * (p * q) + B.toNat) * (D + 1)) + Y) 0

def units (P : Nat) : List Nat := (List.range P).filter fun u => Nat.gcd u P = 1

def rinv (P u : Nat) : Int := (((List.range P).find? fun x => (u * x) % P = 1).getD 0 : Nat)

/-- the running sums base + dl(e1) + ... + dl(ek) stay in [-B, B]. -/
@[specialize] def runOK (B : Int) (dl : Nat → Int) : Int → List (Int × Nat) → Bool
  | _, [] => true
  | s, e :: es =>
    let s' := s + dl e.2
    decide (-B ≤ s' ∧ s' ≤ B) && runOK B dl s' es

def sortK (l : List (Int × Nat)) : List (Int × Nat) :=
  l.mergeSort (fun x y => decide (x.1 ≤ y.1))

/-- the entries (−key, e); sorted ascending they list the e by B_e descending. -/
def keysF (D : Nat) (k : Nat → Int) : List (Int × Nat) :=
  (List.range (D + 1)).map fun (e : Nat) => (k e, e)

def keys (D : Nat) (XN YN W : Int) : List (Int × Nat) :=
  keysF D fun e => -((XN - (e : Int) * YN) % W)

/-- w_e = −⌊(XN − e YN)/W⌋. -/
def wv (XN YN W : Int) (e : Nat) : Int := -((XN - e * YN) / W)


/-- B_e mod P. -/
def bvec (p q D : Nat) (XN YN W : Int) (rr : Int) (sb b0 : Nat) : Array Int :=
  mkArr (D + 1) fun e => ((b0 : Int) - e * sb + rr * wv XN YN W e) % ((p * q : Nat) : Int)

/-- the table row of e: (A_e * P + B_e) * (D + 1), with A_e = c − r⁻¹ (e + s B_e) mod P. -/
def ivec (p q D : Nat) (Be : Array Int) (ri ss : Int) (c : Nat) : Array Nat :=
  Array.ofFn (n := D + 1) fun e =>
    ((((c : Int) - ri * ((e : Nat) + ss * Be.getD e 0)) % ((p * q : Nat) : Int)).toNat * (p * q) +
      (Be.getD e 0).toNat) * (D + 1)

def t0 (fl : Array Int) (tab : Array Int) (I : Array Nat) (Z e : Nat) : Int :=
  fl.getD e 0 * tab.getD (I.getD e 0 + Z) 0

def t1 (fl : Array Int) (tab : Array Int) (I : Array Nat) (Z e : Nat) : Int :=
  if Z = 0 then 0 else fl.getD e 0 * tab.getD (I.getD e 0 + (Z - 1)) 0

def zOK (D : Nat) (B : Int) (fl : Array Int) (tab : Array Int) (L : List (Int × Nat))
    (I : Array Nat) (Z : Nat) : Bool :=
  let base := sumB (D + 1) fun e => t0 fl tab I Z e
  decide (-B ≤ base ∧ base ≤ B) &&
    runOK B (fun e => t1 fl tab I Z e - t0 fl tab I Z e) base L

def pointOK (p q D : Nat) (B : Int) (fl : Array Int) (tab : Array Int) (rr ri ss : Int)
    (XN YN W : Int) : Bool :=
  let L := sortK (keys D XN YN W)
  allB (p * q) fun sb => allB (p * q) fun b0 =>
    let Be := bvec p q D XN YN W rr sb b0
    allB (p * q) fun c =>
      let I := ivec p q D Be ri ss c
      allB D fun Z => zOK D B fl tab L I Z

/-! Sample points with X0 = Y0 = 0 (the `M17` cell enumeration, copied for independence). -/

def cand (p : Nat) : List (Nat × Nat) :=
  (List.range p).flatMap fun d => (List.range (d + 1)).filterMap fun c =>
    if 0 < d ∧ Nat.gcd c d = 1 then some (c, d) else none

def isGap (p c d c' d' : Nat) : Bool :=
  c * d' < c' * d && (cand p).all fun (e, g) => !(c * g < e * d && e * d' < c' * g)

def phi (p : Nat) (YN W0 : Int) (i : Nat) : Int := if i < p then ((i : Int) * YN) % W0 else W0

def xgap (p : Nat) (YN W0 : Int) (a b : Nat) : Bool :=
  phi p YN W0 a < phi p YN W0 b &&
    (List.range (p + 1)).all fun k => !(phi p YN W0 a < phi p YN W0 k && phi p YN W0 k < phi p YN W0 b)

/-- all sample points (XN, YN, W) for cells of order p = D + 1 with X0 = Y0 = 0. -/
def samples (p : Nat) : List (Int × Int × Int) :=
  (cand p).flatMap fun (c, d) => (cand p).flatMap fun (c', d') =>
    if isGap p c d c' d' then
      let W0 : Int := 2 * d * d'
      let YN : Int := c * d' + c' * d
      (List.range (p + 1)).flatMap fun a => (List.range (p + 1)).filterMap fun b =>
        if xgap p YN W0 a b then some (phi p YN W0 a + phi p YN W0 b, 2 * YN, 2 * W0) else none
    else []

/-- the check for one value of r mod P. -/
def checkR (p q : Nat) (B : Int) (fl : Array Int) (rr : Nat) : Bool :=
  let D := (p - 1) * (q - 1)
  let S := samples (D + 1)
  let ri := rinv (p * q) rr
  (units (p * q)).all fun ss =>
    let tab := table p q D fl rr ss
    S.all fun (XN, YN, W) => pointOK p q D B fl tab rr ri ss XN YN W

/-! The case of a small prime r ≤ D (then s > D): B_e = (B_0 − e s̄) mod r is known exactly. -/

/-- B_e for r small. -/
def bt (r B0 sb : Nat) (e : Nat) : Int := ((B0 : Int) - e * sb) % (r : Int)

def bsmall (p q D r B0 sb : Nat) : Array Int :=
  mkArr (D + 1) fun e => bt r B0 sb e % ((p * q : Nat) : Int)

/-- the check for one small prime r. -/
def checkSmall (p q : Nat) (B : Int) (fl : Array Int) (r : Nat) : Bool :=
  let D := (p - 1) * (q - 1)
  let rr := r % (p * q)
  let ri := rinv (p * q) rr
  (units (p * q)).all fun ss =>
    let tab := table p q D fl rr ss
    allB r fun B0 => allB r fun sb => sb = 0 ||
      (let L := sortK (keysF D fun e => -(bt r B0 sb e * (D + 1) + e))
       let Be := bsmall p q D r B0 sb
       allB (p * q) fun c =>
         let I := ivec p q D Be ri ss c
         allB D fun Z => zOK D B fl tab L I Z)

/-- coefficients of Φ_15 and Φ_21. -/
def fl15 : Array Int := #[1, -1, 0, 1, -1, 1, 0, -1, 1]
def fl21 : Array Int := #[1, -1, 0, 1, -1, 0, 1, 0, -1, 1, 0, -1, 1]

end QuatC
