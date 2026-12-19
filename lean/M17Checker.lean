/-
The finite check behind M(17) = 10, in plain Lean (no Mathlib) so that it can be compiled to
native code (`precompileModules`) and run by `native_decide`.
-/

namespace M17C

def jjI (p u v a i h : Int) : Int := (u * (a - i * v) - h * v) % p

def wtI (p u v a i h fl : Int) : Int :=
  (if jjI p u v a i h ≤ fl then 1 else 0) - (if (jjI p u v a i h - u) % p ≤ fl then 1 else 0)

def term (p W u v a : Int) (e : Int × Nat × Nat) : Int :=
  let w := wtI p u v a e.2.1 e.2.2 (e.1 / W)
  if e.2.2 = 0 then w else -w

def prefOK (B p W u v a : Int) : Int → List (Int × Nat × Nat) → Bool
  | _, [] => true
  | s, e :: es =>
    let s' := s + term p W u v a e
    decide (-B ≤ s' ∧ s' ≤ B) && prefOK B p W u v a s' es

def tnum (p XN YN W v i h : Int) : Int := (XN - i * YN - h * v * W) % (p * W)

def entries (p : Nat) (XN YN W v : Int) : List (Int × Nat × Nat) :=
  (List.range 2).flatMap fun (h : Nat) => (List.range p).map fun (i : Nat) => (tnum p XN YN W v i h, i, h)

def sortE (l : List (Int × Nat × Nat)) : List (Int × Nat × Nat) :=
  l.mergeSort (fun x y => decide (x.1 ≤ y.1))

def checkPoint (p : Nat) (B : Int) (hard : Nat → Nat → Bool) (XN YN W : Int) : Bool :=
  (List.range p).all fun v => v = 0 ||
    (let L := sortE (entries p XN YN W v)
     (List.range p).all fun u => u = 0 || !hard u v ||
       (List.range p).all fun a => prefOK B p W u v a 0 L)

def cand (p : Nat) : List (Nat × Nat) :=
  (List.range p).flatMap fun d => (List.range (d + 1)).filterMap fun c =>
    if 0 < d ∧ Nat.gcd c d = 1 then some (c, d) else none

def isGap (p c d c' d' : Nat) : Bool :=
  c * d' < c' * d && (cand p).all fun (e, g) => !(c * g < e * d && e * d' < c' * g)

def phi (p : Nat) (YN W0 : Int) (i : Nat) : Int := if i < p then ((i : Int) * YN) % W0 else W0

def xgap (p : Nat) (YN W0 : Int) (a b : Nat) : Bool :=
  phi p YN W0 a < phi p YN W0 b &&
    (List.range (p + 1)).all fun k => !(phi p YN W0 a < phi p YN W0 k && phi p YN W0 k < phi p YN W0 b)

def check (p : Nat) (B : Int) (hard : Nat → Nat → Bool) : Bool :=
  (cand p).all fun (c, d) => (cand p).all fun (c', d') => !isGap p c d c' d' ||
    (List.range p).all fun Y0 =>
      let W0 : Int := 2 * d * d'
      let YN : Int := Y0 * W0 + c * d' + c' * d
      (List.range (p + 1)).all fun a => (List.range (p + 1)).all fun b => !xgap p YN W0 a b ||
        (List.range p).all fun X0 =>
          checkPoint p B hard (X0 * (2 * W0) + phi p YN W0 a + phi p YN W0 b) (2 * YN) (2 * W0)

def bzU (p a b : Nat) : Nat :=
  min (min a b) (min (p - a) (p - b)) +
    (if p < a + b then min (a + b - p) (2 * p - a - b) else min (a + b) (p - a - b))
def bzL (p a b : Nat) : Nat :=
  min (min a b) (min (p - a) (p - b)) +
    (if b ≤ a then min (a - b) (p + b - a) else min (b - a) (p + a - b))
def hard17 (u v : Nat) : Bool := decide (10 < bzU 17 u v) || decide (10 < bzL 17 u v)

end M17C
