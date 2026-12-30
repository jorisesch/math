import Mathlib
/-!
Kernel version 8 of the fixed-point certificate (W = 216, F = 80).
Same algorithm as version 6 (packed small series, spread multiplication for large primes),
written with direct `Nat.*` calls and `Bool` signs, so the kernel does not unfold type-class
instances at every step.
-/
namespace MolCert

def oddPrimes3076 : List Nat := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067]

structure Ctx where
  L : Nat
  t : Nat
  W : Nat
  K : Nat
  h : Nat
  ONES : Nat
  BIAS : Nat
  MASK : Nat
  OFF : Nat

def mkCtx (L t W : Nat) : Ctx :=
  let K := Nat.mul W (Nat.add L 1)
  let MASK := Nat.sub (Nat.shiftLeft 1 K) 1
  let ONES := Nat.div MASK (Nat.sub (Nat.shiftLeft 1 W) 1)
  let h := Nat.shiftLeft 1 (Nat.sub W 1)
  ⟨L, t, W, K, h, ONES, Nat.mul h ONES, MASK, Nat.shiftLeft 1 (Nat.add (Nat.mul 2 K) W)⟩

def Ctx.cost (c : Ctx) (p : Nat) : Nat := bif Nat.beq (Nat.mod c.t p) 0 then 0 else p

/-- multiply by `1 - x^k` -/
def Ctx.sub1 (c : Ctx) (N k : Nat) : Nat :=
  let s := Nat.mul c.W k
  Nat.land (Nat.sub (Nat.add (Nat.add N (Nat.shiftLeft c.BIAS s)) (Nat.shiftLeft 1 (Nat.add c.K s)))
    (Nat.shiftLeft N s)) c.MASK

/-- multiply by `1 + x^k` -/
def Ctx.add1 (c : Ctx) (N k : Nat) : Nat :=
  let s := Nat.mul c.W k
  Nat.land (Nat.sub (Nat.add (Nat.add N (Nat.shiftLeft N s)) (Nat.shiftLeft 1 (Nat.add c.K s)))
    (Nat.shiftLeft c.BIAS s)) c.MASK

def Ctx.invLoop (c : Ctx) (N j : Nat) : Nat → Nat
  | 0 => N
  | fuel+1 => bif Nat.blt c.L j then N else c.invLoop (c.add1 N j) (Nat.mul 2 j) fuel

/-- multiply by `(1 - x^k)` (`e = true`) or by its inverse -/
def Ctx.binom (c : Ctx) (N k : Nat) (e : Bool) : Nat :=
  bif Nat.blt c.L k then N else bif e then c.sub1 N k else c.invLoop N k 14

def Ctx.floorshift (c : Ctx) (N k : Nat) : Nat :=
  bif Nat.beq k 0 then N else
  let MS := Nat.sub (Nat.shiftLeft c.ONES (Nat.sub c.W k)) c.ONES
  let BS := Nat.shiftLeft c.ONES (Nat.sub (Nat.sub c.W 1) k)
  Nat.sub (Nat.add (Nat.land (Nat.shiftRight N k) MS) c.BIAS) BS

def Ctx.coeff (c : Ctx) (N i : Nat) : Int :=
  Int.subNatNat (Nat.land (Nat.shiftRight N (Nat.mul c.W i)) (Nat.sub (Nat.shiftLeft 1 c.W) 1)) c.h

def ceilShift (x s : Nat) : Nat := Nat.shiftRight (Nat.add x (Nat.sub (Nat.shiftLeft 1 s) 1)) s

/-! Packed small series `G`: 16-bit biased slots, `len` coefficients. -/

structure PG where
  n : Nat
  len : Nat
deriving DecidableEq

def onesG (len : Nat) : Nat := Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul 16 len)) 1) 65535
def maskG (len : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 (Nat.mul 16 len)) 1

/-- every slot holds `v + 2^15` with `|v| < 2^14`: bits 15 and 14 of each slot differ -/
def PG.okb (g : PG) : Bool :=
  let T := Nat.shiftLeft (onesG g.len) 14
  Nat.beq (Nat.land (Nat.xor g.n (Nat.shiftRight g.n 1)) T) T

/-- multiply by `1 - y^k` -/
def PG.sub1 (g : PG) (k : Nat) : PG :=
  bif Nat.ble g.len k then g else
  let s := Nat.mul 16 k
  ⟨Nat.land (Nat.sub (Nat.add (Nat.add g.n (Nat.shiftLeft (Nat.mul 32768 (onesG g.len)) s))
      (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 g.len) s))) (Nat.shiftLeft g.n s)) (maskG g.len), g.len⟩

/-- multiply by `1 + y^k` -/
def PG.add1 (g : PG) (k : Nat) : PG :=
  bif Nat.ble g.len k then g else
  let s := Nat.mul 16 k
  ⟨Nat.land (Nat.sub (Nat.add (Nat.add g.n (Nat.shiftLeft g.n s))
      (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 g.len) s))) (Nat.shiftLeft (Nat.mul 32768 (onesG g.len)) s))
      (maskG g.len), g.len⟩

/-- multiply by `(1 - y^k)⁻¹ = ∏ (1 + y^(k 2^i))`, checking the slots after each step -/
def PG.inv (g : PG) (k : Nat) (ok : Bool) : Nat → PG × Bool
  | 0 => (g, false)
  | fuel+1 => bif Nat.ble g.len k then (g, ok) else
      let g' := g.add1 k
      PG.inv g' (Nat.mul 2 k) (and ok g'.okb) fuel

/-- multiply by `1 - y^k` (`e = true`) or by its inverse, with the slot check -/
def PG.binom (g : PG) (k : Nat) (e : Bool) (ok : Bool) : PG × Bool :=
  bif Nat.beq k 0 then (g, false) else
  bif e then (let g' := g.sub1 k; (g', and ok g'.okb)) else g.inv k ok 20

def PG.take (g : PG) (m : Nat) : PG :=
  bif Nat.ble g.len m then g else ⟨Nat.land g.n (maskG m), m⟩

/-- sum of the `n` slots of width `w` of `X` (no slot sum may overflow `w` bits) -/
def foldSum (w : Nat) : Nat → Nat → Nat → Nat
  | 0, X, _ => X
  | fuel+1, X, n => bif Nat.ble n 1 then X else
      let h := Nat.div (Nat.add n 1) 2
      foldSum w fuel (Nat.add (Nat.land X (Nat.sub (Nat.shiftLeft 1 (Nat.mul w h)) 1))
        (Nat.shiftRight X (Nat.mul w h))) h

/-- `∑ |v_i|` over all slots (valid when every slot passed `okb`) -/
def PG.l1 (g : PG) : Nat :=
  let ones := onesG g.len
  let sb := Nat.land (Nat.shiftRight g.n 15) ones
  let M := Nat.mul sb 65535
  let mk := maskG g.len
  let T := Nat.add (Nat.add (Nat.land g.n M) (Nat.land (Nat.sub mk g.n) (Nat.sub mk M))) (Nat.sub ones sb)
  let h := Nat.div (Nat.add g.len 1) 2
  let E32 := Nat.mul (Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul 32 h)) 1) 4294967295) 65535
  let X := Nat.add (Nat.land T E32) (Nat.land (Nat.shiftRight T 16) E32)
  Nat.sub (foldSum 32 12 X h) (Nat.mul g.len 32768)

/-- spread the `n` 16-bit slots of `X` to stride `sq` bits (divide and conquer) -/
def spread (sq : Nat) : Nat → Nat → Nat → Nat
  | 0, X, _ => X
  | f+1, X, n => bif Nat.ble n 1 then X else
      let h := Nat.div n 2
      Nat.add (spread sq f (Nat.land X (Nat.sub (Nat.shiftLeft 1 (Nat.mul 16 h)) 1)) h)
        (Nat.shiftLeft (spread sq f (Nat.shiftRight X (Nat.mul 16 h)) (Nat.sub n h)) (Nat.mul sq h))

/-- `∑_{i < n} 2^(sq i)`, by halving (fuel bounds the recursion) -/
def onesSq (sq : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | f+1, n => bif Nat.beq n 0 then 0 else
      bif Nat.beq (Nat.mod n 2) 1 then Nat.add 1 (Nat.shiftLeft (onesSq sq f (Nat.sub n 1)) sq)
      else let r := onesSq sq f (Nat.div n 2); Nat.add r (Nat.shiftLeft r (Nat.mul sq (Nat.div n 2)))

/-- `a ↦ a · (k0 + G(x^q))` truncated, by one multiplication -/
def Ctx.mulP (c : Ctx) (N q : Nat) (g : PG) (k0 m1 : Nat) : Nat :=
  let sq := Nat.mul c.W q
  -- `On` and the spreading constant depend only on `q` and `m1 = len g` (checked by the caller),
  -- so the kernel reuses them across nodes
  let On := onesSq sq 40 m1
  -- spread the 16-bit slots to stride `sq` by one multiplication and a window mask
  -- (valid while `16 (len + 1) ≤ sq`: all partial products are disjoint 16-bit fields)
  let Sp := Nat.land (Nat.mul g.n (onesSq (Nat.sub sq 16) 40 m1)) (Nat.mul 65535 On)
  -- work mod 2^K: D ≡ N - BIAS, Bm ≡ Sp + k0 - 2^15 On
  let T := Nat.add c.MASK 1
  let D := Nat.land (Nat.sub (Nat.add N T) c.BIAS) c.MASK
  let Bm := Nat.land (Nat.sub (Nat.add (Nat.add Sp k0) T) (Nat.mul 32768 On)) c.MASK
  Nat.land (Nat.add (Nat.mul D Bm) c.BIAS) c.MASK


/-- smallest `e` with `g ≤ 2^e` (from `e`, fuel bounds the search) -/
def clog2 (g e : Nat) : Nat → Nat
  | 0 => e
  | f+1 => bif Nat.ble g (Nat.shiftLeft 1 e) then e else clog2 g (Nat.add e 1) f

/-- every slot of `N` holds `v + h` with `|v| < 2^r` (`r < W`) -/
def Ctx.rangeOK (c : Ctx) (N r : Nat) : Bool :=
  let wr := Nat.sub c.W r
  let Y := Nat.land (Nat.shiftRight N r) (Nat.mul c.ONES (Nat.sub (Nat.shiftLeft 1 wr) 1))
  let X := Nat.xor Y (Nat.mul c.ONES (Nat.sub (Nat.shiftLeft 1 (Nat.sub wr 1)) 1))
  Nat.beq X (Nat.mul (Nat.land X c.ONES) (Nat.sub (Nat.shiftLeft 1 wr) 1))

/-- `|a|∞ · g < h` follows from the slot check with `r = W - 1 - ⌈log2 g⌉` -/
def Ctx.fits (c : Ctx) (N g : Nat) : Bool :=
  let e := clog2 g 0 64
  and (Nat.blt e c.W) (c.rangeOK N (Nat.sub (Nat.sub c.W 1) e))

structure Res where
  S : Int
  E : Nat
  ok : Bool
deriving DecidableEq

def Res.add : Res → Res → Res
  | ⟨a, b, c⟩, ⟨d, e, f⟩ => ⟨Int.add a d, Nat.add b e, and c f⟩

structure Level where
  batch : List (Nat × Nat)
  branch : Option Nat
  need : Nat
deriving DecidableEq

def needOf : List Level → Nat
  | [] => 0
  | lv :: _ => lv.need

structure St where
  a : Nat
  A : Nat
  E : Nat
  terms : List (Nat × Bool)
  G : PG
  wt : Nat
  ok : Bool
deriving DecidableEq

def large (c : Ctx) (G : PG) : List (Nat × Nat) → Nat → Nat → Nat → Bool → St → St
  | [], a, A, E, ok, s => ⟨a, A, E, s.terms, s.G, s.wt, ok⟩
  | (q, sh) :: rest, a, A, E, ok, s =>
    let m1 := Nat.add (Nat.div c.L q) 1
    let g := G.take m1
    let u0 := Nat.land g.n 65535
    let k0 := c.cost q
    -- |g0| = |u0 - 2^15|,  |k0 + g0| = |k0 + u0 - 2^15|
    let g1 := Nat.add (Nat.sub g.l1 (Nat.add (Nat.sub u0 32768) (Nat.sub 32768 u0)))
      (Nat.add (Nat.sub (Nat.add k0 u0) 32768) (Nat.sub 32768 (Nat.add k0 u0)))
    let Ag := Nat.mul A g1
    large c G rest (c.floorshift (c.mulP a q g k0 m1) sh)
      (Nat.add (ceilShift Ag sh) 1) (Nat.add (ceilShift (Nat.mul E g1) sh) 1)
      (and (and ok (Nat.beq g.len m1)) (c.fits a g1)) s

def steps (c : Ctx) (z : Bool) : List (Nat × Bool) → Nat → Nat
  | [], a2 => a2
  | (m, mu) :: rest, a2 => steps c z rest (c.binom a2 m (!(Bool.xor z mu)))

def gsteps (z : Bool) : List (Nat × Bool) → PG → Bool → PG × Bool
  | [], g, ok => (g, ok)
  | (m, mu) :: rest, g, ok =>
    match g.binom m (Bool.xor z mu) ok with
    | (g', ok') => gsteps z rest g' ok'

def keep (L p : Nat) : List (Nat × Bool) → List (Nat × Bool)
  | [] => []
  | (d, mu) :: rest => bif Nat.ble (Nat.mul d p) L then (d, mu) :: keep L p rest else keep L p rest

def mkNew (L p : Nat) : List (Nat × Bool) → List (Nat × Bool)
  | [] => []
  | (d, mu) :: rest => bif Nat.ble (Nat.mul p d) L then (Nat.mul p d, !mu) :: mkNew L p rest else mkNew L p rest

/-- the two children of a branching node at prime p: (exclude?, include) -/
def child (c : Ctx) (z : Bool) (p nd : Nat) (s : St) (inc : Bool) : St :=
  bif !inc then ⟨s.a, s.A, s.E, keep c.L p s.terms, s.G.take nd, Nat.mul s.wt p, s.ok⟩
  else
    let b1 := (s.G.take (Nat.add (Nat.div c.L p) 1)).l1
    let new := mkNew c.L p s.terms
    let Ab := Nat.mul s.A b1
    match gsteps z new (s.G.take nd) true with
    | (G2, okG) =>
    ⟨steps c z new s.a, Ab, Nat.mul s.E b1, keep c.L p (s.terms ++ new),
      G2, s.wt, and (and s.ok okG) (c.fits s.a b1)⟩

def visit (c : Ctx) (z : Bool) : List Level → St → Res
  | [], _ => ⟨0, 0, false⟩
  | lv :: rest, s0 =>
    let s := large c s0.G lv.batch s0.a s0.A s0.E s0.ok s0
    match lv.branch with
    | none => ⟨Int.mul (Int.ofNat s.wt) (c.coeff s.a c.L), Nat.mul s.wt s.E, s.ok⟩
    | some p =>
      let r1 : Res := bif Nat.beq (c.cost p) 0 then ⟨0, 0, true⟩
        else visit c z rest (child c z p (needOf rest) s false)
      Res.add r1 (visit c z rest (child c z p (needOf rest) s true))

/-- follow a path of choices (true = include) through the first levels -/
def descend (c : Ctx) (z : Bool) : List Bool → List Level → St → Option (List Level × St)
  | [], lvs, s => some (lvs, s)
  | _, [], _ => none
  | b :: bs, lv :: rest, s0 =>
    let s := large c s0.G lv.batch s0.a s0.A s0.E s0.ok s0
    match lv.branch with
    | none => none
    | some p => bif and (!b) (Nat.beq (c.cost p) 0) then none
        else descend c z bs rest (child c z p (needOf rest) s b)

def takeBig (L p : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | e :: rest => bif and (Nat.blt (Nat.div L p) e.1) (Nat.ble p e.1) then e :: takeBig L p rest else []

def mkLevels (L : Nat) : Nat → List Nat → List (Nat × Nat) → List Level
  | 0, _, _ => []
  | fuel+1, smalls, desc =>
    match smalls with
    | [] => [⟨[], none, 1⟩]
    | p :: ps =>
      let batch := takeBig L p desc
      let desc' := desc.drop batch.length
      bif (desc'.head?.all (fun e => Nat.blt e.1 p)) then
        [⟨batch, none, (batch.getLast?.map (fun e => Nat.add (Nat.div L e.1) 1)).getD 1⟩]
      else ⟨batch, some p, Nat.add (Nat.div L p) 1⟩ :: mkLevels L fuel ps desc'

/-- the largest `k' ≥ k` with `2^k' ≤ x`, assuming `2^k ≤ x` (fuel bounds the search) -/
def log2From (x k : Nat) : Nat → Nat
  | 0 => k
  | fuel+1 => bif Nat.blt x (Nat.shiftLeft 1 (Nat.add k 1)) then k else log2From x (Nat.add k 1) fuel

def shiftsGo (L t : Nat) (prod done : Nat) : List Nat → List (Nat × Nat)
  | [] => []
  | q :: qs =>
    let prod := bif and (!(Nat.beq (Nat.mod t q) 0)) (Nat.blt L (Nat.mul q q)) then Nat.mul prod (Nat.add q 1) else prod
    let lg := log2From prod done 64
    (q, Nat.sub lg done) :: shiftsGo L t prod lg qs

def filterLe (L : Nat) : List Nat → List Nat
  | [] => []
  | p :: ps => bif Nat.ble p L then p :: filterLe L ps else filterLe L ps

def setup (n t W F : Nat) (z : Bool) : Ctx × List Level × St :=
  let L := Nat.div n t
  let c := mkCtx L t W
  let P := filterLe L oddPrimes3076
  let lv := mkLevels L (Nat.add P.length 2) P (shiftsGo L t 1 0 P.reverse)
  let a0 := Nat.add c.BIAS (Nat.shiftLeft 1 F)
  let M0 := match P with | [] => 0 | p :: _ => Nat.div L p
  -- G = F_∅^{-z} = (1 - y)^{-z}: multiply 1 by (1 - y) when z = -1 (false), by its inverse when z = 1
  let g0 := PG.binom ⟨Nat.add (Nat.mul 32768 (onesG (Nat.add M0 1))) 1, Nat.add M0 1⟩ 1 (!z) true
  (c, lv, ⟨c.binom a0 1 z, Nat.shiftLeft 2 F, 0, [(1, true)], g0.1, 1, g0.2⟩)

def bitsOf (d i : Nat) : List Bool := (List.range d).map (fun j => Nat.beq (Nat.mod (Nat.shiftRight i j) 2) 1)

def runTask (n t W F : Nat) (z : Bool) (d i : Nat) : Res :=
  match setup n t W F z with
  | (c, lv, s0) =>
    match descend c z (bitsOf d i) lv s0 with
    | some (rest, s) => visit c z rest s
    | none => ⟨0, 0, true⟩

def runAll (n t W F : Nat) (z : Bool) : Res :=
  match setup n t W F z with
  | (c, lv, s0) => visit c z lv s0

/-- a number given by 16384-bit chunks, lowest first (long numerals are slow to parse) -/
def joinH : List Nat → Nat
  | [] => 0
  | c :: cs => Nat.add c (Nat.shiftLeft (joinH cs) 16384)

/-- the state after following `path` from the root -/
def stateAt (n t W F : Nat) (z : Bool) (path : List Bool) : Option (List Level × St) :=
  match setup n t W F z with
  | (c, lv, s0) => descend c z path lv s0

/-- the levels below depth `k` -/
def levelsFrom (n t W F : Nat) (z : Bool) (k : Nat) : List Level :=
  (setup n t W F z).2.1.drop k

/-- a task started from a stored state at depth `k` -/
def taskFrom (n t W F : Nat) (z : Bool) (k : Nat) (s : St) (path : List Bool) : Res :=
  match setup n t W F z with
  | (c, lv, _) =>
    match descend c z path (lv.drop k) s with
    | some (rest, s') => visit c z rest s'
    | none => ⟨0, 0, true⟩

end MolCert
