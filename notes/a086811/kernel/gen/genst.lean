import Cert16
open MolCert
def hex (n : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)
def showTerms (l : List (Nat × Bool)) : String :=
  "[" ++ ", ".intercalate (l.map (fun (d, b) => s!"({d}, {b})")) ++ "]"
def showSt (s : St) : String :=
  s!"⟨{hex s.a}, {s.A}, {s.E}, {showTerms s.terms}, ⟨{hex s.G.n}, {s.G.len}⟩, {s.wt}, {s.ok}⟩"
def main (args : List String) : IO Unit := do
  let t := args[0]!.toNat!; let k := args[1]!.toNat!
  let W := args[2]!.toNat!; let F := args[3]!.toNat!
  let out ← IO.getStdout
  for zz in [true, false] do
    match setup 3076 t W F zz with
    | (c, lv, s0) =>
      for i in List.range (2^k) do
        match descend c zz (bitsOf k i) lv s0 with
        | some (_, s) => out.putStrLn s!"{zz} {i} {showSt s}"
        | none => out.putStrLn s!"{zz} {i} none"
