import Cert15
open MolCert
def main (args : List String) : IO Unit := do
  let n := 3076
  let t := args[0]!.toNat!; let d := args[1]!.toNat!
  let W := args[2]!.toNat!; let F := args[3]!.toNat!
  let k := args[4]!.toNat!; let r := args[5]!.toNat!
  let out ← IO.getStdout
  for zz in [true, false] do
    for i in List.range (2^d) do
      if (i + (if zz then 0 else 2^d)) % k == r then
        let res := runTask n t W F zz d i
        out.putStrLn s!"{zz} {i} {res.S} {res.E} {res.ok}"
        out.flush
