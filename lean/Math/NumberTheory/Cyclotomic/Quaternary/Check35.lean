/-
The finite checks for M(3,5) = 10, run by `native_decide` on the natively compiled
`QuatChecker`: every class of r mod 15 (r, s > 8), and r = 7.
-/
import QuatChecker

namespace Quaternary

set_option trustEvalAsAxioms true in
theorem check35 : (QuatC.units 15).all (fun rr => QuatC.checkR 3 5 10 QuatC.fl15 rr) = true := by
  native_decide

set_option trustEvalAsAxioms true in
theorem check35s : QuatC.checkSmall 3 5 10 QuatC.fl15 7 = true := by native_decide

end Quaternary
