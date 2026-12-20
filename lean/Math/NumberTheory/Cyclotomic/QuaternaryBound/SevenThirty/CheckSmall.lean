/- The finite check for the odd primes below 101 (`native_decide` on `STC.checkP`). -/
import SevenThirtyChecker

namespace QuaternaryBound

set_option trustEvalAsAxioms true in
theorem checkP_small :
    ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
      97] : List Nat).all STC.checkP = true := by
  native_decide

end QuaternaryBound

namespace QuaternaryBound

set_option trustEvalAsAxioms true in
/-- The split pairs for (p, q) = (5, 7) (`native_decide` on `STC.check57`). -/
theorem check57_ok : STC.check57 = true := by
  native_decide

end QuaternaryBound
