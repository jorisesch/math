/- The box certificate for the primes p ≥ 101 (`native_decide` on `STC.boxes`). -/
import SevenThirtyChecker

namespace QuaternaryBound

set_option trustEvalAsAxioms true in
theorem boxes_ok : STC.boxes = true := by
  native_decide

end QuaternaryBound
