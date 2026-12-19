/-
The finite check for p = 17, run by `native_decide` on the natively compiled `M17Checker`.
About 1.7 · 10⁸ prefix-sum checks over 393,040 cells; a few minutes on one core.
-/
import M17Checker

namespace M17

set_option trustEvalAsAxioms true in
/-- Every sample point of every cell passes: for the 52 classes (q⁻¹, r⁻¹) mod 17 where
Bzdęga's bound exceeds 10, all prefix sums lie in [−10, 10]. -/
theorem check17 : M17C.check 17 10 M17C.hard17 = true := by native_decide

end M17
