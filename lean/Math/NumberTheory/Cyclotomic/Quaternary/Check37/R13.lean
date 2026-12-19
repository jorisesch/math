/- The finite check for M(3,7) = 14 for r ≡ 13 (mod 21), r, s > 12 (`native_decide`). -/
import QuatChecker

namespace Quaternary

set_option trustEvalAsAxioms true in
theorem check37_13 : QuatC.checkR 3 7 14 QuatC.fl21 13 = true := by native_decide

end Quaternary
