/- The finite check for M(3,7) = 14 for r ≡ 2 (mod 21), r, s > 12 (`native_decide`). -/
import QuatChecker

namespace Quaternary

set_option trustEvalAsAxioms true in
theorem check37_2 : QuatC.checkR 3 7 14 QuatC.fl21 2 = true := by native_decide

end Quaternary
