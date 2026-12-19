/- The finite check for M(3,7) = 14 for r ≡ 16 (mod 21), r, s > 12 (`native_decide`). -/
import QuatChecker

namespace Quaternary

set_option trustEvalAsAxioms true in
theorem check37_16 : QuatC.checkR 3 7 14 QuatC.fl21 16 = true := by native_decide

end Quaternary
