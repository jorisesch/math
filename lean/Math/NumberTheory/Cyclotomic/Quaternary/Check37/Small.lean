/- The finite check for M(3,7) = 14 when r = 11 (`native_decide`). -/
import QuatChecker

namespace Quaternary

set_option trustEvalAsAxioms true in
theorem check37s : QuatC.checkSmall 3 7 14 QuatC.fl21 11 = true := by native_decide

end Quaternary
