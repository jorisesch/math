import Checks
open MolCert MolProof MolDfs
set_option maxRecDepth 100000
set_option profiler true
theorem p0 : maskOf oddPrimes3076 = primesUpTo 3076 := by decide +kernel
theorem c1 : lvCheck 3076 1 128 80 8 = true := by decide +kernel
theorem c2 : lvCheck 3076 2 128 80 6 = true := by decide +kernel
theorem c4 : lvCheck 3076 4 128 80 0 = true := by decide +kernel
theorem c769 : lvCheck 3076 769 128 80 0 = true := by decide +kernel
theorem c1538 : lvCheck 3076 1538 128 80 0 = true := by decide +kernel
theorem c3076 : lvCheck 3076 3076 128 80 0 = true := by decide +kernel
