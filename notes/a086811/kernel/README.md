# Kernel-checked certificate for b(3076, 3079) < 0 (work in progress)

Independent route to a Lean proof that Möller's conjecture (Left to Solve A086811-c2) fails at
n = 3076, q = 3079, using the 216/128-bit fixed-point certificate (see the cert notes) evaluated
by `decide +kernel` on Lean 4.33.1.

- `gen/Cert16.lean`: the kernel computation (packed series, exact slot range checks, 128-bit slots).
  On Lean 4.33.1 the whole t = 1 part (512 pieces from 16 stored states) checks in about 20 min,
  t = 2 in 82 s, peak memory about 3.4 GB when all pieces are conjuncts of one theorem.
- `gen/genst.lean`, `gen/gen4.lean`, `gen/mkthm4.py`: generate the stored states, the expected
  piece values and the theorem file.
- `Packed.lean`, `Algo.lean`, `Ops.lean`: correctness lemmas for the packed operations
  (digits, exactness, floor shift, residues of the ring operations, the slot range check).
- `Reduction.lean`: first cyclotomic lemma of the reduction from b to the finite sum.

Still open: mulP/spread, packed small series, error propagation, the DFS-equals-subset-sum lemma,
the reduction from b, and the final assembly into one file.
