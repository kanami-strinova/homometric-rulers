# Slot projections on complex matrix tensors

For finite slot labels S and row/column labels D, the tensor space is the
complex Euclidean space on (S → D) × (S → D). All results below use that
space directly. A cutoff on a subset s of S is the common kernel of
the row group sums on its (m+1)-subsets, alternating when alt=true and
unsigned otherwise.

* SlotProject constructs the orthogonal projection, nesting and contraction.
* SlotContract proves that contraction against an arbitrary complex matrix on
  complementary slots preserves the remaining cutoff. The lower-order tensor
  is broadcast on the original coordinate set.
* SlotInversion, SlotEvaluation, SlotLocal and SlotTaylor derive the exact
  subset-level Taylor formula by inclusion-exclusion. Taylor evaluation
  uses the same functional in taylor_sum and taylor_projected. The correction
  vanishes through order m (except at the empty set), and at order h has
  operator norm at most 2^h.
* SlotKernel proves commutation for every row-equivariant matrix kernel,
  including tensor powers of the action X ↦ A X B.
* SlotGram and SlotCycles prove commutation for the normalized permutation
  sum and compute its weights as a raised to the number of cycles, including
  singleton cycles, via fixed colourings.
* SlotSym proves that the full cutoff preserves simultaneous row and column
  permutation symmetry.

The normalized sum has not been identified with the analytic likelihood
Gram matrix in these files. The equivalence of the common kernels with
the corresponding Young-type sums, the reduction of subset corrections
to the shape scalars, and the spectral and Schur norm estimates for the
resulting operators still require separate arguments. In particular this
directory alone does not certify the matrix-ball replacement lemma.