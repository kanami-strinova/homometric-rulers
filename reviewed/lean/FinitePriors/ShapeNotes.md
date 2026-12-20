# Matrix replacement estimates in Lean

These modules treat the translation and variance estimates in the finite-prior paper. They do not yet certify either statistical replacement lemma in full. The namespace is `PriorCheck.Shape`.

## Results derived from definitions

* [ShapeSchur](ShapeSchur.lean) defines the Schur sum by semistandard fillings. For a subdiagram of a diagram of Durfee side $r$, and $l$ cells, the theorem `schur_bound` gives
  $s_\mu(x)\le A^l 2^{8Mr}$
  when $0\le x_i\le A/2$, $A>0$ and $\sum x_i\le MA$ for an integer $M$. The proof encodes each filling by the multiplicities of its entries in at most $2r$ pieces, proves uniqueness from the ordered entries, and bounds the resulting finite geometric products.
* [ShapeGrowth](ShapeGrowth.lean) combines this with the Young path calculations for both filters. For $M=Bn$, $A\ge1$, $l\le k$, a nonzero positive-degree correction satisfies $k>\lfloor n/32\rfloor$, $n^l f^\mu\le l!\,2^{65k}$ and $s_\mu(x)\le(A2^{256B})^k$.
* [ShapeTensor](ShapeTensor.lean) proves the finite real-coordinate contraction bound by Cauchy–Schwarz and the energy loss under orthogonal projection by the Pythagorean identity. [ShapeCount](ShapeCount.lean) bounds the number of labels encoding four degrees and four partition diagrams by $4096^k$ for $k>0$. The partition code uses cumulative row lengths.
* [ShapeConvolution](ShapeConvolution.lean) proves absolute convergence of a scalar sequence majorized by the forward convolution with terms $a^j b^l/\sqrt{l!}$ for $|a|\le1/2$ and arbitrary real $b$. Both here and in [ShapeSeries](ShapeSeries.lean), `SeriesLimit` uses the ordinary epsilon definition for partial sums.

## Conditional results and remaining inputs

[ShapePolynomial](ShapePolynomial.lean) defines the data for one correction term as `Piece`. The inputs include the Young diagram, a row or width coefficient, orthogonality of the specified operators, a bound on the energy of a projected tensor power, and the original coefficient bound. The width alternative also assumes the two branching comparisons and the hook-content identities. The cost is specified by an equality with the squared weighted output norm. No smallness bound on the output cost is part of that definition.

[ShapeEstimate](ShapeEstimate.lean) supplies the two estimates for one block. For a family of such data with nonnegative costs and injective degree-and-diagram labels, `polynomial` and `correction` bound the total cost by $R2^{-\lfloor n/32\rfloor}$, first for every finite truncation, then for the series. The theorem `threshold` proves existence of a positive interval of admissible scales, independently of $n$. The constants are loose.

[ShapeGram](ShapeGram.lean) proves Bessel's inequality and the inverse Gram identities for a finite orthogonal family in an abstract real second-moment space. [ShapeRisk](ShapeRisk.lean) handles vector outputs. Given a retained squared cost at most $R^2$, a correction cost at most $R$, and squared bias at most $4R^2$, the variance and bias sum is at most $8R^2$.

It remains to construct these data for the actual likelihoods, prove the representation-theoretic identities, identify the translated coefficients with the contraction expansion and labels, and justify passage to a common measurable estimator. In particular the scalar convergence proof does not establish almost sure convergence of random statistics or a Gaussian integral formula. The real-coordinate estimates do not by themselves identify the complex Hermitian tensor spaces. No conclusion about the minimax theorem follows from these modules alone.

For a complete rebuild in the working ledger run `python -X utf8 Replay.py FinitePriors` from its root.
