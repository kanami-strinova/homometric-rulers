# A direct weighted tableau bound for the width filter

This part of the Lean audit gives an alternative to the two numerical branching inequalities and the two hook-content equalities used in the width case of `PriorCheck.Shape.Piece`. The new proofs are in namespace `PriorCheck.Branch`. They require the modules from the FinitePriors group and the same Lean 4.19.0 environment. All indices below start at zero.

## A bound from sequential coding

Let $\mu\subseteq\lambda$ have $l$ cells, let $r$ be the Durfee side of $\lambda$, and suppose $nr\le32k$, $r^2\le k$, $l\le k$. A standard tableau of $\mu$ determines a word of length $l$ on $2r$ letters. Use the row index in its first $r$ rows and a separate set of labels for the columns below those rows. This encoding is injective since the entries within each part increase. A cell in column $c$ has at least $c$ previous entries of its letter in the horizontal case, and $c<r$ in the vertical case.

Assign an occurrence of a letter with $p$ previous occurrences the weight $2n+r+p$. Every code word of a tableau has weight at least $\prod_{(i,c)\in\mu}(2n+c)$. At a prefix of length $a$, the sum of possible next factors is $2r(2n+r)+a$. Summing over all words gives the rising factorial of $2r(2n+r)$ of order $l$. As a result,

$$
f^\mu\prod_{(i,c)\in\mu}(2n+c)
\le [2r(2n+r)]^{\overline l}
\le l!\,2^{131k}.
$$

See [StripWeights](StripWeights.lean), [StripBound](StripBound.lean) and [WeightedDiagram](WeightedDiagram.lean). The size and Durfee conditions follow from the positive-degree filter support in the original modules.

## Two routes to the content estimate

Write $|\xi|=k$, $|\nu|=j$, $j+l=k$, and assume $\nu_1\le\lfloor n/32\rfloor$ with $\nu_1$ denoting the largest row. Both routes prove the bound

$$
(n)_\xi\le(2n)^j\prod_{(i,c)\in\mu}(2n+c).
$$

* [LRRows](LRRows.lean) and [BranchEstimate](BranchEstimate.lean) use just an ordered skew filling with a lattice reading word, with at most $\lfloor n/32\rfloor$ occurrences of the first letter. By applying the lattice condition at the end of each run of letters greater than $u$, the count of $u+1$ through that row is bounded by the count of $u$ in earlier rows. Telescoping over $u$ bounds the length of the skew row by the total number of first letters. In each row the first $\xi_i-\mu_i$ factors cost at most $2n$ each. The remaining factors match the shifted factors of $\mu$.
* [SwapSupport](SwapSupport.lean) avoids any assumption of a lattice word. It uses a nonzero overlap of a row-symmetric expansion with the product of column-alternating expansions on the two slot groups. Some triple of summands has nonzero overlap. A pair of slots sharing a row of $\xi$ and a column of the same factor would force that overlap to vanish by a swap. Thus in each row of $\xi$ the tags $n+c$ on the contracted side and $c$ on the free side are all distinct. [ColumnProduct](ColumnProduct.lean) proves that $d$ distinct nonnegative tags in a row majorize the product for the tags $0,\ldots,d-1$. The free tags cost at most $2n$ each. [ColumnPiece](ColumnPiece.lean) uses orthogonality to identify the overlap with output energy, and handles zero overlap separately.

Since $j!l!\le k!$, these bounds yield

$$
j!\,\frac{(n)_\xi}{k!}\, f^\mu\le (2n)^j\,2^{131k}.
$$

This weaker exponential constant suffices for the original small-scale condition, since $A_0\ge2$ and $B\ge1$ imply $2^{131}\le A_0 2^{256B}$.

## Projection energy and summation

[TensorGram](TensorGram.lean) evaluates tensor Gram matrices for a real matrix $X$ with mutually orthogonal rows of squared lengths $x_i$. [DiagramTrace](DiagramTrace.lean) uses an orthonormal family of vectors indexed injectively by standard and semistandard tableau pairs. Each vector is supported on words with the same letter multiplicities as its semistandard label. Projecting the tensor power onto the span of the family then has squared energy at most $f^\mu s_\mu(x)$, with equality for a full labeling. The projected tensor is constructed explicitly. [BasisProjection](BasisProjection.lean) derives the two orthogonality conditions from orthonormal bases, and [BasisAlternation](BasisAlternation.lean) lifts column-alternating expansions from basis vectors to the projected tensor.

The main endpoint [concrete_series](ConcreteSeries.lean) applies to terms supplied as `Concrete` on the actual finite row and column tensor coordinates. With nonnegative costs, distinct labels within every degree and the stated spectral, scale, coefficient and symmetry conditions, the sum converges and is bounded by $R\,2^{-\lfloor n/32\rfloor}$. This is a separate proof with structural inputs. It does not manufacture the assumptions of the old numerical interface.

## Scope

The projected family, its weight labels, subdiagram inclusion, coefficient bounds and the required finite expansions still have to be constructed for the actual isotypic projections in the paper. In particular, the proof does not prove the full Schur–Weyl decomposition. The orthogonal-row condition is explicit. A general matrix needs a change of basis and covariance under that change. The complex Hermitian setting, identification of Taylor coefficients, passage to a common measurable estimator, and the actual statistical replacement lemmas require further work. The new inequalities certify a deterministic part of the argument.