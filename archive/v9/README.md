# Three preprints on finite-sample estimation

**YZsx** · 17 December 2026 · [Release files](https://github.com/kanami-strinova/homometric-rulers/releases/tag/v9)

## Sparse mean estimation at every sample size under moment and tail bounds

[PDF, 10 pages](sparse-mean/output/pdf/main.pdf) · [Sources and checks](sparse-mean/README.md)

For independent observations with covariance bounded by the identity, the paper gives the minimax rate over sparse means at every sample size. It also examines stronger moment assumptions and polynomial tail bounds separately. The code checks the product test and the posterior used for a lower bound.

## Finite-sample minimax comparison for linear recovery over convex sets

[PDF, 17 pages](linear-recovery/output/pdf/main.pdf) · [Sources and checks](linear-recovery/README.md)

Under the stated spectral and conditioning hypotheses, finite-variance mean observations, Gaussian shifts and affine Gaussian covariance observations yield comparable squared risks for linear targets once the sample size reaches the parameter dimension. A binary linear map construction separates the risks in a small-sample regime.

## Local minimax comparison of sparse sampling designs for Toeplitz covariance estimation

[PDF, 25 pages](toeplitz/output/pdf/main.pdf) · [Sources and checks](toeplitz/README.md)

For designs with identical lag counts, the paper bounds the ratio of local minimax risks for covariance estimation. Shift filters and the distribution of rare lags yield stronger bounds under geometric conditions. A family of designs improves on an earlier logarithmic upper bound. The necessity of a logarithmic loss for unrestricted designs remains open.

## Relationship and scope

The second and third manuscripts identify their shared polynomial argument and develop distinct results. The third uses the geometry of sampled time points and provides a self-contained proof. The sparse mean paper studies a separate estimation problem.

These preprints have not been peer reviewed. Each describes substantial assistance from OpenAI Codex with the mathematics, literature searches, writing and computational checks. The scripts test finite identities and constructions. They do not certify the full theorems. See each paper's README for build instructions and the [checksum file](SHA256SUMS.txt) for the complete archive contents.
