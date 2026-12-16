# Additional verification and a sharper bound for v1

This supplement accompanies release v2. It studies the [first manuscript](../homometric.pdf), especially the perturbation at **lag two** in Theorem 1.2. The [second manuscript](../v2/output/pdf/budget.pdf) also studies a different model with correlation at **lag one**. The two bounds address different questions.

## A finite bound for the lag-two perturbation

Use the real Gaussian, equal-weight model of v1 with $r_0=1$, $r_{\pm2}=\delta$, $|\delta|\le 1/2$ and all other correlations zero. Let $d\ge 3$. The rulers are complete, homometric and of common size $k\le K\le d$. Write $\rho=K/d$, $\delta_-=\max(-\delta,0)$ and sum over signed lags $|h|<d$. Define

$$
w_h=d-|h|,\qquad W=\sum_h w_h/m_h,\qquad V=\sum_h w_h/m_h^2.
$$

Here $m_h$ is the number of pairs at lag $h$, and $N_S(h,t)$ counts ordered pairs of their starts at displacement $t$. For every ordered pair of rulers,

$$
\frac{L_A}{L_B}-1\le
\frac{(d-1)|\delta|+2\delta^2(W-V)}{W-(d-1)\delta_-}
\le\frac{2\delta^2+\rho^2|\delta|}{1-\rho^2\delta_-}.
$$

To see this, expand the two Gaussian pairings into $L_S=F+\delta T_S+\delta^2 U_S$, where

$$
F=W+\frac d k+\delta^2\left(\frac{2dm_2}{k^2}+\frac{2(d-2)}{m_2}\right),
\qquad T_S=\frac{4(d-1)N_S(1,1)}{m_1^2},
\qquad U_S=2\sum_h\frac{w_h N_S(h,2)}{m_h^2}.
$$

The term $F\ge W$ is common. At each nonzero displacement at least one extreme start is lost, so $N_S(h,t)\le m_h-1$ for $t\ne0$. Using $4(m-1)\le m^2$ gives $0\le T_S\le d-1$ and $0\le U_S\le 2(W-V)$. Subtract the losses and use $L_B\ge W-(d-1)\delta_-$. Cauchy–Schwarz gives $W\ge d^3/k^2$, so the denominator is positive and $(d-1)/W\le\rho^2$. The introductory pair in v1 attains the difference $d-1$ between the linear coefficients. Sharpness of the final ratio constants remains open.

A related coverage statistic that also agrees for homometric designs is the redundancy coefficient in [Sarangi et al., Definition III.1](https://arxiv.org/pdf/2301.01734#page=5). It sums inverse multiplicities over nonnegative lags. The loss here weights both triangles of the target matrix.

## Scope of verification

- [Refined.lean](Refined.lean) contains the pairing identity and the bound retaining $W,V$. [Upper.lean](Upper.lean) contains the bound using only the budget. The formalization counts grid pairs directly, giving the triangular weights on an integer interval.
- The nine Lean modules check selected finite identities, inequalities and transfer geometry. Starting from the Gaussian pairing kernel leaves the probabilistic derivation outside Lean. The full constructions, asymptotic statements and the v2 Fisher information theorem have not been formalized.
- The [recorded run](results.txt) lists the source hashes and the axioms used by 14 named statements. The Python checks enumerate 250,898 complete rulers in dimensions 3 through 20 before reflection reduction, find 357 nontrivial classes, evaluate 7,854 exact losses and check 280 transfers. No additional cardinality cap was imposed in that enumeration.
- The invalid-grid example deliberately omits the divisibility correction in the v1 transfer. For $D=11,T=93$ the two lag-one counts then become 13 and 14. The mismatch illustrates why the correction is needed.

These materials were developed in a separate AI-assisted audit. They are not a human referee report.

## Reproduce

From this directory, with Python 3.10 or newer and NumPy, run the finite tests.

```sh
python replay.py --only tests
```

For the formal checks, use Lean 4.19.0 and a compiled checkout of mathlib4 v4.19.0 including its dependencies. Pass absolute paths, or use the `LEAN_EXE` and `MATHLIB4` environment variables. `--extra-lib` accepts an optional additional directory of compiled Lean libraries.

```sh
python replay.py --only proofs --lean /absolute/path/to/lean --mathlib /absolute/path/to/mathlib4
```

The runner copies the nine sources into a temporary directory before compiling them. No compiled libraries or machine-specific paths are included in this repository.
