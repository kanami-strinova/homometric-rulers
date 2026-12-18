# Posterior differences and a rate-distortion obstruction for homometric rulers

Unsigned post-v8 research draft. The statements below use the [v8 model](https://github.com/kanami-strinova/homometric-rulers/blob/v8/v8/comparison.md). We give a comparison that uses neither a partition of lags nor a bounded projection onto selected coordinates. The conclusion about the unrestricted phase diagram is conditional. In particular, exponential decay in the distortion variable is a necessary feature of a putative counterexample, and is not ruled out here.

## 1. Setup and conclusions

Write $T(t)$ for the real symmetric Toeplitz matrix of order $d$ with lag vector $t$. A complete ruler $S$ has counts $m_h=|\{j\in S:j+h\in S\}|>0$ for $0\le h<d$. Let $D_S(t)$ be the corresponding principal submatrix of $T(t)$. The weights $a_0=m_0$, $a_h=2m_h$ for $h>0$ give $\|t\|_a^2=\|D_S(t)\|_F^2$. With $\omega_0=d,\omega_h=2(d-h)$ for $h>0$, $\|t\|_\omega^2=\|T(t)\|_F^2$. The designs $A,B$ have the same counts. The experiments observe $n\ge1$ independent centered real Gaussian vectors on their respective rulers. The covariance is a positive definite Toeplitz matrix within operator distance $0<r\le1$ of the known center $T_0$ with diagonal one and off-diagonal sequence $(a,0,\ldots)$, $|a|\le1/2$. Let $\mathcal M_S$ be the minimax expected squared full Frobenius error over all measurable estimators. In particular the diagonal is unknown. Put
$$
 K=\{q:\|T(q)\|_{\rm op}\le r\},\qquad
 \beta=\left(\frac{1+r}{1-2|a|+r}\right)^{3/2},\qquad
 s_h=\omega_h/a_h .
$$

For a centered random vector $X$ supported on $K$ define $R_X(D)$ to be the infimum of $I(X;U)$ over arbitrary channels with
$\mathbb E\|X-\mathbb E[X\mid U]\|_\omega^2\le D$. Use natural logarithms. We only need finite-valued sources. Conditional expectation is the optimal reconstruction in either squared norm.

**Theorem.** For any finite prior on the parameter, write $B_A$ for its Bayes risk on $A$. There exists a centered finite-valued source $X$ supported on $K$, with
$$
 \mathbb E\|X\|_\omega^2=B_A/2,\qquad
 n\,\mathbb E\|\mathbb E[X\mid U]\|_a^2\le C_1 I(X;U)
 \quad\text{for every channel }U. \tag{P1}
$$
For any such source and every $D\ge0$,
$$
 R_X(D+\Delta)\le \tfrac14 R_X(D),\qquad
 \Delta=C_2\beta\mathcal M_B. \tag{P2}
$$
Here and below numerical constants are absolute. One may take $C_1=144$ and $C_2=2^{19}$. For $J\subseteq\{0,\ldots,d-1\}$ the analogous contraction holds for distortion measured just on $J$, with the very same $\Delta$. The encoder is still allowed to observe all of $X$. No projections in operator norm are required.

**Interpretation.** A large ratio requires a source with a rate-distortion curve that falls by a factor of at least four for each additive increase $\Delta$ in the distortion budget. This property is much stronger than an isolated estimate of a covering number. It follows by applying a comparison to the conditional mean after *any* initial encoding.

## 2. Why a posterior difference obeys (P1)

Let $Y$ be the data on $A$ under the prior. Draw two conditionally independent lag vectors $t,t'$ from the posterior given $Y$. Put $X=(t-t')/2$. Symmetry gives centering and the triangle inequality gives membership in $K$. The posterior mean is optimal for squared loss, giving the first part of (P1). The two pairs $(Y,t)$ and $(Y,t')$ each have the original joint law.

Write $\widetilde t$ for the lagwise empirical product averages including the diagonal. For each fixed $v\in K$, the variable $n\langle v,\widetilde t-t\rangle_a$ conditional on $t$ is a sum of $n$ centered quadratic forms in standard normals. The single-observation coefficient matrix is $D_A(t)^{1/2}D_A(v)D_A(t)^{1/2}$, with operator norm at most 3 and Frobenius norm at most $3\|v\|_a$. For $|\lambda|\le1/12$, diagonalization and $-\log(1-z)-z\le z^2$ for $|z|\le1/2$ give
$$
 \log\mathbb E\exp(\lambda n\langle v,\widetilde t-t\rangle_a)
 \le18 n\lambda^2\|v\|_a^2 .
$$
The same holds with $t'$ in place of $t$. By Cauchy–Schwarz applied to the two half-exponents with opposite signs, the same bound holds for $\langle v,X\rangle_a$. This last bound is unconditional.

For a channel $U$ let $v(U)=\mathbb E[X\mid U]\in K$. Apply the entropy inequality $\mathbb E_P f\le D_{\rm KL}(P\Vert Q)+\log\mathbb E_Q e^f$ to the joint law and product of marginals with
$$
 f=\lambda n\langle v(U),X\rangle_a-18n\lambda^2\|v(U)\|_a^2.
$$
Under the product law the moment bound applies for each fixed $U$. Under the joint law the expectation equals $(\lambda-18\lambda^2)n\mathbb E\|v(U)\|_a^2$. Taking $\lambda=1/36$ gives (P1), even with 72 in place of 144.

## 3. A two-angle channel and the contraction

Given any $Z$ supported on $K$, sample a uniform angle $\varphi$ and reveal it. Put $(C_\theta z)_h=z_h\cos(h\theta)$. Conditional on $(Z,\varphi)$ take two independent data sets, each of size $n$ on design $B$, with full covariances
$$
 H-rI/4+\alpha T(C_\theta Z),\qquad
 H=T_0+rI,\qquad \theta=\varphi,\ 2\varphi .
$$
Here $0<\alpha\le1/4$. Denote the entire channel output by $W$. Each covariance is admissible since cosine modulation averages opposite unitary conjugations. Both angles separately are uniform on the circle.

The single-sample Fisher information at $H$ has $J_B(H)_{hh}\le2\beta m_h$, by [v7, equation (6)](https://github.com/kanami-strinova/homometric-rulers/blob/v7/v7/upper.md). For one angle use reference covariance $U_0=(H-rI/4)_B\succeq3H_B/4$. The relative perturbation $V=\alpha U_0^{-1/2}D_B(C_\theta Z)U_0^{-1/2}$ has operator norm at most $1/3$. Since $x-\log(1+x)\le x^2$ on that range, the KL divergence is at most $n\operatorname{tr}(V^2)/2$. Inverse tensor comparison bounds this by $(16/9)n\alpha^2(C_\theta Z)^\top J_B(H)(C_\theta Z)$. Averaging kills off-diagonal terms. The two conditional divergences add against the reference with both perturbations zero. Hence
$$
 I(Z;W)\le 8n\alpha^2\beta\,\mathbb E\|Z\|_a^2 . \tag{P3}
$$

Apply an estimator of risk at most $2\mathcal M_B$ separately to each data set, projecting to the symmetric Toeplitz space. Subtract the shifted center. For each lag retain the larger absolute cosine and divide by that signed cosine times $\alpha$. The identity $\cos(2x)=2\cos^2(x)-1$ guarantees a divisor of magnitude at least $\alpha/2$, including at lag zero. Thus
$$
 \mathbb E\|Z-\mathbb E[Z\mid W]\|_\omega^2
 \le 16\mathcal M_B/\alpha^2. \tag{P4}
$$
The two samples in this channel are auxiliary random variables in a proof about the risk of an $n$-observation rule. There is no inference that an actual observer receives two data sets.

Now fix a channel $U$ from $X$ achieving distortion at most $D$, and apply (P3)–(P4) to $Z=\mathbb E[X\mid U]$ with $\alpha=1/(128\sqrt\beta)$. By data processing and (P1),
$$
 I(X;W)\le I(Z;W)\le (8C_1/128^2) I(X;U)\le I(X;U)/4.
$$
The Markov construction $X\to U\to Z\to W$ gives $\mathbb E[X\mid W]=\mathbb E[Z\mid W]$. The two squared errors add exactly by conditional orthogonality, also after restricting to $J$. Taking the infimum proves (P2). The same proof allows a variable $\alpha$ and replaces the factor $1/4$ by $8C_1\alpha^2\beta$ and the increment by $16\mathcal M_B/\alpha^2$.

## 4. A bound without projection assumptions on an arbitrary set of lags

For a nonempty set $J$ write $m=|J|$, $s^+_J=\max_{h\in J}s_h$, $V_J=\mathbb E\sum_{h\in J}\omega_h X_h^2$ and $R_J$ for the restricted distortion function in (P2). For $0<D<V_J$,
$$
 \frac{n(V_J-D)}{C_1s^+_J}
 \le R_J(D)\le\frac m2\log(1+V_J/D). \tag{P5}
$$
The lower bound is (P1) and conditional orthogonality. For the upper bound encode the vector $(\sqrt{\omega_h}X_h)_{h\in J}$ plus independent Gaussian noise of variance $D/m$ per coordinate. The direct reconstruction has distortion $D$. The conditional mean can only improve it. The information bound follows from the Gaussian entropy maximum at fixed covariance and the arithmetic-geometric mean inequality for the covariance eigenvalues. This argument uses a noisy encoder, not a Gaussian assumption on the covariance parameters.

Assume $V_J>0$. Start at $D=V_J/4$ and iterate (P2) $l=\lfloor V_J/(4\Delta)\rfloor$ times. The terminal distortion is at most $V_J/2$. Combining both sides of (P5) gives
$$
 \frac{n V_J}{2 C_1s^+_J}\le 4^{-l}\frac m2\log 5 .
$$
Consequently
$$
 V_J\ \lesssim\ \Delta
 \log\left(1+\frac{|J|s^+_J}{n\Delta}\right).
 \tag{P6}
$$
Indeed put $u=(\log4)V_J/(4\Delta)$. Undoing the floor in $l$ costs a factor of at most four, giving $u e^u\le C_1\log4\log5\cdot m s^+_J/(n\Delta)$. Use $e^u-1\le u e^u$ and take a logarithm. The zero-variance case is immediate. The argument can be repeated on every subset of lags under the same prior. The matrix obtained by zeroing all other coordinates need not belong to $K$.

Here is the minimax consequence. Partition the lags into a remainder $P$ and $p\ge1$ nonempty disjoint groups $J_i$. Put
$$
 H_*=\sum_{i=1}^p |J_i|s^+_{J_i}/n,\qquad
 G_P=\max\left\{\sum_{h\in P}\omega_h u_h:
 0\le u_h\le1/(nm_h),\ \sum_{h\in P}u_h\le r^2\right\}.
$$
With **no** conditions on the cost of extracting a group or the operator noise on the remainder,
$$
 \boxed{\displaystyle
 \mathcal M_A \lesssim G_P+
 p\,\beta\mathcal M_B
 \log\left(1+\frac{H_*}{p\beta\mathcal M_B}\right).}
 \tag{P7}
$$
For each prior the posterior mean risk on $P$ is at most the risk of a separate shrinkage rule there. With shrinkage weights $(1-t/\omega_h)_+$ on empirical averages and remaining weight on the center, its risk is at most $18[tr^2+\sum_P(\omega_h-t)_+/(nm_h)]$. Minimizing over $t\ge0$ gives $18G_P$ by filling the largest weights first. On the other lags sum (P6), use $B_A=2\sum_h\omega_h\mathbb E X_h^2$, and apply concavity of $\log(1+x)$.

To pass to minimax it suffices to take the supremum over finite priors. For detail, restrict estimates by orthogonal projection to the closed convex set of symmetric Toeplitz matrices in the operator ball. This can only decrease loss, and the outputs are bounded. Under a fixed standard Gaussian reference on the observation space these rules form a weakly compact convex subset of the Hilbert space of square-integrable matrix-valued rules. Indeed it is bounded and norm closed by the almost-everywhere subsequence criterion. The risk at each parameter is convex and weakly lower semicontinuous, first for bounded truncations of its likelihood ratio and then by taking their supremum. On each finite parameter list the minimax equality follows by separating the closed convex upward hull of attainable risk vectors from any strictly lower constant vector. Closedness follows by weak compactness and lower semicontinuity. The separating weights are nonnegative and can be normalized to a prior. The finite intersection property of the risk sublevel sets now gives the assertion for all parameters. This does not require compactness of the positive definite parameter set.

## 5. A doubly logarithmic regime

Let $L=d/(nr^2)$ and let $G$ denote $G_P$ on all lags. In particular consider partitions for which $G_P\lesssim\beta\mathcal M_B$ and $H_*\lesssim G$. A count-only sufficient condition for the first is $G_P\lesssim \beta G/(\beta+\log(1+L))$, by the [v7 lower estimate for one design](https://github.com/kanami-strinova/homometric-rulers/blob/v7/v7/upper.md). A sufficient condition for the second is bounded within-group variation of $s_h$ and $\sum_{h\notin P}1/(nm_h)\lesssim r^2$, by scaling those caps down by a constant. Substitution into (P7) gives
$$
 \frac{\mathcal M_A}{\mathcal M_B}
 \lesssim p\beta \left[1+\log\left(1+
 \frac{\beta+\log(1+L)}{p\beta}\right)\right]. \tag{P8}
$$
For a bounded number of groups and bounded $\beta$ this grows at most as $1+\log(1+\log(1+L))$. The same conclusion follows whenever the two numerical budget conditions hold, without the particular sufficient tests just listed. If the original v8 projection hypotheses hold with bounded costs, v8 can give a stronger constant. The point here is the removal of those geometric hypotheses from (P7).

For $x=1+\log(1+L)/\beta\to\infty$ the bound in (P8) is $o(\beta x)$ whenever $p=o(x)$. Thus a sequence that attains the full order of the old logarithmic upper bound must also evade such partitions. No proof here forces $p=o(x)$ for arbitrary count tables. Nor does (P8) give a constant for every fixed $p$. These limitations prevent a general phase claim.

## 6. Why an energy argument alone cannot finish the proof

For $Z_0=X$ and successive channel outputs $W_j$ of Section 3 applied to $Z_{j-1}$, set $Z_j=\mathbb E[X\mid W_j]$. Then $\mathbb E\|Z_j\|_a^2\le4^{-j}\mathbb E\|X\|_a^2$ by (P1) and (P3). The loss energy decreases by at most $\Delta$ per step. A contraction of the sum of measured energies need not entail a contraction of each coordinate. For an illustration in an additive noise experiment take a fair bit $H$, independent fair signs $\epsilon_i$, and $X=(H-1/2,H\epsilon_1,\ldots,H\epsilon_m)$. All linear forms have a common subgaussian bound at unit Euclidean norm. Yet for any fixed $\alpha>0$ the average squared value of the last $m$ coordinates of $\alpha X+N(0,I)$ converges conditionally to $1+\alpha^2 H$, permitting asymptotically perfect recovery of the first coordinate. This illustrates the difficulty with a proposed inference about general subgaussian sources. It is not a counterexample in the ruler model.

## 7. A refinement in the loss coordinates

For any nonzero orthogonal projection $P$ on $\mathbb R^d$ let $\Omega=\operatorname{diag}(\omega_h)$, $V(P)=\mathbb E\|P\Omega^{1/2}X\|_2^2$, and $s(P)=\|P\operatorname{diag}(s_h)P\|_{\rm op}$. The proof of (P6) gives
$$
 V(P)\lesssim \Delta\log\left(1+
 \frac{\operatorname{rank}(P)s(P)}{n\Delta}\right).
$$
Indeed the projected error of the full two-angle reconstruction is no larger than the original error. Also $\|P\Omega^{1/2}z\|_2^2\le s(P)\|z\|_a^2$ by the squared operator norm of $P\operatorname{diag}(\sqrt{s_h})$. The initial Gaussian encoder in (P5) need only encode the range of $P$. Thus all steps apply with these parameters.

For a fixed finite prior one can take the principal eigenspace capturing half the second moment on each $J_i$. Its rank replaces $|J_i|$ in (P6) up to a factor of two on the bound, since $s(P)\le s^+_{J_i}$ there. To make this a uniform minimax improvement one needs suitable ranks uniformly over the relevant priors. No such guarantee is assumed here.
