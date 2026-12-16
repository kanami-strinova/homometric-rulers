# How many groups can share one lower bound?

This note strengthens the [single-group comparison](comparison.md). It proves a sufficient criterion for removing the logarithmic term. It does not assume that a prescribed number of groups always suffices. The notation $a_h,\omega_h,\|\cdot\|_a,\|\cdot\|_\omega$ and $K_J$ is as in that note, with $m_0=k$.

## Claim

Let $P$ obey just the complementary noise condition (the second inequality in (1) of the comparison note). Partition its complement $J$ into $p\ge1$ nonempty groups $J_i$. The formulas below assume $p\ge1$. For empty $J$, Section 4 of the comparison note alone gives the bound with factor $C(1+C_0)\beta$. Suppose

$$
 s_i\le\omega_h/a_h\le D_i s_i\quad(h\in J_i),\qquad
 \|T(\Pi_{J_i}z)\|_{\rm op}\le\Gamma_i\|T(z)\|_{\rm op}
 \quad(\operatorname{supp}z\subseteq J)
 \tag{M1}
$$

with $s_i>0$, $D_i,\Gamma_i\ge1$. The second requirement is **only on the span of the active coordinates**. For any ordered complete homometric pair at the given counts, set $D_*=\max_i D_i\Gamma_i^2$. Then

$$
 \boxed{\displaystyle
 \mathcal M_A/\mathcal M_B
 \lesssim (1+C_0)D_*\,\beta
 \left\lceil\frac{p}{\lfloor\sqrt{\beta}\rfloor}\right\rceil .}
 \tag{M2}
$$

In particular $p=O(\sqrt{\beta})$ groups with $C_0,D_*=O(1)$ incur no logarithmic penalty even when $p$ tends to infinity and their precision ratios are arbitrarily far apart.

A sufficient condition for $\Gamma_i\le C$ is a signed measure of total variation at most $C$ whose cosine coefficients agree with $\mathbf1_{J_i}$ on $J$. This follows by integrating the phase contractions $C_\varphi$. Even and odd classes have $\Gamma_i=1$. For the pair of residue classes $\pm j\bmod m$, use the uniform grid $2\pi l/m$ with weights $2\cos(2\pi jl/m)/m$, halving these weights when $j\equiv-j\bmod m$. Thus $\Gamma_i\le2$. These examples verify the multiplier part only. The ratio and complement conditions still need to be checked.

## 1. A scale for each group independent of either design

For $\rho>0$ let $N_i(\rho)$ be the largest cardinality of a $\rho/4$-separated set in $K_{J_i}\cap\{\|z\|_a\le\rho\}$ in the $a$-norm. Define
$$
 t_i=\sup\{\rho>0:\log N_i(\rho)\ge n\rho^2\},\qquad
 R_i=s_i t_i^2 .
$$
These numbers are positive by taking a sufficiently short segment on one lag. Compactness bounds them from above. No monotonicity in $\rho$ is needed.

At $\rho_i=2t_i$ choose a maximal separated net with at most $N_i(\rho_i)$ elements. It covers at radius $\rho_i/4$. Use no tests if $\sup_{z\in K_{J_i}}\|z\|_a\le\rho_i$. Otherwise the packing has at least two possible points and $n\rho_i^2>\log N_i(\rho_i)\ge\log2$, so (5) of the comparison note gives $\mathbb E Z_i^2\lesssim1$ for the squared normalized maximum as in that note. Its argument uses $\|D_A(v)\|_{\rm op}\le r\le1$ on the net.

Use a separate candidate $t'_i$ for each group. Minimize to within one the sum of the common complementary operator error and just group $i$'s test error. No candidate needs to pass every group's tests. For $z=\Pi_J(t'_i-t)$ this gives $\|T(z)\|_{\rm op}\le (3+2E+2Z_i)r$, where $\mathbb E E^2\lesssim C_0$. By (M1) the same bound with an extra factor $\Gamma_i$ applies to $\Pi_{J_i}z$. The tests are supported in $J_i$. The rescaling argument in the comparison note applied to $\Pi_{J_i}z$ now gives
$$
 \mathbb E\|\Pi_{J_i}(t'_i-t)\|_\omega^2\lesssim(1+C_0)D_i\Gamma_i^2 R_i.
$$
Combine those individual coordinates with the empirical estimator on $P$. Section 4 of the comparison note controls its risk. Thus
$$
 \mathcal M_A\lesssim(1+C_0)
 \left(\beta\mathcal M_B+\sum_i D_i\Gamma_i^2 R_i\right). \tag{M3}
$$

## 2. Simultaneous decoding with side information

Take any subset $I$ of at most $\lfloor\sqrt\beta\rfloor$ groups. For each choose $\tau_i>t_i/2$ in the defining set for $t_i$, and a packing of size $N_i=N_i(\tau_i)$. Independently draw a uniform packing point $z_i$ and uniform angle $\varphi_i$. Use the **same** prior for all group losses,
$$
 T=H-rI_d/4+\alpha\sum_{i\in I} T(C_{\varphi_i}z_i),\qquad
 \alpha=c/\sqrt\beta ,
$$
where $c>0$ is sufficiently small. By the triangle inequality the perturbation around $H-rI_d/4$ has norm at most $cr\le r/4$, hence all matrices are in the ball and dominate $H/2$.

For the error in decoding index $i$ we may reveal all other indices and all angles. Compare to the reference with the $i$th summand omitted. The reference still dominates $H/2$. Conditional on the other groups the same quadratic bound as (3) of the comparison note holds with a possibly larger absolute constant. Indeed the omitted term has norm at most $\alpha r$ and the reference has minimum eigenvalue at least $r/2$. Apply inverse tensor order against $H$ before averaging over the independent angle $\varphi_i$. The joint KL to the reference, including the revealed variables, is at most
$$
 C n\alpha^2\beta \tau_i^2\le C c^2\log N_i .
$$
Consequently any decoder has probability of error at least $1/4$ by Fano when $N_i\ge4$. For $2\le N_i<4$, compare each hypothesis to the common reference by Pinsker. The average success probability is at most $1/N_i+\sqrt{Cc^2\log N_i/2}\le3/4$. Use the same absolute $c$ for both cases.

For any given estimator of the full matrix first project onto the symmetric Toeplitz space. Write $r_i'$ for its average squared $\omega$-error in $J_i$ under this one prior. Thresholding the cosines at $u$ as in Section 2 of the comparison note, the average squared $a$-error in reconstructing the packing vector is at most
$$
 2u\tau_i^2+\frac{r_i'}{s_i\alpha^2 u^2}.
$$
This uses disjoint coordinate supports. Nearest-point decoding must have at least $1/4$ probability of error, and such errors require distance at least $\tau_i/8$. Fix $u<1/1024$. It follows that $r_i'\gtrsim s_i\alpha^2\tau_i^2\gtrsim R_i/\beta$. The revealed information may differ across decoders, but the risks being summed belong to a single estimator under a single joint prior. Hence
$$
 \sum_{i\in I}R_i\lesssim \beta\mathcal M_B. \tag{M4}
$$
Partition the groups into batches and use (M4) once per batch in (M3). This proves (M2).

## 3. A finer capacity criterion

Define $w_i=\min\{1,\sqrt2 t_i(\sum_{h\in J_i}1/m_h)^{1/2}/r\}$. The proof of (M4) also works for every subset with $\sum_{i\in I}w_i\le\sqrt\beta$, irrespective of its cardinality. Indeed $\|T(z_i)\|_{\rm op}\le |z_{i,0}|+2\sum_{h>0}|z_{i,h}|\le\sqrt 2\|z_i\|_a(\sum_{h\in J_i}1/m_h)^{1/2}$ by Cauchy–Schwarz and $\tau_i\le t_i$. Phase modulation preserves the bound. Since $w_i\le1\le\sqrt\beta$, grouping successive terms until the next would overflow gives at most $1+2\sum_i w_i/\sqrt\beta$ batches. Thus
$$
 \frac{\mathcal M_A}{\mathcal M_B}\lesssim
 (1+C_0)D_*\left(\beta+\sqrt\beta\sum_i w_i\right). \tag{M5}
$$
One can use the smaller of (M2) and (M5). This is not yet an unconditional bound by $C\beta$. In particular the number of bands, their multiplier costs and their combined operator radii may all be large. No argument here shows that a partition with the desired costs exists for every complete homometric pair.

## 4. An improvement for groups of small radius

Write $b_i=D_i\Gamma_i^2$, $\ell=\lceil\log(16d)\rceil$ and $b_*=\max_i b_i$. The following refinement of (M5) also accounts for heterogeneity of projection costs:
$$
 \frac{\mathcal M_A}{\mathcal M_B}
 \lesssim (1+C_0)\left(\beta b_*+
 \sum_i b_i\min\{\sqrt\beta\,w_i,\ell w_i^2\}\right).
 \tag{M6}
$$

To prove this, first extend (M4) to sets satisfying $\ell\sum_{i\in I}w_i^2\le\beta$. Recall the independent variables in the proof of (M4). Multiply the matrices $X_i=T(C_{\varphi_i}z_i)$ by independent uniform signs $\epsilon_i$ and reveal the signs. Write $S_*=\sum_{i\in I}\epsilon_i X_i$. Conditional on the matrices, expand the trace of the even power. Every surviving word admits at least one pairing of equal indices. Bound the absolute trace by $d$ times the product of the operator norms, then sum over all pairings, allowing overcounting. This gives
$$
 \mathbb E_\epsilon\|S_*\|_{\rm op}^{2\ell}
 \le\mathbb E_\epsilon\operatorname{tr}(S_*^{2\ell})
 \le d(2\ell-1)!!\left(r^2\sum_{i\in I}w_i^2\right)^\ell .
$$
Decrease $c$ in $\alpha=c/\sqrt\beta$ so that $c\le1/16$ and $128c^2\le e^{-1}$. The event $G_0=\{\|\alpha S_*\|_{\rm op}\le r/8\}$ has failure probability at most $d(128c^2)^\ell\le1/16$, by Markov and $(2\ell-1)!!\le(2\ell)^\ell$.

Conditioning on this event before decoding might destroy independence. Instead construct an auxiliary experiment for each $i$ under the original, unconditioned sampling of all indices, angles and signs. Put $S_{-i}=S_*-\epsilon_iX_i$. If $\|\alpha S_{-i}\|_{\rm op}\le r/4$, use covariance $H-rI_d/4+\alpha S_*$ and delete term $i$ in its reference law. Otherwise use $H-rI_d/4$ in both laws. The branch is independent of index $i$ and its angle. In the first branch the reference dominates $H/2$, and the relative perturbation has norm at most $2c$. The covariance is therefore positive definite even if it leaves the parameter ball off $G_0$. The KL argument for (M4) still applies, with zero contribution in the second branch. Hence each decoder fails with probability at least $1/4$.

On $G_0$ the first branch is taken for every $i$ since $\alpha\|X_i\|_{\rm op}\le r/16$. All experiments now have the same admissible covariance. Each decoding error intersects $G_0$ with probability at least $3/16$. Use the same threshold reconstruction as before, also dividing by the revealed sign. Its mean squared error multiplied by $\mathbf1_{G_0}$ is at least $3\tau_i^2/1024$. The unconditional cost of discarded cosines is at most $2u\tau_i^2$ with $u<1/1024$. Thus the group risk restricted to $G_0$ is still at least a constant times $R_i/\beta$. Summing the restricted risks costs at most the worst-case risk, proving (M4) for this second capacity constraint.

For each $x\in[0,b_*]$, split $\{i:b_i>x\}$ according to which cost in (M6) is smaller. Apply the batching argument separately to the two lists with item costs $\sqrt\beta\,w_i$ and $\ell w_i^2$, respectively, and capacity $\beta$. Every chosen cost is at most $\sqrt\beta\le\beta$. By (M4),
$$
 \sum_{b_i>x} R_i\lesssim\mathcal M_B
 \left(\beta+\sum_{b_i>x}\min\{\sqrt\beta\,w_i,\ell w_i^2\}\right).
$$
Integrate over $x$ and apply (M3). This proves (M6).

## 5. A scale for the risk of one design

Let $U=\sum_{h\in P}\omega_h/(nm_h)+\sum_i R_i$. The upper bound before using the complement lower bound, the good-sign argument for $P$ and (M4) imply
$$
 \frac{cU}{\beta(1+C_0+\lceil p/\lfloor\sqrt\beta\rfloor\rceil)}
 \le\mathcal M_S\le C(1+C_0)b_* U . \tag{M7}
$$
In particular, if $\beta,C_0,b_*$ and $p$ are bounded, $U$ describes the individual risk up to constants. All its ingredients depend only on lag counts, the loss, the operator ball and the sample size. The local packing numbers may be difficult to compute. This characterization does not assert that the simpler coordinatewise proxy in v7 has the same property.

## 6. Windows with a transition region

There is also a version that permits leaving out inconvenient lags. Take disjoint nonempty $J_i\subseteq P^c$ without requiring that they cover $P^c$. Retain the second inequality of (1) and the norm ratio condition on each $J_i$. Replace the projection condition by a real coordinate multiplier $\psi_i$ supported on $J_i$ when restricted to $P^c$, with
$$
 \|T(\psi_i z)\|_{\rm op}\le\Gamma_i\|T(z)\|_{\rm op}
 \quad(\operatorname{supp}z\subseteq P^c),\qquad
 |\psi_i(h)|\ge1\quad(h\in C_i\subseteq J_i).
$$
Here $\psi_i z$ denotes coordinatewise multiplication. Take $\Gamma_i\ge1$. The remaining set $V=P^c\setminus\bigcup_i C_i$ includes all transition regions. Put
$$
 G_V=\max\left\{\sum_{h\in V}\omega_h u_h:
 0\le u_h\le1/(nm_h),\ \sum_{h\in V}u_h\le r^2\right\}.
$$
Then
$$
 \mathcal M_A\lesssim (1+C_0)\mathcal M_B
 \left(\beta b_*+\sum_i b_i\min\{\sqrt\beta\,w_i,\ell w_i^2\}\right)+G_V .
 \tag{M8}
$$

Indeed, for the net in $K_{J_i}$ test along $\psi_i v$ and normalize by $\Gamma_i\rho_i^2$. The single-lag input gives $|\psi_i(h)|\le\Gamma_i$ on $P^c$. The bounds for (5) become $F\le\Gamma_i\rho_i$, $U\le\Gamma_i r$, so the normalized maximum still has bounded second moment. The fitted difference $q=\Pi_{P^c}(t'_i-t)$ obeys the same operator bound as before. Apply the net argument to $\psi_i q$ using $\langle v,\psi_i q\rangle_a=\langle\psi_i v,q\rangle_a$. This bounds the error on $C_i$ by the original group estimate. All lower bounds use the entire disjoint sets $J_i$ and are unchanged.

On $V$, use the empirical estimate shrunk toward the center with empirical weight $(1-s/\omega_h)_+$. The first column gives $\sum_h(t_h-t_h^0)^2\le r^2$. The risk on $V$ is at most $18[sr^2+\sum_{h\in V}(\omega_h-s)_+/(nm_h)]$. Minimize over $s\ge0$ to obtain $18G_V$, by filling the largest weights first. In particular, (M8) gives an order-$\beta$ comparison if its first term has that order and $G_V\lesssim \beta\mathcal M_B$. An entirely count-based sufficient test for the latter is
$$
 G_V\lesssim\frac{\sum_{h\in P}\omega_h/(nm_h)+\sum_i R_i}
 {1+C_0+\lceil p/\lfloor\sqrt\beta\rfloor\rceil},
$$
by the lower bound of (M7), which did not require covering $P^c$.

For an explicit cutoff let $b$ be a positive integer with $2b<d$. For normalized circle measure $\mu$, let $F_m(\theta)=|\sum_{j=0}^{m-1}e^{ij\theta}|^2/m$. Take the cosine coefficients of
$$
 \delta_0-2\cos(d\theta)(2F_{2b}(\theta)-F_b(\theta))\,d\mu(\theta)
$$
where $\delta_0$ is unit point mass. Its total variation is at most seven. The coefficients of $2F_{2b}-F_b$ are one on $|h|\le b$ and zero on $|h|\ge2b$. Thus the multiplier equals one on $0\le h\le d-2b$ and zero on $d-b\le h<d$. Use $J_1=P^c\cap[0,d-b)$ and $C_1=P^c\cap[0,d-2b]$ if nonempty. Then $G_V\le\min\{(4b-2)r^2,2b(2b-1)/n\}$ by summing the weights on the last $2b-1$ lags or using their maximum. This construction avoids a sharp projection at the boundary. The norm ratio condition must still hold on $J_1$.
