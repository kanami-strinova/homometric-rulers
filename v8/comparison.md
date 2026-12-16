# Log-free risk comparison by tests on lag increments

Unsigned post-v7 research note. These statements are independent of the replicated lower bound. They concern experiments on two fixed complete homometric rulers and are not yet formalized.

## 1. Statement

Use the [v7 model](https://github.com/kanami-strinova/homometric-rulers/blob/v7/v7/upper.md). For $d\ge2$, the known center $T_0$ has diagonal 1, first off-diagonal $a$ with $|a|\le1/2$, and zero other lags. The parameter is any positive definite real symmetric Toeplitz matrix $T$ with $\|T-T_0\|_{\rm op}\le r$, $0<r\le1$. All lags including the variance may vary. One observes the coordinates in $S\subseteq\{0,\ldots,d-1\}$ of $n\ge1$ independent $N(0,T)$ vectors. Write $m_h=|\{x\in S:x+h\in S\}|$ for $0\le h<d$, including $m_0=k=|S|$. Completeness means $m_h>0$ throughout. Homometry means equality of all these counts. No bound on $k$ is required. Write $t^0$ for the known center coordinates, $T(z)$ for the full $d$-by-$d$ real symmetric Toeplitz matrix with lag vector $z$, and $D_S(z)=T(z)_S$. Set
$$
 \omega_0=d,\quad\omega_h=2(d-h)\quad(h>0),\quad
 a_0=k,\quad a_h=2m_h\quad(h>0),\quad
 \|z\|_a^2=\sum a_h z_h^2=\|D_S(z)\|_F^2,\quad
 \|z\|_\omega^2=\sum\omega_h z_h^2 .
$$
Here $k=|S|$. The symbol $a_h$ denotes a count and is distinct from the MA(1) coefficient $a$. The two norms are common to the two designs. Let $\beta=((1+r)/(1-2|a|+r))^{3/2}$ and let $\mathcal M_S$ be the infimum over all measurable estimators of the worst-case expected squared Frobenius error in the full matrix.

**Comparison theorem.** Let $J$ be a nonempty set of lags and $P$ its complement in $\{0,\ldots,d-1\}$. Assume for some $s>0$, $D\ge1$ and $C_0\ge0$,
$$
 s\le\omega_h/a_h\le Ds\quad(h\in J),\qquad
 \frac{\log(4d)}{n}\left(1+\frac{\log(4d)}n\right)\sum_{h\in P}\frac1{m_h}\le C_0 r^2 .
 \tag{1}
$$
For any ordered complete homometric pair $A,B$,
$$
 \mathcal M_A \ \le\ C(1+C_0)D\,\beta\,\mathcal M_B. \tag{2}
$$
The constant $C$ is absolute. There is no assumption on the additive structure, cardinality or position of $J$. In particular the conclusion applies to a dispersed hard set of comparable information per unit of loss. It also applies at $n=1$. This is a sufficient condition and does not establish the unrestricted phase diagram.

The geometric quantity used below is the size of a packing of **differences between candidate signals** confined to $J$. One does not need the projection of every individual signal to $J$ to have small operator norm. Nor is it necessary to construct different tests for different noisy estimates of the other lags.

## 2. A randomized-modulation packing bound

Write $H=T_0+rI$, $K_J=\{z:\operatorname{supp}(z)\subseteq J,\ \|T(z)\|_{\rm op}\le r\}$. For a uniform angle $\varphi$ on the circle put $(C_\varphi z)_h=z_h\cos(h\varphi)$. The real part of unitary diagonal phase conjugation gives $\|T(C_\varphi z)\|_{\rm op}\le\|T(z)\|_{\rm op}$. For $0<\alpha\le1/4$ and $z\in K_J$ consider the parameter
$$
 T_z=H-rI/4+\alpha T(C_\varphi z).
$$
This is in the original parameter set and is at least $H/2$ in Loewner order. In the following lower bound the angle is independent of the packing index and is revealed to the decoder.

Write $J_B(H)$ for the one-observation Fisher information in the full lag model. Its diagonal satisfies $J_B(H)_{hh}\le 2\beta m_h$ as in v7, equation (6). For clarity this follows by changing alternating signs and writing the normalized precision as a nonnegative path walk series. Its row sums are at most $1/\eta$ and its entries at most $1/\sqrt{\eta}$, where $\eta=\beta^{-2/3}$. The latter follows from the diagonal bound by the generating function for central binomial coefficients and positive definiteness. The lag matrix has at most two ones per row and total mass at most $2m_h$.

Let $P_z$ denote the joint law of the angle and $n$ observations under $T_z$ on $B$. Orthogonality of the cosines removes the off-diagonal information entries after averaging. More explicitly, for $U=(H-rI/4)_B$ and $V=\alpha U^{-1/2}D_B(C_\varphi z)U^{-1/2}$, one has $\|V\|_{\rm op}\le1/3$. Therefore
$$
 D_{\rm KL}(P_z\Vert P_0)
 =\tfrac n2\mathbb E_\varphi\operatorname{tr}(V-\log(I+V))
 \le C n\alpha^2\mathbb E_\varphi (C_\varphi z)^\top J_B(H)(C_\varphi z)
 \le C n\alpha^2\beta\|z\|_a^2 . \tag{3}
$$
Here $U\succeq3H_B/4$ and inverse tensor order justify the middle comparison.

Let $\rho^2=K\beta\mathcal M_B/s$, for an absolute constant $K$ to be chosen. Take a maximal $\rho/4$-separated family $\mathcal N$ in $K_J\cap\{\|z\|_a\le\rho\}$ for the $a$-norm. The minimax risk is strictly positive by testing two distinct nearby diagonal covariances of overlapping densities. For a uniform index in $\mathcal N$, estimate using a rule with risk $\le2\mathcal M_B$, projecting the output onto the Toeplitz subspace. Subtract the known shifted center. Divide the resulting coordinates in $J$ by $\alpha\cos(h\varphi)$ when $|\cos(h\varphi)|\ge u$, and put all other entries to zero. For $0<u<1/2$, the discarded fraction in expectation costs at most $2u\rho^2$, since the probability for each fixed positive lag is at most $2u$, and lag zero is retained. The mean squared $a$-error is bounded by
$$
 2u\rho^2+\frac{2\mathcal M_B}{s\alpha^2u^2}.
$$
Taking $u$ a sufficiently small absolute constant, $\alpha=1/(4\sqrt\beta)$ and $K$ sufficiently large makes nearest-point decoding have error probability at most $1/4$ by Markov's inequality at radius $\rho/8$. The decoder does not need the modulated packing to remain separated for every angle. Fano's inequality and (3), using the common reference $P_0$ for the mutual information upper bound, give
$$
 \log|\mathcal N|\le C(1+n\rho^2). \tag{4}
$$
If $\sup_{z\in K_J}\|z\|_a>\rho$, the two points $\pm z'$ obtained by scaling a vector to norm $\rho$ also admit decoding with probability of error at most $1/4$. Pinsker and the triangle inequality through $P_0$ then give $n\rho^2\ge c>0$. This removes the additive constant in (4) when it is needed.

## 3. Deterministic tests and a decoder using the same sample

On $A$ let $\widetilde t_h$ be the empirical average of all lag-$h$ products, pooled over the $n$ observations. Define the error $\xi=\widetilde t-t$. For any fixed vector $v$ the statistic $\langle v,\xi\rangle_a$ is an average of centered quadratic forms with coefficient matrix $D_A(v)$. Since $\|T_A\|_{\rm op}\le3$, diagonalization and the moment generating function of a centered squared standard normal imply, for $w\ge1$,
$$
 \Pr\!\left\{|\langle v,\xi\rangle_a|>
 C\big(\|v\|_a\sqrt{w/n}+\|D_A(v)\|_{\rm op}\,w/n\big)\right\}\le2e^{-w}.
 \tag{5}
$$
Indeed the log moment generating function of the sum before division by $n$ is bounded by $Cn t^2\|D_A(v)\|_F^2$ for $|t|\le c/\|D_A(v)\|_{\rm op}$. Use $-\log(1-z)-z\le Cz^2$ for $|z|\le1/2$ and optimize $t$ in that interval. For a finite collection of $N$ such forms with uniform bounds $F,U$ on the two norms, the squared maximum has expectation at most $C[F^2\log(2N)/n+U^2\log^2(2N)/n^2]$, by the union bound and integration.

Let $\Pi_P$ denote coordinate restriction with zero extension. Put $E=\|T(\Pi_P\xi)\|_{\rm op}/r$. Embedding the Toeplitz matrix into a $2d$ circulant bounds its norm by the maximum absolute value of $2d$ linear combinations of $\xi_h$, $h\in P$, with coefficients at most two. In (5) their vectors have entries given by those coefficients divided by $a_h$. Thus $F^2,U^2\le4\sum_{P}1/m_h$ and $\mathbb E E^2\lesssim C_0$ by (1).

If $\sup_{K_J}\|z\|_a\le\rho$, put $\mathcal V=\varnothing$. Otherwise put $\mathcal V=\mathcal N$. Define $Z=\max_{v\in\mathcal V}|\langle v,\xi\rangle_a|/\rho^2$, taking an empty maximum as zero. Since $F\le\rho$, $U\le r\le1$ for this collection, (4), the two-point observation and (5) give $\mathbb E Z^2\lesssim1$.

Minimize over the compact set $\{t':\|T(t'-t^0)\|_{\rm op}\le r\}$ the criterion
$$
 \frac{\|T(\Pi_P(\widetilde t-t'))\|_{\rm op}}r+
 \max_{v\in\mathcal V}\frac{|\langle v,\widetilde t-t'\rangle_a|}{\rho^2}.
$$
A measurable rule within one of the infimum suffices, for instance the first such entry in a fixed countable dense set. Call it $t'$. Its value is at most $1+E+Z$. We output $t'$ on $J$ and the unmodified $\widetilde t$ on $P$. Positivity of the output is not required. The tests use the same data as the high-precision coordinates.

Write $q=\Pi_J(t'-t)$ and $B_*=3+2E+2Z$. Then $\|T(q)\|_{\rm op}\le B_* r$ by the triangle inequality, and for every $v\in\mathcal V$, $|\langle v,q\rangle_a|\le B_*\rho^2$. If $\|q\|_a>B_*\rho$, the rescaled vector $w=\rho q/\|q\|_a$ belongs to $K_J$ and has norm $\rho$. In the case $\sup_{K_J}\|z\|_a\le\rho$, the stronger fact $q/B_*\in K_J$ already gives a contradiction. Otherwise pick $v\in\mathcal N$ within $\rho/4$ of $w$. Then
$$
 \tfrac34\rho\|q\|_a\le\langle v,q\rangle_a\le B_*\rho^2 .
$$
Thus $\mathbb E\|q\|_\omega^2\lesssim Ds(1+C_0)\rho^2\lesssim (1+C_0)D\beta\mathcal M_B$. All comparisons used a fixed family of directions chosen independently of the noisy center estimate.

## 4. Cost of the complement

We include a short proof independent of the smooth-prior argument in v7. For $P\ne\varnothing$, put independent fair signs on the amplitudes $\lambda_h=c/\sqrt{\beta n m_h(1+C_0)}$ for $h\in P$, around $H-rI/4$. Take $c>0$ sufficiently small. Hoeffding applied to each of the same $2d$ circulant frequencies and (1) show that at least $15/16$ of the signs give perturbations of operator norm at most $r/4$. Indeed the failure probability is at most $4d\exp[-r^2/(128\sum_P\lambda_h^2)]$. All good vertices are admissible.

For each $h$, at least $7/8$ of the edges in its direction have two good endpoints. On such an edge the two matrices are between $H/2$ and $H$. Their one-coordinate change $2\lambda_h$ has relative entropy for $n$ observations bounded by $C n\lambda_h^2 J_B(H)_{hh}\le C'c^2$, using the Gaussian formula on a relative spectrum in $[1/2,2]$. Pinsker bounds total variation by $1/2$ after decreasing $c$. By Frobenius orthogonal projection we may restrict to symmetric Toeplitz estimators. For each good edge the two squared errors in that coordinate, summed in expectation under their respective laws, are at least $\lambda_h^2/2$ by the sign test. Sum over coordinates and good edges, and divide by the full number of sign vectors. This gives
$$
 \mathcal M_B\gtrsim \sum_{h\in P}\omega_h\lambda_h^2.
$$
The risk on $P$ of the empirical means is at most $18\sum_P\omega_h/(nm_h)$, proving (2). For empty $P$ this last step is unnecessary.

### Interpretation and obstruction

Condition (1) asks for small noise in the operator norm of the complementary lags and comparable ratios of the two quadratic norms on the remaining lags. There is no count penalty for gaps in the hard set. For a set of unit multiplicities in a fixed interior fraction of the lag range, the norm comparison on $J$ is immediate with a constant $D$. A sufficient criterion for the complement when $n\ge\log(4d)$ is $\sum_P1/m_h\lesssim nr^2/\log(4d)$. The theorem is especially useful when a knapsack risk proxy overestimates both individual risks.

The missing case has poorly measured lags at many different values of $\omega_h/a_h$. Repeating this argument for each band without verifying the complementary constraint would be invalid. Even if each band could be bounded in isolation, adding the resulting estimates of the same denominator would introduce another factor. Neither difficulty is resolved by (2) alone.
