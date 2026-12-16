# Small samples at arbitrary radii

Unsigned work following [v6](https://github.com/kanami-strinova/homometric-rulers/releases/tag/v6). This argument is separate from the Lean formalization. It sharpens the rate in the companion [independent review](referee.md) and replaces the assumption $r\to0$ in v6, Theorem 5.

## 1. The constant and the uniform estimate

Let $d\ge6$, $n\ge1$, $|a|\le 1/2$, $0<r\le1$. Write $f(\theta)=1+2a\cos\theta$, $T_0=T_d(f)$ and use normalized measure $\nu=d\theta/(2\pi)$ on the circle. Here $T_d(g)_{ij}=\int e^{i(i-j)\theta}g(\theta)\,d\nu$. For a fixed nonempty set $S\subseteq\{0,\ldots,d-1\}$ with $k$ points observe $n$ independent real Gaussian samples with mean zero and covariance $T_S$. The risk $\mathcal M_S$ is the infimum over all measurable estimators of the maximum (supremum) expected squared Frobenius error on positive definite real symmetric Toeplitz matrices in the operator ball of radius $r$ centered at $T_0$. Define

$$
 R(\theta)=\min\{r,(f(\theta)+r)/2\},\quad
 B(a,r)=\int (R/r)^2\,d\nu,\quad
 x=nQr^2/d,\quad \ell=\log(e/x),\quad b=x^{1/5}.
$$

**Proposition.** For $Q\ge1$, $k^2\le Qd$ and $x$ sufficiently small, uniformly over **complete** rulers and all the parameters above,

$$
 \left|\mathcal M_S/(dr^2)-B(a,r)\right|\le C b .
 \tag{1}
$$

In particular the maximum ratio over any nonempty family of ordered complete homometric pairs containing identical pairs is $1+O(b)$. In fact $1/4\le B\le1$, and completeness is used here only to stay within the assumptions of the small-radius result in v6. Homometry is unnecessary for (1). The error exponent is an upper estimate on the remainder. The [finite-dimensional construction](sharpness.md) shows that the exponent for (1) is best possible uniformly. It says nothing about optimality of the remainder for ratios.

If $r\le1-2|a|$ then $B=1$. In the opposite extreme $a=\pm1/2,r=1$ gives $B=9/16+1/2-1/\pi=17/16-1/\pi$ by integrating $1$ on the positive cosine half and $(1+\cos\theta/2)^2$ on the other half. Thus convergence of the ratio to one need not mean that the center estimator is efficient.

**Preliminaries.** For $0<s<1$ the sublevel set $f\le s$ has measure at most $C\sqrt{s}$. After a shift by $\pi$ if needed, $f=1-2|a|\cos\theta$. Near zero use $1-\cos\theta\ge 2\theta^2/\pi^2$ and on the other half $f\ge1$. Thus $1-B=O(\sqrt r)$. If $r\le4b^2$, take $\varepsilon=\max(4r,\sqrt x)$ in [v6, Theorem 5](https://github.com/kanami-strinova/homometric-rulers/blob/v6/v6/minimax/minimax.tex). For small $x$ the relative deficit from one is $O(\sqrt r+x^{1/4})=O(b)$, proving (1) in this range. Henceforth $r>4b^2$. In particular $d\ge r^2/x>16/b$. With $y=db>16$, we have $\sqrt r\le b y^{1/4}$ and $d\sqrt r\le y^{5/4}$.

## 2. Upper bound via low-rank off-diagonal displacement

Set $H=T_0+rI$, $A=H-T$, $G=\min(H,2rI)$ by spectral calculus. Then $0\preceq A\preceq H$ and $A\preceq2rI$. These two inequalities do not imply $A\preceq G$ (see the six-dimensional example in [the review](referee.md)). Use the deterministic estimator $H-G/2$. Split into the eigenspaces of $H$ below or equal to and strictly above $2r$. In this decomposition $0\preceq A_{ii}\preceq G_{ii}$ for $i=1,2$. Thus $\operatorname{tr}A_{ii}^2\le\operatorname{tr}A_{ii}G_{ii}$ and
$$
 \|A-G/2\|_F^2\le\tfrac14\operatorname{tr} G^2+2\|A_{12}\|_F^2 .
 \tag{2}
$$

The commutator $[H,A]$ has rank at most four. Multiplying a Toeplitz array on either side by the nearest-neighbor adjacency matrix gives matching entries away from the first and last rows and columns, and $H$ is affine in this adjacency matrix.

If the split is nontrivial, $a\ne0$. Let $\lambda_s$ be the largest eigenvalue on the first side. Divide the positive differences on the second side, $\lambda_j-\lambda_s$, into dyadic groups $[z,2z)$. For now take only differences less than $2r$. There are $O(1+\log(d\sqrt r))$ occupied groups. Indeed the path eigenvalues are $1+r+2a\cos(j\pi/(d+1))$ and the smallest gap is at least $c|a|/(d+1)^2$ by the cosine difference formula. For $r\le1/2$ a nontrivial split forces $|a|\ge1/4$, giving the claim. For $r>1/2$ use the full spectral spread $4|a|$ as an upper bound on the differences. Fix one group. In the eigenbasis of $H$ let $C,D$ be the restrictions of $H-\lambda_s I$ to the first side and this group, and let $V$ be the corresponding block of $A$. Then $C\preceq0$, $zI\preceq D\preceq2zI$ and
$$
 W=V-(C-2zI)^{-1}V(D-2zI)=(C-2zI)^{-1}(CV-VD)
$$
has rank at most four. The subtracted term has both operator and Frobenius norm at most half the respective norm of $V$. Therefore
$$
 \|V\|_F\le2\|W\|_F\le4\|W\|_{\rm op}\le6\|V\|_{\rm op}\le12r.
$$
For the entire remaining block $D\succeq2rI$, $\|C\|_{\rm op}\le r$ because $H\succeq rI$ and $\lambda_s\le2r$. Use $W=V-CVD^{-1}$, again of rank at most four with the same contraction. Summing squared norms gives $\|A_{12}\|_F^2=O(r^2(1+\log y))$. After normalization this is $O(b)$ since $(1+\log y)/d\le Cb$. For an empty side the same estimate holds directly. The first term in (2) divided by $dr^2$ is a Riemann sum for $B$ with error $O(1/d)$, since the integrand on $[0,\pi]$ is monotone and takes values in $[1/4,1]$. This proves the upper side of (1). Orthogonal projection of the estimator to the Toeplitz subspace, if desired, can only improve the risk.

## 3. A spectral sign prior with a nonconstant radius

Fold the circle onto $[0,\pi]$ by distance to the minimum of $f$ (either origin works if $a=0$). A band means the inverse image of a folded interval. It is symmetric about zero on the circle. Define
$$
 c=f+r-R,\quad u=R-b\sqrt r\,\mathbf1_{\{f\le2r\}},\quad g=c-u.
$$
Since $R\ge r/2$ and $r>4b^2$, $0\le u\le r$. We have $c\ge (f+r)/2$. On $f\le 2r$ we have $g\ge b\sqrt r$. Elsewhere $g=f-r\ge f/2$. In particular
$$
 \int g^{-1}\,d\nu\le C/b,\qquad
 0\le \int(R^2-u^2)\,d\nu\le Cbr^2 .
 \tag{3}
$$
Indeed the exceptional region has measure at most $C\sqrt r$. For the remaining integral split $2r<f<1$ into doubling levels and use the sublevel estimate to get $O(1/\sqrt r)$, with a bounded contribution from $f\ge1$.

Partition the folded interval into finitely many bands $I_j$ of masses $p_j$. For independent fair signs put
$$
 T_\sigma=T_d(c)+\sum_j\sigma_j V_j,\qquad V_j=T_d(u\mathbf1_{I_j}) .
$$
The symbol lies between $g>0$ and $f+r$, and its difference from $f$ lies in $[-r,r]$ since $R+u\le2r$. Thus all these covariances are admissible. Abbreviate
$$
 W_j=(V_j)_S,\quad G_0=T_d(g)_S,\quad C_0=T_d(c)_S,\qquad
 \alpha=\max_j\operatorname{tr}(G_0^{-1}W_j).
$$
They satisfy $W_j\succeq0$, $\sum W_j=C_0-G_0$.

Let $m_j$ denote the posterior mean of $\sigma_j$. Orthogonal projection in the space of square-integrable matrix-valued random variables gives Bayes risk exactly
$$
 \sum_j\operatorname{tr} V_j^2-\mathbb E\Big\|\sum_j m_j V_j\Big\|_F^2 .
$$
By Parseval and disjoint bands the subtracted term is at most $dr^2\sum_j p_j\mathbb E m_j^2$. The first term uses independence of the original signs only. The posterior signs can be dependent.

### 3.1. Frequency truncation

With $v_j=u\mathbf1_{I_j}$ and normalized Fourier coefficients,
$$
 d\int v_j^2\,d\nu-\operatorname{tr} V_j^2
 =\sum_{k\in\mathbb Z}\min(|k|,d)|\widehat v_j(k)|^2
 \le Cr^2[1+\log(1+dp_j)] .
 \tag{4}
$$
Indeed $v_j$ has variation $O(r)$ uniformly in $j$, because $R$ is monotone on the folded interval and the extra cut adds at most two jumps there. Thus $|\widehat v_j(k)|\le Cr\min(p_j,1/|k|)$ for $k\ne0$. Sum below $1/p_j$, between $1/p_j$ and $d$ when that interval exists, and above $d$. If $dp_j<1$ simply use $d\int v_j^2\le dr^2p_j$. For $J$ bands Jensen's inequality bounds the total normalized deficit by $C(J/d)[1+\log(1+d/J)]$.

### 3.2. Information in a single sign

For fixed other signs let $C_-$ be the sampled covariance when $\sigma_j=-1$. The positive alternative adds $2W_j$. Whitening by $C_-$ and using $z-\log(1+z)\le z^2/2$ shows that for all $n$ observations
$$
 D_{\rm KL}(P_+\Vert P_-)\le n[\operatorname{tr}(C_-^{-1}W_j)]^2
 \le n\alpha\operatorname{tr}(C_-^{-1}W_j).
$$
Here $C_-\succeq G_0$. The data densities $p,q$ after averaging over the other signs give
$\mathbb E m_j^2=\tfrac12\int(p-q)^2/(p+q)\le\int(\sqrt p-\sqrt q)^2\le D_{\rm KL}(p\Vert q)$.
The last inequality follows from $-\log t\ge1-t$ applied to $t=\sqrt{q/p}$. By the log-sum inequality the mixed divergence is bounded by the mean conditional divergence.

If $\alpha\le1/2$, we have
$$
 \mathbb E C_-^{-1}\preceq 4 C_0^{-1},\qquad
 \mathbb E m_j^2\le 4n\alpha\operatorname{tr}(C_0^{-1}W_j).
 \tag{5}
$$
To see this, set $D=C_0-W_j$ and $\Delta=\sum_{l\ne j}\sigma_l W_l$. Then $C_-=D+\Delta$ and $D\succeq(1-\alpha) C_0$ by $W_j\preceq\alpha G_0$. The exact inverse expansion gives
$$
 \mathbb E C_-^{-1}=D^{-1}+D^{-1}\mathbb E(\Delta C_-^{-1}\Delta)D^{-1}.
$$
The middle expectation is bounded above by $\sum_{l\ne j} W_lG_0^{-1}W_l\preceq\alpha C_0$, using independence of the other signs. This proves (5).

### 3.3. Two trace estimates for the partition

Let $\tau(I)=\operatorname{tr}\{G_0^{-1} T_d(\mathbf1_I)_S\}$. This is a nonatomic measure on the folded interval. Its total mass is at most $Ck/b$. Indeed for any vector $z$ on $S$,
$$
 z^*G_0^{-1}z=\sup_w\{2\operatorname{Re}(z^*w)-w^*G_0 w\}
 \le z^* T_d(1/g)_S z .
$$
This follows by applying the scalar square-completion inequality to the Fourier polynomials of $z,w$ (extended by zero outside $S$), then integrating. Take traces and apply (3). In particular $\operatorname{tr}(G_0^{-1}W_j)\le r\tau(I_j)$.

For the second estimate let $t$ be folded distance to the minimum. We have
$$
 \operatorname{tr}(C_0^{-1} W_j)
 \le C rk\int_{I_j}\frac{d\nu}{f+r}
 \le C rk\int_{I_j}\frac{d\nu}{r+t^2}.
 \tag{6}
$$
To prove this, conjugate by alternating signs when needed so that $f=\delta+(1-\delta)(1-\cos t)$, $\delta=1-2|a|$. On vectors $z$ supported in $S$ and extended by zero, $z^*H_S z=(r+\delta)\|z\|^2+(1-\delta)\|\nabla z\|^2/2$ with the consecutive first difference on the integer line. The Fourier polynomial $Z(t)$ satisfies $|Z(t)|^2\le k\|z\|^2$ and $2(1-\cos t)|Z(t)|^2\le 2k\|\nabla z\|^2$ by Cauchy--Schwarz on at most $2k$ difference sites. Thus $(f+r)|Z(t)|^2\le2k z^*H_S z$. By duality the sampled plane wave has inverse-$H_S$ energy at most $2k/(f+r)$. Now $C_0\succeq H_S/2$. Integrating against $u\mathbf1_{I_j}$ proves the first inequality. For the second use $f\ge c_1 t^2$ on the folded interval, for an absolute $c_1>0$.

## 4. Two ranges of dimension

Each choice below gives a truncation deficit (4) of order at most $b$ after division by $dr^2$, and a posterior contribution $\sum p_j\mathbb E m_j^2=O(b)$. Together with (3) these imply the lower side of (1).

**When $y=db\ge\ell$.** Take $m=\lceil y/\ell\rceil$. Intersect the partition into $m$ equal $\tau$ masses with the partition that splits each of $[0,\sqrt b]$ and $[\sqrt b,\pi]$ into $m$ equal lengths. There are at most $3m$ intervals. We have
$$
 \alpha\le Crk/(bm)\le C\sqrt x\,d/(bm)\le C\sqrt b\,\ell=o(1).
$$
The last two steps use $rk\le d\sqrt{x/n}$, $x=b^5$ and $m\ge db/\ell$. The deficit in (4) is at most $C(m/d)[1+\log(1+d/m)]=O(b)$. The weighted integral in (6) satisfies
$$
 \sum_j p_j\int_{I_j}\frac{d\nu}{r+t^2}
 \le \frac{C}{m}\left(\frac{\sqrt b}{\sqrt r}+\frac1{\sqrt b}\right)
 \le\frac{C}{m\sqrt b},
$$
using the maximum interval lengths on each side and $r>4b^2$. Equations (5) and (6) give
$$
 \sum_j p_j\mathbb E m_j^2
 \le C\frac{n r^2 k^2}{b^{3/2}m^2}
 \le C b^{3/2}\ell^2=O(b).
$$

**When $16<y=db<\ell$.** Two bands suffice. Let $s=b y^2$. For small $x$, $s=o(1)$ uniformly and $s/\sqrt r\ge y^{7/4}$. Thus outside the shorter band $[0,s]$ we have $f>2r$ and $u=r$. For the long band subtract the constant $r$ from its symbol before bounding all nonzero Fourier coefficients. Both symbols now have nonconstant parts supported in the short band and of variation at most $Cr$. The zero coefficient has zero weight in the deficit. Repeating (4) gives a combined normalized deficit at most
$$
 C[1+\log(1+ds)]/d=C b[1+\log(1+y^3)]/y=O(b).
$$
The crude bound $\alpha\le Crk/b\le C\sqrt b\,y=o(1)$ is sufficient. The weighted integral is at most $C(s/\sqrt r+1/s)$. Consequently (5) and (6) give
$$
 \sum_j p_j\mathbb E m_j^2
 \le C\frac{x d^2}{b}\left(\frac{s}{\sqrt r}+\frac1s\right)
 \le C (b^2 y^4+b)=O(b),
$$
since $y<\ell$ and $\sqrt r>2b$. This proves (1).

### Scope

The constants do not depend on dimension, radius, sample size, the moving-average coefficient or the design. The result concerns each risk relative to a common continuum function. The [sharpness argument](sharpness.md) concerns this particular approximation. It does not assert a nontrivial lower bound on $\mathcal R-1$ or on any fixed-pair difference. The large-sample risk separation and the small-sample approximation are logically distinct.
