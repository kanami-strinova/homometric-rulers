# Sharpness of the one-design weak-sample approximation

Use the real Gaussian Toeplitz model with squared Frobenius risk $\mathcal M_S$. Put $f(\theta)=1+2a\cos\theta$,
$$
B(a,r)=\int_{-\pi}^{\pi}\min\!\left(1,\frac{f(\theta)+r}{2r}\right)^2\frac{d\theta}{2\pi},
\qquad x=\frac{nQr^2}{d}.
$$

**Proposition.** Along a sequence of complete rulers with $Q=4$ and $x\downarrow0$,
$$
\frac{\mathcal M_S}{dr^2}-B(a,r)
=\left(\frac{8\sqrt2}{15\pi\,4^{1/5}}+o(1)\right)x^{1/5}.
$$
Consequently no uniform one-design approximation by $B(a,r)$ can have remainder $o(x^{1/5})$. This obstruction concerns the continuous benchmark. It gives no lower bound on the difference between two designs.

**Proof.** For integers $\ell\ge2$, take $d=\ell^2+1$, $n=1$, $a=-1/2$, $r=d^{-2}$ and
$$
S=\{0,\ldots,\ell-1\}\cup\{\ell,2\ell,\ldots,\ell^2\}.
$$
Every positive lag $h\le\ell^2$ equals $j\ell-(j\ell-h)$ with $j=\lceil h/\ell\rceil$ and $0\le j\ell-h<\ell$. Thus $S$ is complete, $k=|S|=2\ell$, $k^2\le4d$ and $x=4d^{-5}$.

The center $T_0$ has smallest eigenvalue $1-\cos(\pi/(d+1))\ge2/(d+1)^2\ge4r/3$ for $d\ge5$. Let $P_j$ be the real periodic Fourier projections, grouping conjugate frequencies. These are mutually orthogonal Toeplitz projections of ranks $b_j\le2$ summing to the identity. For independent fair signs $\sigma_j$, the prior $T_\sigma=T_0+r\sum_j\sigma_j P_j$ lies in the operator ball and satisfies $T_\sigma\succeq T_0/4$. This uses the finite path eigenvalue even at the zero frequency of the periodic symbol.

Write $\tau_j=\operatorname{tr}((T_0)_S^{-1}(P_j)_S)$. Conditional on the other signs, whitening by the negative-sign covariance $C_-$ gives the increment $V=2rC_-^{-1/2}(P_j)_SC_-^{-1/2}\succeq0$, with $\operatorname{tr}V\le8r\tau_j$. Hence the positive-to-negative Gaussian relative entropy is at most $(\operatorname{tr}V)^2/4\le16r^2\tau_j^2$. By Pinsker and mixing, the total variation distance between the two conditional data laws given $\sigma_j=\pm1$ is at most $2\sqrt2\,r\tau_j$. The mixed distance equals $\mathbb E|m_j|$ for the posterior mean $m_j=\mathbb E[\sigma_j\mid Y]$.

On each consecutive run of length $m$, the inverse of the center has diagonal $2i(m+1-i)/(m+1)$, $1\le i\le m$, by second differences. Its trace is $m(m+2)/3\le m^2$. Thus $\sum_j\tau_j=\operatorname{tr}((T_0)_S^{-1})\le k^2$. The posterior mean risk, Fourier orthogonality and the constant estimator $T_0$ give
$$
1-\frac{4\sqrt2\,rk^2}{d}
\le 1-\frac1d\sum_j b_j\mathbb E m_j^2
\le\frac{\mathcal M_S}{dr^2}\le1.
$$
In particular the normalized risk is $1-O(d^{-2})$.

For $B$, set $t=d\theta$ on $[0,\pi]$. The deficit integrand vanishes for $t\ge\pi/\sqrt2$ since $1-\cos\theta\ge2\theta^2/\pi^2$. Dominated convergence yields
$$
d(1-B)\longrightarrow
\frac1\pi\int_0^{\sqrt2}\left[1-\frac{(1+t^2/2)^2}{4}\right]\,dt
=\frac{8\sqrt2}{15\pi}.
$$
Combining the last two displays proves the claim.

**Growing budgets.** Add arbitrary unused marks until $k=\lfloor\sqrt{d\log d}\rfloor$ and use the actual budget $Q=k^2/d\sim\log d$. The same bound on the risk deficit is $O((\log d)/d^2)=o(d^{-1})$. Since $x=Qd^{-5}$, the error divided by $x^\alpha$ diverges for every fixed $\alpha>1/5$. This variant rules out any larger uniform power even when $Q\to\infty$.
