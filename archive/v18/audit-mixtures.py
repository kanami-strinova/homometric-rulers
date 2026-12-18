"""Independent deterministic checks of finite identities. Run with python -B."""
import math
import numpy as np

rng = np.random.default_rng(617210)

# The full squared column map is bounded by 1/U. The restricted one has
# minimum eigenvalue at least 1/(8U). Include both odd and even U.
mn, mx = math.inf, 0.0
for U in range(3, 84):
    ell = np.arange(1, (U-1)//2+1)
    s = np.arange(-U+1, U)
    F = ((1-np.abs(s)/U)[:, None]/U *
         np.cos(2*np.pi*s[:, None]*ell[None, :]/U))
    center = (s >= -(U//2)) & (s < (U+1)//2)
    mn = min(mn, U*np.linalg.eigvalsh(F[center].T@F[center])[0])
    mx = max(mx, U*np.linalg.eigvalsh(F.T@F)[-1])
assert mn >= 1/8 - 1e-12 and mx <= 1+1e-12
print(f"window gram, U=3..83: min-center*U {mn:.10f}, max-full*U {mx:.10f}")

def taper(j, B):
    return np.clip(2-np.abs(j)/B, 0, 1)

# Keep complex rows split, even at equal frequencies. Simulate the most
# stringent alias margin, including overlapping rows belonging to the exterior.
nchecks, opmax, resid, overlap = 0, 0.0, 0.0, 0
for U in range(3, 17):
    for gap in (1, U, 4*U, 17*U):
        H = 12*U+gap
        carriers = np.array([23,25,26,31])
        span = 8*H + 4*U
        d = 8*span
        C = 5*span-23*H
        B = (span+1)//2
        c = 5*span+span//2
        j = np.arange(c-2*B+1, c+2*B)
        base = ((1-j/d) * taper(j-c, B) *
                np.exp(1j*(j-C)*rng.uniform(-3, 3)) /
                np.sqrt(2*rng.integers(1, 701, j.size)))
        inside = np.array([((j-C-H*b >= 0) & (j-C-H*b <= 4*U))
                           for b in carriers])
        outside = ~inside.any(axis=0)
        rows = list(inside * base)
        for b in range(10, 45):
            x = base * outside * taper(j-C-H*b, 4*U)
            if np.any(x):
                rows.append(x)
        A = np.array(rows)
        counts = np.count_nonzero(A, axis=0)
        assert max(counts) <= 2
        overlap += int(np.sum(counts == 2))
        A /= (2*np.sum(abs(A)**2, axis=1))[:, None]**.5
        R = np.vstack([A.real, A.imag])
        G = R@R.T
        w, V = np.linalg.eigh(np.eye(len(R))-G)
        assert min(w) >= -1e-12
        opmax = max(opmax, 1-min(w))
        root = (V*np.sqrt(np.maximum(0, w)))@V.T
        resid = max(resid, float(np.linalg.norm(G + root@root.T - np.eye(len(R)), 2)))
        nchecks += 1
assert resid < 1e-12 and overlap
print(f"real contraction and noise completion: {nchecks} cases, {overlap} double rows,"
      f" max op^2 {opmax:.8f}, max error {resid:.2g}")

# Entropy shrinkage includes the k=1 case. Use logarithms before exponentiation.
tested = 0
for i in (16,17,20,50,99,333,1000,10**4,10**5,10**7,10**10):
    for sig in np.geomspace(16/i, 1, 101):
        x = i*sig
        B = sig*math.sqrt(math.log(math.e+x))
        k = math.ceil(1/B)
        m = i//k
        a = 1/(k*sig)**2
        M = min(m, max(4, math.ceil(math.exp(a))))
        assert m >= 4 and m >= x/4-1e-8
        assert 0.25-1e-10 <= a <= math.log(math.e+x)+1e-9
        assert .25 <= math.log(M)/a <= 6
        tested += 1
print(f"alphabet and cap checks: {tested}")
