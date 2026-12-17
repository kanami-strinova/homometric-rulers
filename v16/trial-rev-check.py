"""Finite numerical cross-check of trial-rev (7), (8) and the dual in (18).
No statistical or asymptotic assertion is tested by this script.
"""
import numpy as np
from scipy.optimize import minimize, linprog

rng = np.random.default_rng(271828)
max_gap = max_lp_gap = 0.
for case in range(40):
    p = int(rng.integers(4, 9))
    # All rows high in this algebra-only check. Include loops in half the cases.
    pairs = np.array([(i, j) for i in range(p) for j in range(i + case % 2, p)])
    h = np.diff(pairs, axis=1)[:, 0]
    counts = np.bincount(h, minlength=p) + rng.integers(1, 4, size=p)
    m = counts[h].astype(float)
    inc = np.array([np.any(pairs == i, axis=1) for i in range(p)], dtype=float)
    v = rng.uniform(.03, 2., size=p)[h]
    budget = .22 * float(np.mean(inc @ (1. / m)))
    def primal(a):
        return np.sum(v * (1. - a) ** 2 / m)
    def dual_neg(t):
        z = t @ inc
        return budget * t.sum() - np.sum(v * z / (v + z) / m)
    def layers(cap):
        total = 0.
        lo = 0.
        for hi in np.unique(v):
            total += (hi - lo) * np.maximum(inc @ ((v >= hi) / m) - cap, 0.).sum()
            lo = hi
        return total
    ans = minimize(primal, np.full(len(m), .1), method="SLSQP",
                   bounds=[(0., 1.)] * len(m), options={"ftol": 1e-12, "maxiter": 300},
                   constraints={"type":"ineq", "fun":lambda a:budget - inc @ (a**2 / m)})
    dual = minimize(dual_neg, np.full(p, .2), method="L-BFGS-B",
                    bounds=[(0., None)] * p, options={"ftol":1e-15,"gtol":1e-10})
    gap = abs(ans.fun + dual.fun)
    assert gap < 1e-7, (case, ans.message, dual.message, gap)
    max_gap = max(gap, max_gap)
    assert layers(4 * budget) / 4 - 1e-7 <= ans.fun <= layers(budget) + 1e-7
    rho = np.bincount(h, weights=(1. - ans.x)**2 / m, minlength=p)
    loss = np.maximum(0., rho - rng.uniform(.01, .1, size=p))
    cap = .75
    total = rng.uniform(.1,.5)
    lp = linprog(-loss, A_ub=np.array([1. / counts]), b_ub=[total], bounds=(0., cap))
    lpdual = min(total*z + cap*np.maximum(loss-z/counts, 0).sum()
                 for z in np.r_[0., loss*counts])
    max_lp_gap = max(max_lp_gap, abs(lp.fun + lpdual))
    assert lp.success and max_lp_gap < 1e-8
print(f"40 checks passed, max (7) gap {max_gap:.3g}, max LP gap {max_lp_gap:.3g}")
