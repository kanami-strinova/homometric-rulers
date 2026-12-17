"""Linear sweep per dyadic budget for the v10 weighted comparison.
Rational inputs. Operation counts exclude bit costs and building m.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import groupby, product
from random import Random


def grid(d):
    yield 0
    t = 1
    while t < 4*d*d:
        yield t
        t *= 2
    yield t


def sweep(m, H, n, r2, lam, audit=None):
    """Return (J, zeroed subset of J, T, optimal discrete value).
    The optional callback audits every cap, for small tests only.
    """
    d = len(m)
    H, r2, lam = map(F, (H, r2, lam))
    if d < 1 or H < 1 or n < 1 or not 0 < r2 <= 1 or lam <= 0:
        raise ValueError("Require d, n, H >= 1, 0 < r^2 <= 1, lambda > 0.")
    if any(not isinstance(a, int) or not 1 <= a <= d for a in m):
        raise ValueError("Counts must be integers in [1,d].")
    beta, quad = H**3, r2*lam**2
    order = sorted(range(d), key=lambda h: (m[h], h))
    counts = Counter()
    b, price, v, event = [], [], [], []
    for h in order:
        power = 1 << (m[h].bit_length()-1)
        e = min(F(1), power/H)**2
        cell = (h//H, power)
        counts[cell] += 1
        b.append(power)
        event.append(e*counts[cell])
        price.append(beta*e/n)
        v.append(F(1, m[h]))
    times = sorted(range(d), key=event.__getitem__)
    total = sum(v)
    best = (beta+lam*total+quad*total**2, 0, F(0), -1)
    for T in grid(d):
        free = [b[i]*event[i] <= T for i in range(d)]
        active = [False]*d
        k, S, cost = d-1, total, F(0)
        for cap, batch in groupby(times, key=event.__getitem__):
            for i in batch:
                active[i] = True
                if free[i] or i <= k:
                    S -= v[i]
                    if not free[i]:
                        cost += price[i]
            # The virtual marginal increases with both rank and cap.
            while k >= 0 and price[k] >= v[k]*(lam+quad*(2*S+v[k])):
                if active[k] and not free[k]:
                    S += v[k]
                    cost -= price[k]
                k -= 1
            value = beta*(1+cap+r2*T)+cost+lam*S+quad*S*S
            if audit is not None:
                audit(T, cap, value)
            best = min(best, (value, T, cap, k))
    value, T, cap, k = best
    zero = frozenset(order[i] for i in range(d)
                     if event[i] <= cap and b[i]*event[i] <= T)
    J = zero | frozenset(order[i] for i in range(k+1) if event[i] <= cap)
    return J, zero, T, value


def groups(m, H, J):
    out = {}
    for h in J:
        b = 1
        while 2*b <= m[h]:
            b *= 2
        out.setdefault((int(h/F(H)), b), []).append(h)
    return out


def evaluate(m, H, n, r2, lam, J, W):
    """Independent normalised objective for weights W[h] on J."""
    H, r2, lam = map(F, (H, r2, lam))
    delta = bias = var = F(0)
    for (_, b), lags in groups(m, H, J).items():
        e = min(F(1), b/H)**2
        delta = max(delta, e*len(lags))
        bias = max(bias, b*e*sum((1-F(W[h]))**2 for h in lags))
        var += e*sum(F(W[h])**2 for h in lags)
    a = lam*sum(F(1, m[h]) for h in range(len(m)) if h not in J)
    return H**3*(1+delta+r2*bias+var/n)+a+r2*a*a


def exact_subsets(m, H, n, r2, lam):
    """Brute force all subsets at all budgets with separate cap costs."""
    d = len(m)
    base = {}
    for mask in range(1 << d):
        J = {h for h in range(d) if (mask >> h) & 1}
        cells = [(len(I), b, min(F(1), b/H)**2)
                 for (_, b), I in groups(m, H, J).items()]
        delta = max((e*k for k,b,e in cells), default=F(0))
        a = lam*sum(F(1, m[h]) for h in range(d) if h not in J)
        for T in grid(d):
            paid = sum(e*max(0, k-T//(e*b)) for k,b,e in cells)
            val = H**3*(1+r2*T+F(paid)/n)+a+r2*a*a
            key = (T, delta)
            base[key] = min(val, base.get(key, val))
    return base


def check():
    rng = Random(20261217)
    cases = [([1]*7,F(1),1,F(1),F(1)), ([2]*8,F(4),8,F(1,4),F(2)),
             ([6,3,2,2,4,1,1,1],F(5,2),2,F(2,3),F(7))]
    for d in range(2,10):
        for _ in range(10):
            cases.append(([rng.randint(1,d) for _ in range(d)],
                          F(rng.randint(2,15),2), rng.randint(1,14),
                          F(1,rng.randint(1,16)),F(rng.randint(1,99),7)))
    caps = subsets = soft = 0
    for m, H, n, r2, lam in cases:
        d = len(m)
        base = exact_subsets(m, H, n, r2, lam)
        subsets += (1 << d)*len(list(grid(d)))

        def audit(T, cap, cost):
            nonlocal caps
            caps += 1
            assert cost == H**3*cap+min(a for (t,x),a in base.items()
                                         if t == T and x <= cap)

        J, zero, T, value = sweep(m, H, n, r2, lam, audit)
        assert value == min(val+H**3*cap for (_,cap),val in base.items()), (m,H,n,r2,lam)
        got = evaluate(m,H,n,r2,lam,J,{h:int(h not in zero) for h in J})
        assert got <= value
        if d <= 5:
            for a in product([None,0,F(1,2),1],repeat=d):
                U = [h for h in range(d) if a[h] is not None]
                assert value <= 4*evaluate(m,H,n,r2,lam,U,a)
                soft += 1
    print("Instances, subset-budget pairs, cap checks, soft-grid checks:",
          len(cases), subsets, caps, soft)


if __name__ == "__main__":
    check()
