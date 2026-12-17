"""Continuous weights, Section 2, (2D). Decimal illustration of a real-arithmetic
algorithm. Comparisons in finite precision are not certified for near ties.
H, r2 and lam are parameters; lam = log(4*d)/(n*r2) in the statistical model.
"""
from collections import defaultdict
from decimal import Decimal as D, localcontext
from itertools import groupby
from random import Random


def grid(d, eps):
    yield D(0)
    t = eps
    while t < d*d:
        yield t
        t *= 1+eps
    yield t


def solve(m, H, n, r2, lam, eps):
    H, r2, lam, eps = map(D, (H, r2, lam, eps))
    d = len(m)
    if not (d >= 2 and H >= 1 and n >= 1 and 0 < r2 <= 1 and lam > 0 and 0 < eps <= 1):
        raise ValueError("Invalid parameters")
    if any(type(a) != int or not 1 <= a <= d for a in m):
        raise ValueError("Invalid count")
    beta, quad = H**3, r2*lam**2
    cells = defaultdict(list)
    for h in sorted(range(d), key=lambda h: (m[h], h)):
        cells[h//H, 1 << (m[h].bit_length()-1)].append(h)
    total = sum(D(1)/a for a in m)

    def prices(T):
        items = []
        for cell, lags in cells.items():
            b = cell[1]
            e = min(D(1), b/H)**2
            u = (T/(b*e)).sqrt()
            last = D(0)
            for j, h in enumerate(lags, 1):
                now = beta*e*max(D(0), D(j).sqrt()-u)**2/n if T else beta*e*j/n
                v = D(1)/m[h]
                p = now-last if T else beta*e/n
                items.append((p*m[h], j, h, v, p, e*j))
                last = now
        return sorted(items)

    size = 1 << (d-1).bit_length()
    # At each node keep active mass, cost, index of last active item.
    empty = (D(0), D(0), -1)
    best = (beta+lam*total+quad*total**2, D(0), D(0), -1)
    for T in grid(d, eps):
        items = prices(T)
        tree = [empty]*(2*size)
        key = lambda i: items[i][5]
        for t, batch in groupby(sorted(range(d), key=key), key=key):
            for i in batch:
                k = i+size
                tree[k] = (items[i][3], items[i][4], i)
                while k > 1:
                    k //= 2
                    a, b, c = tree[2*k]
                    x, y, z = tree[2*k+1]
                    tree[k] = (a+x, b+y, max(c,z))
            s, money, end = total, D(0), -1
            k = 1
            while k < size:
                k *= 2
                mass, cost, idx = tree[k]
                if idx < 0:
                    k += 1
                elif items[idx][0] <= lam+2*quad*(s-mass):
                    s, money, end = s-mass, money+cost, idx
                    k += 1
            mass, cost, idx = tree[k]
            if idx >= 0 and cost <= mass*(lam+quad*(2*s-mass)):
                s, money, end = s-mass, money+cost, idx
            best = min(best, (beta*(1+t+r2*T)+money+lam*s+quad*s*s, T,t,end))
    value, T, t, end = best
    chosen = {row[2] for row in prices(T)[:end+1] if row[5] <= t}
    weights = {}
    for (_, b), lags in cells.items():
        sel = [h for h in lags if h in chosen]
        if sel:
            e = min(D(1), b/H)**2
            w = max(D(0), 1-(T/(b*e*len(sel))).sqrt())
            weights.update(dict.fromkeys(sel, w))
    return weights, value

def reference(m, H, n, r2, lam, selected, w=None):
    # Independent evaluation. If w is omitted, minimise over all weights
    # for this subset by checking the quadratic pieces in y = sqrt(B).
    groups = defaultdict(list)
    S = D(0)
    for h, a in enumerate(m):
        if h not in selected:
            S += D(1)/a
            continue
        b = 1
        while 2*b <= a:
            b *= 2
        groups[int(h/H), b].append(h)
    data = []
    delta = var = bias = D(0)
    for (_, b), lags in groups.items():
        e = min(D(1), b/H)**2
        delta = max(delta, e*len(lags))
        data.append(((b*e*len(lags)).sqrt(), D(b)))
        if w is not None:
            bias = max(bias, b*e*sum((1-w[h])**2 for h in lags))
            var += e*sum(w[h]**2 for h in lags)
    if w is None:
        best = D('Infinity')
        data.sort(reverse=True)
        top, bottom = D(0), n*r2
        for i in range(len(data)+1):
            if i:
                u, b = data[i-1]
                top += u/b
                bottom += 1/b
            y = top/bottom
            if i:
                y = min(y, data[i-1][0])
            if i < len(data):
                y = max(y, data[i][0])
            best = min(best, r2*y*y+sum((max(D(0),u-y)**2/b for u,b in data),D(0))/n)
    else:
        best = r2*bias+var/n
    return H**3*(1+delta+best)+lam*S+r2*(lam*S)**2


def check():
    rng = Random(20261217)
    cases = checks = partial = 0
    worst = D(1)
    for d in range(2, 10):
        for j in range(12):
            m = [rng.randint(1, d) for _ in range(d)] if j else [1]*d
            H = D(rng.randint(2, 10))/2
            n = rng.choice([1, 2, 4, 8])
            r2 = D(1)/rng.randint(1, 50)
            lam = D(rng.randint(1, 45))/10
            eps = D(1)/rng.choice([2,4,8])
            w, bound = solve(m, H, n, r2, lam, eps)
            partial += any(0 < x < 1 for x in w.values())
            got = reference(m,H,n,r2,lam,w,w)
            assert got <= bound + D('1e-45')
            optimum = min(reference(m,H,n,r2,lam,{h for h in range(d) if mask >> h & 1})
                          for mask in range(1 << d))
            ratio = got/optimum
            assert 1-D('1e-45') <= ratio <= 1+eps+min(D(1),r2*H**3/n)/(8*n)
            cases += 1
            checks += 1 << d
            worst = max(worst, ratio)
    assert partial
    print("Decimal precision 65; instances, subsets, cases with interior weights:",
          cases, checks, partial)
    print("Largest observed ratio to the enumerated objective optimum: %.9f" % worst)


if __name__ == "__main__":
    with localcontext() as ctx:
        ctx.prec = 65
        check()
