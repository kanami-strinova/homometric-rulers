"""Optimise (1A) with a finite dual grid as in (2E).
Rational arithmetic for rational inputs. Not intended for large denominators.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import accumulate, groupby, product
from random import Random


def mesh(low, high, q):
    yield F(0)
    while low < high:
        yield low
        low *= q
    yield low


def prices(lags, T, grid, c, f2):
    """Upper envelope of prefix sums of the dual terms (a lower bound)."""
    if not T:
        return [F(0)] + list(accumulate(f2[h] for h in lags)), []
    best = [F(0)]*(len(lags)+1)
    at = [0]*(len(lags)+1)
    for j, u in enumerate(grid):
        val = -u*T
        for k, h in enumerate(lags, 1):
            val += f2[h]*u*c[h]/(1+u*c[h])
            if val >= best[k]:
                best[k], at[k] = val, j
    return best, at


def solve(m, H, n, r2, lam, tau):
    H, r2, lam, tau = map(F, (H, r2, lam, tau))
    d = len(m)
    if not (d >= 2 and H >= 1 and n >= 1 and 0 < r2 <= 1 and lam > 0 and 0 < tau <= 1):
        raise ValueError("Invalid parameters")
    if any(type(a) != int or not 1 <= a <= d for a in m):
        raise ValueError("Invalid count")
    beta, quad, q = H**3, r2*lam**2, 1+tau
    c = [a*(1 if h == 0 else 2) for h, a in enumerate(m)]
    v = [F(1,a) for a in m]
    f2 = [min(1,a/H)**2 for a in m]
    dual = list(mesh(tau/(2*d*d), d/tau, q))
    key = [(h//H, 1 << (m[h].bit_length()-1)) for h in range(d)]
    order = sorted(range(1,d), key=lambda h:(m[h],h))

    def cells(z):
        part = defaultdict(list)
        if z:
            part[key[0]].append(0)
        for h in order:
            part[key[h]].append(h)
        return part

    def data(z, T):
        base, cap, rows = F(0), F(0), []
        for (_,b), group in cells(z).items():
            e = min(1, b/H)**2
            a, _ = prices(group,T,dual,c,f2)
            for j,h in enumerate(group,1):
                p = beta*(a[j]-a[j-1])/n
                if h == 0:
                    base, cap = p, e
                else:
                    rows.append((p/v[h], j, h, p, e*j))
        return base, cap, sorted(rows)

    best = None
    for z in (0,1):
        for T in mesh(tau, 2*d*d, q):
            money, t0, rows = data(z,T)
            thresholds = [max(t0, row[-1]) for row in rows]
            # A dummy index forces a visit at the initial cap, even if no
            # positive lags are active. Ties are inserted together.
            thresholds.append(t0)
            active = [False]*len(rows)
            S = sum(v[z:])
            k, nxt = len(rows)-1, len(rows)
            keycap = thresholds.__getitem__
            for t,batch in groupby(sorted(range(len(rows)+1),key=keycap),key=keycap):
                for i in batch:
                    if i == len(rows):
                        continue
                    active[i] = True
                    if i <= k:
                        S -= v[rows[i][2]]
                        money += rows[i][3]
                    else:
                        nxt = min(nxt,i)
                while k >= 0 and rows[k][0] > lam+2*quad*S:
                    if active[k]:
                        S += v[rows[k][2]]
                        money -= rows[k][3]
                        nxt = k
                    k -= 1
                end, cost = k, money+lam*S+quad*S*S
                if nxt < len(rows):
                    _,_,h,p,_ = rows[nxt]
                    extra = p-v[h]*(lam+quad*(2*S-v[h]))
                    if extra < 0:
                        end, cost = nxt, cost+extra
                ans = (beta*(1+t+r2*T)+cost, z, T, t, end)
                if best is None or ans < best:
                    best = ans
    lower_objective,z,T,t,end = best
    chosen = {row[2] for row in data(z,T)[2][:end+1] if row[-1] <= t}
    if z:
        chosen.add(0)
    w = {}
    for group in cells(z).values():
        sel = [h for h in group if h in chosen]
        if not sel:
            continue
        assert sel == group[:len(sel)]
        if not T:
            w.update(dict.fromkeys(sel,F(1)))
            continue
        _,at = prices(sel,T,dual,c,f2)
        u = (dual[at[-1]] + dual[min(at[-1]+1,len(dual)-1)])/2
        for h in sel:
            w[h] = u*c[h]/(1+u*c[h])
        assert sum(c[h]*f2[h]*(1-w[h])**2 for h in sel) <= T
    return w, lower_objective

def value(m,H,n,r2,lam,w):
    counts, bias = defaultdict(int), defaultdict(F)
    t, var, S = F(0), F(0), F(0)
    for h,a in enumerate(m):
        if h not in w:
            S += F(1,a)
            continue
        b = 1
        while 2*b <= a:
            b *= 2
        cell = (int(h/H), b)
        counts[cell] += 1
        t = max(t,counts[cell]*min(F(1),b/H)**2)
        f2 = min(F(1),a/H)**2
        var += f2*w[h]**2
        bias[cell] += f2*(a if not h else 2*a)*(1-w[h])**2
    return H**3*(1+t+r2*max(bias.values(),default=0)+var/n)+lam*S+r2*(lam*S)**2


def check():
    rng = Random(20261217)
    cases = comparisons = fractional = forced = 0
    for d in range(2,7):
        for j in range(6):
            m = [rng.randint(1,d) for _ in range(d)]
            H = F(rng.randint(2,12),2)
            n = rng.choice([1,2,5])
            r2 = F(1,rng.randint(1,40))
            lam = F(rng.randint(1,20),4)
            tau = F(1, rng.choice([3,5,7]))
            w, proxy = solve(m,H,n,r2,lam,tau)
            got = value(m,H,n,r2,lam,w)
            q = 1+tau
            scale = q*(1+q)**2/4
            assert got <= scale*proxy+H**3*q*q*tau*tau/(d*n)
            allowance = min(F(1),r2*H**3/n)/(5*n)
            factor = scale*(q+allowance)+q*q*tau*tau/(d*n)
            for choice in product([None,F(0),F(1,2),F(1)],repeat=d):
                other = {h:a for h,a in enumerate(choice) if a is not None}
                obj = value(m,H,n,r2,lam,other)
                assert proxy <= (q+allowance)*obj
                assert got <= factor*obj
                comparisons += 1
            cases += 1
            forced += 0 in w
            fractional += any(0 < a < 1 for a in w.values())
    assert fractional and 0 < forced < cases
    print("Exact rational instances, weight-grid comparisons, lag zero included, interior weights:",
          cases, comparisons, forced, fractional)


if __name__ == "__main__":
    check()
