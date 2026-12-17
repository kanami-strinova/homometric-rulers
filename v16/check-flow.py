"""Exact Hermite arithmetic, heat-flow quadrature and parameter checks."""
from collections import defaultdict
from itertools import product
from math import factorial, log, prod, sqrt
from random import Random
import numpy as np
from scipy.special import roots_hermitenorm, logsumexp
from scipy.integrate import quad


def add(*terms):
    result = defaultdict(int)
    for c, f in terms:
        for x, v in f.items():
            result[x] += c * v
    return {k: v for k, v in result.items() if v}


def ladder(f, i, up=False):
    out = {}
    for x, v in f.items():
        if up or x[i]:
            k = list(x)
            k[i] += 1 if up else -1
            out[tuple(k)] = (1 if up else x[i]) * v
    return out


def norm2(f):
    return sum(v * v * prod(factorial(j) for j in x) for x, v in f.items())


def identity(f, p, n):
    index = lambda i, a: i * n + a
    d = [ladder(f, i) for i in range(p * n)]
    h = [[ladder(di, j) for j in range(p * n)] for di in d]
    aa = sum(map(norm2, d))
    dd = sum(sum(map(norm2, row)) for row in h)
    hh = cross = angular = 0
    for i, j in product(range(p), repeat=2):
        hh += norm2(add(*[(1, h[index(i, a)][index(j, a)]) for a in range(n)]))
        for a, b in product(range(n), repeat=2):
            cross += norm2(add((1, h[index(i, a)][index(j, b)]),
                               (-1, h[index(i, b)][index(j, a)])))
    for a, b in product(range(n), repeat=2):
        def e(a, b):
            return add(*[(1, ladder(d[index(i, b)], index(i, a), True))
                         for i in range(p)])
        angular += norm2(add((1, e(a, b)), (-1, e(b, a))))
    assert 2 * hh + cross + angular == 2 * ((n - 1) * aa + dd)
    return angular > 0, cross > 0


rng = Random(377313)
count = angular = crossed = 0
for p, n in product(range(1, 5), repeat=2):
    for degree in range(1, 11):
        f = defaultdict(int)
        for _ in range(18):
            powers = [0] * (p * n)
            for _ in range(rng.randint(1, degree)):
                powers[rng.randrange(p * n)] += 1
            f[tuple(powers)] += rng.randrange(-4, 5)
        a, c = identity(f, p, n)
        angular += a
        crossed += c
        count += 1
print("integer Hermite identity (7):", count, "angular nonzero:", angular,
      "swap nonzero:", crossed)


def quadrature(law, s, t, order=96):
    x, b, u, pr = (np.asarray(vec)[:, None, None] for vec in law)
    z, w = roots_hermitenorm(order)
    y = z[:, None]
    v = 1 + t * b
    log_ratios = np.log(pr) + np.sqrt(s) * x * y - s * x*x/2
    log_ratios = log_ratios - .5*np.log(v) + .5*(1-1/v)*z*z
    log_marg = logsumexp(log_ratios, axis=0)
    post = np.exp(log_ratios - log_marg)
    weights = (w[:, None] * w[None, :] / (2*np.pi)) * np.exp(log_marg)
    avg = lambda arr: np.sum(post * arr, axis=0)
    riskavg = lambda arr: np.sum(weights * arr)
    assert abs(np.sum(weights)-1) < 1e-12
    uu = u - avg(u)
    score = -z / v
    delta = score - avg(score)
    grad = avg(uu * delta)
    hess = avg(uu * (delta**2 - 1/v))
    logpp = avg(delta**2 - 1/v)
    return np.array([riskavg(avg(uu**2)), riskavg(grad**2), riskavg(hess**2),
                     riskavg(avg(uu*x)**2), riskavg(avg((b-avg(b))**2)*hess**2),
                     riskavg(grad**2*logpp), riskavg(avg(uu*b)*hess-avg(b)*grad**2)])


laws = [
    ([-.6,.6], [-.6,.6], [-.5,.5], [.5,.5]),
    ([-.6,.1,.5], [-.2,.15,.35], [1,0,-.2], [.1,.3,.6]),
    ([-.5,-.1,.2,.7], [.3,.02,-.19,-.54], [2,-1,.5,.2], [.2,.3,.2,.3]),
]
tests = 0
worst = 0.
step = 1.e-5
for law, s, t in product(laws, [.15,.6,1.1,1.7], [.01,.07,.12,.2,.245]):
    r, a, d, c, j, h, ex = quadrature(law,s,t)
    rs = (quadrature(law,s+step,t)[0]-quadrature(law,s-step,t)[0])/(2*step)
    rt, at = (quadrature(law,s,t+step)[:2]-quadrature(law,s,t-step)[:2])/(2*step)
    err = max(abs(rs+c),abs(rt+a/t),abs(ex-a/t),abs(t*at-d+a+2*h))
    worst = max(worst,err)
    assert d/2 <= t*at+2*a+4*t*t*j+1e-10
    assert a <= 2*t*sqrt(c*d)+1e-10
    tests += 1
print("OU identities:", tests, "max absolute residual %.3g" % worst)
assert worst < 1e-7


def moment_ratio(p):
    def term(k):
        integrand = lambda v: np.exp(-v*v/(2*p))/(np.cosh(v)**k)
        return quad(integrand,0,35,epsabs=2e-13)[0]
    return term(5) / term(3)


pp = [1, 16, 256, 4096, 65536]
ratios = [moment_ratio(p) for p in pp]
assert min(ratios) > .75 and ratios[-1] < .7501
print("two-point ratio as t tends to zero (s=n=1):",
      [(p, round(r*p/2, 3)) for p, r in zip(pp,ratios)])
# Check the deterministic budget algebra in sharp.md over continuous scales.
for i in range(40000):
    n = rng.randrange(1, 1+10**6)
    d = rng.randrange(2,10**24)
    radius = 10**rng.uniform(-4,0)
    h = sqrt((1+radius)/(rng.choice([1,0,rng.random()])+radius))
    beta = h**3
    q = d**rng.random()
    f = max(1., d*radius**2/n**3)
    ell = d/(n*radius**2)
    xi = q*radius**(8/3)/d**(2/3)
    if f > 1. and q/ell > beta:
        assert log(f) <= 3*log(xi/beta)+1e-10
    if n*radius**2 > 1:
        if f > sqrt(n):
            assert ell <= f**9 * (1+1e-10)
        if n**2/(f**3*h**2) < n*radius**2:
            assert ell <= 16*f**13 * (1+1e-10)
    assert d*radius**2/(n*(n**2/(f**3*h**2))) <= f**4*h**2*(1+1e-10)
print("budget and threshold comparisons:", i+1)
