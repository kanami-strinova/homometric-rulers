"""Numerical checks for the analytic identities and the count-table criterion.
Python 3 standard library. No Monte Carlo claim about minimax risks.
"""
from math import pi, sin, cos, log, exp, fsum, isclose
from cmath import exp as cexp
from random import Random


def F(n, x):
    if x == 0:
        return n
    return (sin(n*x/2)/sin(x/2))**2/n


def frequency_checks():
    alias = gram = partition = 0.0
    cases = 0
    for u in [3, 4, 5, 8, 11, 16, 31, 32]:
        h = 12*u + 1
        for k in range(17):
            x = 2*pi*k/17
            grid = [(x+2*pi*l)/h for l in range(h)]
            weights = [(2*F(8*u, t)-F(4*u, t))/h for t in grid]
            assert sum(map(abs, weights)) < 3.000001
            for b in (1, 2, 5, 11, 17):
                for s in (0, 1, 2*u, 4*u-1, 4*u):
                    mult = sum(a*cexp(1j*(h*b+s)*t) for a,t in zip(weights,grid))
                    alias = max(alias, abs(mult-cexp(1j*b*x)))
                    cases += 1
        columns = [[cos(2*pi*l*s/u) for s in range(-(u//2), (u+1)//2)]
                   for l in range(1,(u-1)//2+1)]
        for i, ci in enumerate(columns):
            for k, ck in enumerate(columns):
                gram = max(gram, abs(2*fsum(a*b for a,b in zip(ci,ck))/u-int(i==k)))
        for k in range(263):
            x = 2*pi*k/263
            v = fsum(F(u,x-2*pi*l/u) for l in range(u))/u
            partition = max(partition, abs(v-1))
    assert max(alias,gram,partition) < 1.e-9
    print('multiplier cases, max errors (interpolation, Gram, Fejer)',cases,alias,gram,partition)


def criterion(m,n,gamma=0.5):
    """Return g=G/d, numerical positive root of (6), and a partition check.
    No implicit constant in the risk inequality is estimated.
    """
    d = len(m)
    if not (n >= 1 and d >= 2 and all(0 < count <= d-h for h,count in enumerate(m))):
        raise ValueError("Need positive lag counts within the interval and n>=1")
    tau = [d*count/(d-h) for h,count in enumerate(m)]
    w = [min(1, log(4*d)/count) for count in m]
    omega = [(1 if h == 0 else 2)*(d-h) for h in range(d)]
    left = 1.0
    g = 0.0
    for h in sorted(range(d), key=omega.__getitem__, reverse=True):
        take = min(left,1/(n*m[h]))
        g += omega[h]*take/d
        left -= take
        if left <= 0: break
    def phi(y):
        return 1+fsum(wh*exp(-(y/(g*t))**gamma) for wh, t in zip(w,tau))/n
    lo, hi = 1., 1+d/n
    for _ in range(70):
        z = (lo+hi)*.5
        if phi(z)>z: lo=z
        else: hi=z
    z = (lo+hi)/2
    assert isclose(z, phi(z), rel_tol=1e-11)
    large = fsum(wh for wh,t in zip(w,tau) if t>z/g)/n
    med = sum(t<=z/g and count>2*z for t,count in zip(tau,m))/n
    assert large <= exp(1)*z+1e-10 and med <= z+1e-10
    return g,z,large,med


def table_checks():
    rng = Random(1728)
    cases=0
    for d in (16,31,64,137,243,512,1024):
        for p in (.10,.27,.7,1.):
            s = int(d**.5)+1
            S = set(range(s)) | set(range(0,d,s)) | {d-1}
            S |= {h for h in range(d) if rng.random()<p}
            bits = sum(1<<v for v in S)
            m = [(bits & (bits>>h)).bit_count() for h in range(d)]
            for n in (1,3,round(d**.625),d):
                criterion(m,n)
                cases+=1
    print('finite table and partition checks',cases)


if __name__ == '__main__':
    frequency_checks()
    table_checks()
