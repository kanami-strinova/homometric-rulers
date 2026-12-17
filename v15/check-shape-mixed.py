"""Finite mixed-center checks by evaluating two polynomials on an integer grid."""
from functools import cache
from itertools import permutations, product
from math import comb, prod
from random import Random


@cache
def partitions(n, cap):
    if n == 0:
        return ((),)
    return tuple((i,)+q for i in range(min(cap,n), 0, -1)
                 for q in partitions(n-i, i))


@cache
def dimension(lam):
    if not lam:
        return 1
    return sum(dimension(lam[:i] + ((x-1,) if x > 1 else ()) + lam[i+1:])
               for i, x in enumerate(lam) if i+1 == len(lam) or x > lam[i+1])


def transpose(lam):
    return tuple(sum(x >= j for x in lam) for j in range(1, (lam[0] if lam else 0)+1))


@cache
def multiplier(lam, m, width):
    mu = transpose(lam) if width else lam
    arms = tuple(x-i-1 for i, x in enumerate(mu) if x > i)
    legs = tuple(x-i-1 for i, x in enumerate(transpose(mu)) if x > i)
    d = prod(comb(a+m, m) for a in arms)
    num = (-1)**(sum(lam)+m*len(arms))*prod(comb(b, m) for b in legs)*dimension(lam)
    assert num % d == 0
    return num//d


def det(a):
    value = 0
    for p in permutations(range(len(a))):
        inversions = sum(x > y for i, x in enumerate(p) for y in p[i+1:])
        value += (-1)**inversions * prod(r[j] for r, j in zip(a, p))
    return value


def times(a, b):
    return [[sum(x*y for x,y in zip(r,c)) for c in zip(*b)] for r in a]


def schurs(a, shapes, kmax):
    # Complete symmetric functions via Newton, then Jacobi-Trudi.
    power = a
    traces = []
    h = [1]
    for i in range(1, kmax+1):
        traces.append(sum(r[j] for j,r in enumerate(power)))
        v = sum(x*y for x,y in zip(traces, h[::-1]))
        assert v % i == 0
        h.append(v//i)
        power = times(power, a)
    return {lam:det([[h[x-i+j] if x-i+j >= 0 else 0 for j in range(len(lam))]
                    for i,x in enumerate(lam)]) for layer in shapes for lam in layer}


def add(a,s,b):
    return [[x+s*y for x,y in zip(r,t)] for r,t in zip(a,b)]


def dot(a,b):
    return sum(x*y for r,t in zip(a,b) for x,y in zip(r,t))


def check(kmax=6):
    rng = Random(1729)
    points = pairs = coeffs = 0
    ks = range(kmax+1)
    for p,q in [(2,3),(3,2),(3,3)]:
        shapes = [[lam for lam in partitions(h,h) if len(lam) <= min(p,q)] for h in ks]
        for _ in range(2):
            W,Z,U,V,Y = [[[rng.randint(-2,2) for j in range(q)] for i in range(p)]
                         for _ in range(5)]
            for s,t in product(ks, repeat=2):
                w,z = add(W,s,U),add(Z,t,V)
                x = times(add(z,-1,w), list(zip(*Y)))
                values = schurs(x, shapes, kmax)
                a,b = dot(w,Y),dot(z,Y)
                for width,m in product((False, True),ks):
                    def retain(lam):
                        return ((lam[0] if lam else 0) if width else len(lam)) <= m
                    direct = [sum(dimension(lam)*values[lam] for lam in layer if retain(lam))
                              for layer in shapes]
                    diff = [sum(multiplier(lam,m,width)*values[lam] for lam in layer)
                            for layer in shapes]
                    for k in ks:
                        lhs = sum(comb(k,h)*a**(k-h)*direct[h] for h in range(k+1))
                        rhs = sum(comb(k,h)*b**(k-h)*diff[h] for h in range(k+1))
                        assert lhs == rhs, (p,q,s,t,m,width,k,lhs,rhs)
                        points += 1
                        if s == t == 0:
                            pairs += 1
                            coeffs += comb(k+2,2)
    print(f"polynomial pairs={pairs}, integer grid equalities={points}, "
          f"mixed scalar coefficients covered={coeffs}")


if __name__ == "__main__":
    check()

