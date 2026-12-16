"""Exact finite checks of the two end placements in Theorem 5.2.

The templates isolate the endpoint property. They do not test the
asymptotic size of the central blocks.
"""
from collections import Counter
from math import gcd, isqrt


def test(q, c, m, n):
    assert gcd(q,c) == 1 and m > c
    T = q*m
    V = set(range(q)) | {3*T+q+c*i for i in range(q)}
    v = max(V)
    assert len({x % T for x in V}) == len(V)
    assert all((x-y) % q or abs(x-y) >= T for x in V for y in V if x != y)
    A = (v+2*T)//T
    b = isqrt(n-1)+1
    g = A*T*b
    left = {i*q+j*A*T for i in range(T//q) for j in range(b)}
    cnt = 0
    for length in (2, 5):
        steps = {T*i+g*j for i in range(A) for j in range(length)}
        right = {max(left)+v+1+s for s in steps}
        E = 10*length*g + 4*v
        far = {E-s for s in steps}
        assert max(right) == length*g+v+1-q
        assert {r-l for l in left for r in right} == set(range(v+1,v+1+length*g,q))
        for Vp in (V, {v-s for s in V}):
            def marks(U):
                S = {x+y for x in U for y in Vp}
                assert len(S)==len(U)*len(Vp)
                return S
            L, R, F = map(marks, (left,right,far))
            assert max(L)<min(R) and max(R)<min(F)
            small = Counter(y-x-1 for x in L for y in R)
            deficits = Counter(E+v-y+x for x in L for y in F)
            for t in range(length*g):
                assert min(small[t],deficits[t]) >= min(q,1+t//c)
            cnt += 2*length*g
    print("q",q,"c",c,"T",T,"counts tested",cnt)
    return cnt


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    print("Total end checks",sum(test(*t) for t in
        [(3,2,6,25),(5,4,8,19),(7,2,9,12),(4,3,5,18),(2,5,8,26)]))
