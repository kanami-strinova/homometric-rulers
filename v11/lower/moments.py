"""Exact finite checks for the 2q-th moment identity in budget-gap.md."""
from collections import defaultdict
from math import comb, factorial
from random import Random

def phase_moment(z, q):
    values = [1] + [0] * q
    for a in z:
        values = [
            sum(comb(l, j)**2 * values[l-j] * a**(2*j) for j in range(l+1))
            for l in range(q+1)
        ]
    return values[q]

def fourier_moment(z, q):
    freq = [16 * (2*q+1)**j for j in range(len(z))]
    poly = {0: 1}
    for _ in range(q):
        out = defaultdict(int)
        for k,c in poly.items():
            for f,a in zip(freq,z):
                out[k+f] += c*a
        poly = out
    return sum(v*v for v in poly.values())

rng = Random(20261217)
count = [0, 0, 0]
for q in range(1,7):
    K = 3*q
    for z in ([1]*K, [0]*K, list(range(-q,2*q)), [10]*q+[0]*(2*q),
              [rng.randint(-10,10) for _ in range(K)]):
        m = fourier_moment(z, q)
        assert m == phase_moment(z,q)
        values = sorted(map(abs,z),reverse=True)
        top = sum(values[:q])
        tail = sum(k*k for k in values[q:])
        assert m * 12**q >= top**(2*q)
        if not tail:
            count[0] += 1
        elif values[q]**2 * 2*q > tail:
            count[1] += 1
            assert 2*top**2 > q*tail
        else:
            count[2] += 1
            assert m * 2**q >= factorial(q)*tail**q
print("2q-th moment identities, q=1,...,6:",sum(count),"passed")
print("zero / concentrated / spread tail checks:",count)
