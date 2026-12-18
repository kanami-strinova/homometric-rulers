"""Finite algebra checks for the path constructions. Only NumPy is needed.
The small codes have weaker parameters than the existence proof.
This checks the identities, not the asymptotic minimax statements.
"""
from fractions import Fraction as F
from math import comb, factorial
from itertools import product
import numpy as np

rng = np.random.default_rng(896514)


def clifford_and_labels():
    tests, pairs = 0, 0
    for m in (2, 4, 8):
        b = 2**(m-1)
        a = np.zeros((m, b, b), dtype=np.int64)
        for s in range(b):
            a[0, s, s] = 1
            for j in range(m-1):
                sg = 1 - 2*((s & ((1 << (j+1))-1)).bit_count() % 2)
                a[j+1, s ^ (1 << j), s] = sg
        h = np.array([[(-1)**((i & j).bit_count()) for i in range(m)] for j in range(m)])
        for i, j in product(range(m), repeat=2):
            z = 2*int(i == j)*np.eye(b, dtype=np.int64)
            assert np.array_equal(a[i]@a[j].T + a[j]@a[i].T, z)
            assert np.array_equal(a[i].T@a[j] + a[j].T@a[i], z)
            pairs += 1
        for _ in range(32):
            x, y, w = rng.integers(-3, 4, (3, b))
            u = rng.integers(-4, 5, m)
            X = h[:, :, None] * (a @ x)[None, :, :]
            Y = h[:, :, None] * (a @ y)[None, :, :]
            assert np.array_equal(np.einsum('vik,wik->vw', X, Y),
                                  m*int(x@y)*np.eye(m, dtype=np.int64))
            assert np.all(X @ X.transpose(0, 2, 1) == int(x@x)*np.eye(m, dtype=np.int64))
            coeffs = (h*u) @ (a.transpose(0, 2, 1)@w)
            assert np.all(np.sum(coeffs**2, axis=1) == int(u@u)*int(w@w))
            tests += 1
    print('Clifford exact pairs', pairs, 'matrix and characteristic function tests', tests)


def matched_cosets():
    m = 8
    z = np.array(list(product((-1, 1), repeat=m)), dtype=np.int64)
    signs = z.prod(axis=1)
    checked = 0
    for power in product((0, 1), repeat=m):
        diff = signs@(z**np.array(power)).prod(axis=1)
        assert diff == (0 if sum(power) < m else 2**m)
        checked += 1
    print('coset parity moments', checked)
    # Inner product of the matching likelihoods at unscaled sign vectors.
    # The formal variable u equals lambda^2/m.
    kmax = 20
    for samples in (1, 4, 12):
        coeff = [0]*(kmax+1)
        for h in range(m+1):
            # h pointwise negative products give (1-u)^(-p) (1+u)^(-q).
            p, q = samples*(m-h), samples*h
            for i in range(kmax+1):
                for j in range(kmax+1-i):
                    x = comb(p+i-1, i) if i else 1
                    y = comb(q+j-1, j) if j else 1
                    coeff[i+j] += comb(m, h)*(-1)**(h+j)*x*y
        assert coeff[:m] == [0]*m
        assert coeff[m] == (2*samples)**m
        assert min(coeff) >= 0
        point = F(1, 64*m)
        value = sum(F(c)*point**k for k, c in enumerate(coeff))
        exact = ((1-point)**(-samples)-(1+point)**(-samples))**m
        assert 0 < value <= exact
        assert exact - value < exact*F(1,10**20)
    print('matched Gaussian pair kernels exact through degree', kmax)


def hermite_checks():
    # Exact moments via Gaussian pairs and ordinary polynomial coefficients.
    def normal_moment(j):
        return 0 if j % 2 else factorial(j)//(2**(j//2)*factorial(j//2))
    def monomial(i, j, r):
        return sum(comb(j, 2*b)*r**(j-2*b)*(1-r*r)**b*
                   normal_moment(i+j-2*b)*normal_moment(2*b)
                   for b in range(j//2+1))
    def hermite(j):
        return {j-2*b: (-1)**b*factorial(j)//(2**b*factorial(b)*factorial(j-2*b))
                for b in range(j//2+1)}
    def squared(p):
        out = {}
        for i, x in p.items():
            for j, y in p.items():
                out[i+j] = out.get(i+j, 0) + x*y
        return out
    checked = 0
    for ell in range(1, 19):
        h = hermite(ell)
        fourth = sum(v*normal_moment(i) for i, v in squared(squared(h)).items())
        assert fourth <= 9**ell * factorial(ell)**2
        for r in (F(1,3), F(2,5), F(-3,4), F(1,100), F(0), F(1)):
            exact = sum(u*v*monomial(i, j, r)
                        for i, u in h.items() for j, v in h.items())
            assert exact == factorial(ell)*r**ell
            assert monomial(2, 2, r)-r*r == 1+r*r
            checked += 1
    print('Hermite mixed moments', checked, 'fourth moment upper bounds', ell)


if __name__ == '__main__':
    clifford_and_labels()
    matched_cosets()
    hermite_checks()
