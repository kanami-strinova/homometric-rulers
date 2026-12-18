"""Finite checks of identities in the three transfer notes. Requires NumPy."""
from itertools import permutations, product
from math import factorial
import numpy as np

rng = np.random.default_rng(12172026)


def gram_check(p, j, n):
    # Orthonormal basis of Sym^j(Sym^2(R^p)) using orbit indicators.
    keys = {}
    labels = []
    for tup in product(range(p), repeat=2*j):
        key = tuple(sorted(tuple(sorted(tup[i:i+2])) for i in range(0, 2*j, 2)))
        labels.append(keys.setdefault(key, len(keys)))
    basis = np.eye(len(keys))[labels]
    basis /= np.linalg.norm(basis, axis=0)
    orig = basis.reshape([p]*(2*j)+[-1])
    # All matchings, counting their multiplicities by permutations.
    exact = np.zeros_like(orig)
    for perm in permutations(range(2*j)):
        connected = list(range(j))
        for i in range(j):
            a = connected[perm[2*i]//2]
            b = connected[perm[2*i+1]//2]
            connected = [a if h == b else h for h in connected]
        exact += n ** len(set(connected)) * orig.transpose((*perm, 2*j))
    exact /= 2**j * factorial(j)
    transformed = orig
    for i in range(0, 2*j, 2):
        transformed = n*transformed + sum(transformed.swapaxes(h, i) for h in range(i))
    ga, gb = (basis.T @ v.reshape(basis.shape) for v in (exact, transformed))
    assert np.allclose(ga, gb, atol=1.e-9)
    assert np.linalg.eigvalsh(ga).min() >= (n-p+1)**j - 1.e-8


def ball_check(p):
    def draw(real):
        z = rng.normal(size=(p,p))
        if not real:
            z = z+1j*rng.normal(size=(p,p))
        z += z.T.copy()
        return z * rng.uniform(.2, .95) / np.linalg.norm(z, ord=2)
    x, w = draw(True), draw(False)
    i = np.eye(p)
    r, v = np.linalg.eigh(i-x@x)
    d = (v*np.sqrt(r)) @ v.T
    phi = x + d @ w @ np.linalg.solve(i+x@w,d)
    inv = -x + d @ phi @ np.linalg.solve(i-x@phi,d)
    a = d @ np.linalg.inv(i+w@x)
    assert np.allclose(w, inv)
    assert np.allclose(i-phi@phi.conj().T, a@(i-w@w.conj().T)@a.conj().T)
    assert np.allclose(i-x@phi, d @ np.linalg.solve(i+x@w,d))
    rows, cols = np.triu_indices(p)
    basis = np.eye(p*p).reshape(p,p,p,p)[rows,cols]
    basis = (basis+basis.swapaxes(1,2))/(1.+(rows==cols))[:,None,None]
    jac = (a@basis@a.T)[:,rows,cols]
    assert np.allclose(np.linalg.det(jac), np.linalg.det(a)**(p+1))


def split_check(p):
    # Verify the expectation identity for all vertex subsets, without assuming
    # that the retained set is complete. Test a generic low-frequency matrix.
    a = np.arange(p)
    d = rng.normal(size=(p,2))
    low = d@d.T
    t = rng.normal(size=p)[np.abs(a[:,None]-a[None,:])]
    s = rng.uniform(.2,.8)
    g = np.trace(t@(np.eye(p)+low)@t@(np.eye(p)+low))
    total = 0.
    for mask in product([0,1], repeat=p):
        e = np.asarray(mask)
        mat = np.outer(e,e)/s**2
        np.fill_diagonal(mat,e/s)
        z = (mat*t*t).sum()+2*np.diag(t@low@t)@e/s+np.trace(t@low@t@low)
        total += z*s**sum(mask)*(1.-s)**(p-sum(mask))
    assert np.isclose(g,total,rtol=1.e-10)


for p in (1,2,3):
    for j in (1,2,3):
        for n in (p,p+4):
            gram_check(p,j,n)
print("Gram compression identity and lower eigenvalue bound: 18 cases passed")
for p in range(1,13):
    for _ in range(20):
        ball_check(p)
print("Matrix-ball inverse, two factor identities and Jacobian: 240 cases passed")
for p in range(1,10):
    for _ in range(10):
        split_check(p)
print("Weighted subset expectation: 90 cases passed, all subsets through size 9")
print("Finite algebra checks only. No minimax risks were computed.")
