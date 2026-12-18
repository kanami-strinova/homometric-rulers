"""Finite-dimensional algebra checks for one-sided.md and windows.md. Python + NumPy."""
from math import comb, erf, pi, exp, sqrt
from itertools import combinations
import numpy as np
from numpy.polynomial.hermite_e import hermevander, hermegauss

rng = np.random.default_rng(151217)


def conditional_moments(a, n):
    # Unnormalised moments over [-a,a] followed by normalisation
    q = erf(a / sqrt(2))
    m = [q, 0.]
    phi = exp(-a*a/2) / sqrt(2*pi)
    for k in range(2, n+1):
        m.append((k-1)*m[k-2]-2*a**(k-1)*phi if k % 2 == 0 else 0.)
    return q, np.array(m)/q


def test_univariate():
    # Entire quadratic form including constants. Projection onto any real target
    # is covered by subtracting that target in the constant coefficient.
    order = 6
    basis = [(a, b) for b in range(order+1) for a in range(order+1-b)]
    g, w = hermegauss(order+2)
    w /= sqrt(2*pi)
    u, e = np.meshgrid(g, g)
    w2 = np.outer(w, w).ravel()
    u, e = u.ravel(), e.ravel()
    count, max_eval, max_frac, max_bias = 0, 0., 0., 0.
    for cut, theta, sigma in [(1., .38, .55), (1.8, .38, .35), (2.8, .22, .5), (4.5, .16, .4)]:
        q, m = conditional_moments(cut, 2*order)
        assert 3*theta**2 + 8*(cut*theta*sigma)**2 <= 1
        # u^a He_b(v), f shifted by m0 gives u^a m0^b
        nu = np.array([sum(comb(b,j)*(-1)**(j//2)*m[a+b-j]*m[j]
                           for j in range(0,b+1,2)) for a,b in basis])
        for x in np.linspace(-1, 1, 25):
            c = theta*x
            v = c*u + sqrt(1-c*c)*e
            H = hermevander(v, order)
            B = np.column_stack([u**a*H[:, b] for a,b in basis])
            true_gram = B.T @ (w2[:, None]*B)
            L = np.linalg.cholesky(true_gram)
            Y = x + sigma*g
            T = hermevander(Y/sigma, order)
            R = np.column_stack([(theta*sigma)**b*T[:,b] for a,b in basis])*nu
            U = np.linalg.solve(L, R.T)
            lam = np.linalg.eigvalsh((U*w)@U.T)[-1]
            assert lam <= q**-2 + 2e-8 and abs(R[:,0]-1).max() < 1e-12
            bias = np.linalg.norm(np.linalg.solve(L, w@R-w2@B))
            assert bias <= sqrt(q**-2-1)+2e-8
            count += 1
            max_eval, max_frac, max_bias = max(max_eval, lam), max(max_frac, lam*q*q), max(max_bias, bias)
    print('scalar: cases, functions, max ratio, max ratio/bound, max normalized bias',
          count, len(basis), max_eval, max_frac, max_bias)


def basis_for(S,d):
    L = np.abs(np.subtract.outer(S,S))
    c = np.bincount(L.ravel(), minlength=d)
    assert c.min() > 0
    return (L[None] == np.arange(d)[:, None, None])/np.sqrt(c[:, None, None]),c


def peel(S, indices, c, t, d):
    # More layers than required, to check orientation when the two ends lie
    # in different layers. Row costs always use the original counts.
    I = np.array(indices,dtype=int)
    while len(I):
        D = np.abs(np.subtract.outer(S[I], S[I]))
        w = ((D<=d-t)*np.where(D==0,1./c[D],2./c[D])).sum(axis=1)
        low = w <= np.quantile(w,.45)
        yield I[low], I.copy()
        I = I[~low]


def design(S,V,c,d,t,m):
    rect = []
    diag = np.zeros(d)
    for window in [S <= d-t, S >= t-1]:
        for rows,cols in peel(S,np.flatnonzero(window),c,t,d):
            M = V[:,rows[:,None],cols]
            G = (rng.normal(size=(len(cols),m))+1j*rng.normal(size=(len(cols),m)))/sqrt(2*m)
            rect.append((M@G).reshape(d,-1))
            diag += (M**2).sum(axis=(1,2))
    return np.vstack([a.T for a in rect]),diag


def test_windows():
    cases,steps,partial = 0,0,0
    largest = 0
    for d in [18,23,31,36,47]:
        for rep in range(14):
            while True:
                S = np.flatnonzero(rng.random(d)<.75)
                if len(S)>0 and len(np.unique(np.abs(np.subtract.outer(S,S)))) == d:
                    break
            V,c = basis_for(S,d)
            for t in [0,1,2]:
                k = 2 if d<=32 else 3
                s = t*2**k
                if 2*s>=d: continue
                h = np.arange(d)
                x = rng.normal(size=d)
                chi = np.clip((d-h-s)/s,0,1) if s else np.ones(d)
                assert not np.any((h>d-s)&(chi>0))
                z = np.zeros(d)
                for i in range(k):
                    a = t*2**i
                    P = h<=d-a
                    P1 = h<=d-2*a
                    A,diag = design(S,V,c,d,a,20)
                    assert (diag[P1]>.499999).all() and diag.max()<2.000001
                    assert (diag[~P]==0).all()
                    partial += np.count_nonzero((diag>0)&(diag<.499999))
                    R = np.zeros((d,A.shape[0]), dtype=complex)
                    R[P1] = np.linalg.pinv(A[:, P1])
                    H = (R@A)*(P&~P1)[None,:]
                    next_z = R@(A@x)-H@z
                    error = np.linalg.norm(next_z-x*P1+H@(z-x*P))
                    assert error<2e-11
                    largest = max(largest,error)
                    z=next_z
                    steps+=1
                M = np.einsum('i,ijk->jk',chi*x,V)
                recovered = np.zeros_like(M)
                for rows,cols in peel(S,np.arange(len(S)),c,t,d):
                    N = np.zeros_like(M)
                    N[np.ix_(rows,cols)] = M[np.ix_(rows,cols)] * (2-np.isin(cols,rows).astype(int))
                    recovered += (N+N.T)/2
                assert np.linalg.norm(recovered-M) < 1e-12
                cases+=1
    assert partial>0
    print('windows: cases, steps, partially retained distances, max recurrence residual',
          cases,steps,partial,largest)


if __name__ == '__main__':
    test_univariate()
    test_windows()
