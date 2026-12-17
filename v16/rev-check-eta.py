"""Finite matrix identities for rev-eta.md, not a risk theorem."""
import os
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
from collections import Counter, defaultdict
from math import sqrt, ceil, exp
import numpy as np

rng = np.random.default_rng(20261217)
maxima = Counter()
counts = Counter()

def norm(T):
    return np.linalg.norm(T, ord=2)

def record(k, v):
    assert np.isfinite(v)
    maxima[k] = max(maxima[k], float(v))

def make_ruler(d, j):
    if j == 0:
        return np.arange(d)
    k = ceil(sqrt(d))
    a = set(range(k)) | set(range(0, d, k)) | {d - 1}
    a |= set(np.where(rng.random(d) < (0.2 if j == 1 else 0.65))[0])
    return np.array(sorted(a), dtype=int)

def verify(d, S, a, r, n):
    counts["models"] += 1
    p = len(S)
    H = sqrt((1+r)/(1-2*abs(a)+r))
    M = ceil(H)
    theta = 1/(16*H**1.5)
    sd = np.abs(S[:, None]-S)
    fd = np.abs(np.arange(d)[:, None]-np.arange(d))
    c = np.bincount(sd.ravel(), minlength=d)
    assert np.all(c > 0)
    m = c.astype(float).copy()
    m[1:] /= 2
    sgn = np.ones(p) if a <= 0 else (-1.0)**S
    T = np.eye(d)+a*(fd==1)
    C = T[np.ix_(S,S)]+r*np.eye(p)/2
    W = np.linalg.inv(C)*sgn[:,None]*sgn
    w, v = np.linalg.eigh(W)
    W2 = (v * np.sqrt(w)) @ v.T
    kappa = 1/(3*sqrt(2))
    assert W.min() > -1e-9
    assert (W-sqrt(2)*H*np.exp(-kappa*sd/H)).max() < 1e-9
    assert W.sum(axis=1).max() <= 2*H**2 + 1e-9

    bins = defaultdict(list)
    for h in range(d):
        bins[min(h % M, -h % M)].append(h)
    assert len(bins) <= min(M, d)
    assert all(len(J)<=2+2*d/M for J in bins.values())
    E = np.zeros_like(T)
    total = 0
    for Jlist in bins.values():
        J = np.array(Jlist)
        counts["groups"] += 1
        if H > d:
            counts["H_gt_d"] += 1
        g = rng.normal(size=d)
        g *= r/norm(g[fd])
        delta = np.zeros(d)
        delta[J] = g[J]
        E0 = delta[fd]
        E += E0
        total += np.sum(E0**2)
        assert norm(E0) <= 2*r+1e-10
        assert np.linalg.norm(delta)<=r+1e-10
        x = delta[J]*np.sqrt(c[J])
        if a > 0:
            x *= (-1.0)**J
        V = (sd == J[:,None,None])/np.sqrt(c[J,None,None])
        assert np.allclose((V.reshape(len(J),-1) @ V.reshape(len(J),-1).T),
                           np.eye(len(J)), atol=1e-10)
        cost = np.where(np.isin(sd, J),1/m[sd],0).sum(axis=1)
        assert cost.sum() <= 2*len(J)+1e-8
        hb = cost>n/H if H<=d else np.zeros(p,dtype=bool)
        if hb.any():
            counts["high"] += 1
        if hb.any() and (~hb).any():
            counts["mixed"] += 1
        k = int(hb.sum())
        assert k <= 8*d/n + 1e-8
        A = V * (~hb[None,:,None]) * (1.0+hb[None,None,:])
        B = V * hb[None,:,None] * hb[None,None,:]
        assert np.allclose((A+A.transpose(0,2,1))/2+B, V)
        A0 = H**(-1.5)*(W2 @ A @ W2)
        B0 = H**(-1.5)*(W2 @ B @ W2)
        for key,D in (("low",A0),("high",B0)):
            G = D.reshape(len(J),-1) @ D.reshape(len(J),-1).T
            L = np.abs(J[:,None]-J)
            ratio = np.sqrt(c[J,None]/c[None,J])
            bound = (16*(1+4/kappa)*np.exp(-kappa*L/(2*H))*
                     np.minimum(ratio,1/ratio))
            assert np.max(np.abs(G)-bound)<1e-9
            record("gram_"+key, np.linalg.eigvalsh(G)[-1])
        AA = np.einsum("k,kij->ij",x,A0)
        BB = np.einsum("k,kij->ij",x,B0)
        eS = E0[np.ix_(S,S)]*sgn[:,None]*sgn
        resid = (AA+AA.T)/2+BB-H**(-1.5)*W2@eS@W2
        record("identity_error", norm(resid))
        assert norm(resid)<1e-9
        assert norm(AA) <= 8*sqrt(H)*r+1e-8
        assert norm(BB) <= 4*sqrt(H)*r+1e-8
        bout=norm((A0 @ A0.transpose(0,2,1)).sum(axis=0))
        record("low_load_per_n", bout/n)
        if H<=d:
            assert bout <= 32*n+1e-8

        # Inject an extra threshold to test the high-weight branch even for H large.
        for threshold in [n/r**2, max(1, k/5)]:
            I = m[J]>threshold
            if k and I.any():
                counts["nonempty_large_m"] += 1
            R = (B[I] @ W @ B[I]).sum(axis=0)
            out = norm((B0[I] @ B0[I]).sum(axis=0))
            row_bound = (W@R).sum(axis=1).max()/H**3
            assert out <= row_bound+1e-8
            if k:
                record("high_load_scaled",out*threshold/k)
                assert row_bound <= 2*2*sqrt(2)*(1+2/(exp(kappa)-1))*k/threshold+1e-8

    record("product_ball_fraction", norm(theta*E)/r)
    assert norm(theta*E)<=r/4+1e-9
    record("orthogonality_error",abs(np.sum(E*E)-total))
    assert abs(np.sum(E*E)-total)<1e-8
    assert np.linalg.eigvalsh(T+0.75*r*np.eye(d)+theta*E)[0]>0

for d in [1, 2, 3, 6, 11, 17, 24, 33, 48, 63]:
    for j in range(3):
        S = make_ruler(d,j)
        for n in [1,3,7]:
            for a,r in [(0.,1.),(-.5,1.),(.5,.2),(.5,.01),(-.499,.05),
                        (-.5,1e-7),(.2,.1)]:
                verify(d,S,a,r,n)
print("counts", dict(counts))
print("maxima", dict(maxima))
