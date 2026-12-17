"""Deterministic checks for the posterior-copy and masking identities, not risk proofs."""
import os
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
from collections import Counter
import numpy as np

rng = np.random.default_rng(2026121717)
counts, maxima = Counter(), Counter()

def err(key, x, y):
    e = np.max(np.abs(np.asarray(x) - np.asarray(y)), initial=0.0)
    assert np.isfinite(e) and e < 1e-8, (key, e)
    maxima[key] = max(maxima[key], float(e))

def clip(A, bound):
    val, vec = np.linalg.eigh(A)
    return (vec * np.clip(val, -bound, bound)) @ vec.T

def op(A):
    return np.linalg.norm(A, 2)

def mat(z, basis):
    return np.einsum("a,aij->ij", z, basis)

def gram(basis):
    flat = basis.reshape(len(basis), -1)
    return flat @ flat.T

def gaussian_kl(A, B):
    R = np.linalg.solve(B, A)
    return 0.5*(np.trace(R) - len(A) - np.linalg.slogdet(R)[1])

def check_labels():
    # A finite alphabet handles all identities before any Gaussian bounds.
    counts["posterior_tables"] += 1
    d, k, c, p, q = 5, 4, 3, 6, 5
    X = rng.normal(size=(k,d))
    W = np.exp(rng.normal(size=d))
    prior = rng.dirichlet(np.ones(k))
    S = rng.dirichlet(np.ones(c), size=k)
    P = rng.dirichlet(np.ones(p), size=(k,c))
    Q = rng.dirichlet(np.ones(q), size=(k,c))
    f = rng.normal(size=(c,q,d))
    prior_p = prior[:,None,None] * S[:,:,None] * P
    post = prior_p/prior_p.sum(axis=0)
    Xbar = np.einsum("isp,id->spd", post, X)
    risk = np.einsum("isp,ispd,d->", prior_p,
                     (X[:,None,None,:] - Xbar[None,:,:,:])**2, W)
    comp = prior_p[:,None,:,:,None,None] * post[None,:,:,:,None,None]
    orig = comp * Q[:,None,:,None,:,None] * Q[None,:,:,None,None,:]
    ref = comp * Q[:,None,:,None,:,None] * Q[:,None,:,None,None,:]
    err("joint", orig.sum(), 1.0)
    Pab = orig.sum(axis=(0,1))
    err("antisym", Pab, Pab.swapaxes(-1,-2))
    dist = ((X[:,None,:]-X[None,:,:])**2) @ W
    err("posterior_risk", (dist * orig.sum(axis=(2,3,4,5))).sum(),2*risk)
    k1 = np.sum(orig * np.log(orig/ref))
    KL = (Q[None,:,:,:] * np.log(Q[None,:,:,:]/Q[:,None,:,:])).sum(axis=-1)
    k2 = np.einsum("ijs,ijs->",KL,orig.sum(axis=(3,4,5)))
    err("KL",k1,k2)
    b_risk = (((X[:,None,None,:]-f[None,:,:,:])**2 @ W) *
              orig.sum(axis=(1,3,4))).sum()
    assert b_risk + 1e-8 >= risk

def check_ruler(d):
    k = int(np.ceil(np.sqrt(d)))
    S = set(range(k)) | set(range(0,d,k)) | {d-1}
    S |= set(np.where(rng.random(d) < rng.uniform())[0])
    S = np.array(sorted(S))
    p = len(S)
    D = np.abs(S[:,None] - S[None,:])
    c = np.bincount(D.ravel(),minlength=d).astype(float)
    assert np.all(c>0)
    m = c.copy()
    m[1:] /= 2
    V = (D[None,:,:] == np.arange(d)[:,None,None])/np.sqrt(c[:,None,None])
    R = rng.random(p) < rng.choice([0,.35,.85,1])
    masks = np.triu(rng.integers(0,3,(p,p)))
    masks = masks + np.triu(masks,1).T
    high = V * R[:,None] * R[None,:]
    F, I, N = [high * (masks==j) for j in range(3)]
    counts["rulers"] += 1
    counts["three_nonempty"] += int(all(np.any(x) for x in (F,I,N)))
    # Test the two-way normalization in rev-info-forward-mask.
    J = I + N
    rho0 = np.diag(gram(J))
    J1 = np.where((rho0>.5)[:,None,None], high, J)
    F1 = high - J1
    rho1 = np.diag(gram(J1))
    assert np.all(rho1 <= 2*rho0 + 1e-10)
    active = np.any(F1, axis=(1,2))
    A = V * (~R[:,None]) * (1.0+R[None,:])
    T = (A + F1) / np.maximum(1-rho1[:,None,None], .5)
    T[~active] = 0.
    inner = T.reshape(d,-1) @ V.reshape(d,-1).T
    err("pilot_unbiased",inner,np.diag(active.astype(float)))
    assert np.linalg.eigvalsh(gram(T))[-1] <= 16 + 1e-9
    GA = gram(V*(~R[:,None])) + gram(F1) + np.diag(rho1)
    assert np.linalg.eigvalsh(GA)[0] >= .5-1e-9
    err("forward_gram",GA,np.diag(np.diag(GA)))
    # Weighted Gram inequality for arbitrary split masks after whitening.
    a, r = rng.choice([(-.5,.02),(-.5,.2),(-.3,.4),(0.,1.)])
    H = np.sqrt((1+r)/(1-2*abs(a)+r))
    W = np.linalg.inv((1+r/2)*np.eye(p)+a*(D==1))
    val, vec = np.linalg.eigh(W)
    W2 = (vec*np.sqrt(val)) @ vec.T
    modulus = int(np.ceil(H))
    J = np.arange(d)
    t = rng.integers(0, modulus//2+1)
    keep = np.minimum(J % modulus,-J%modulus)==t
    Vk = [H**(-1.5)*W2 @ B @ W2 for B in (F,I,N)]
    for B,Aw in zip((F,I,N),Vk):
        rho = np.diag(gram(B))
        K = keep & (rho>0)
        if K.any():
            Aiso = Aw[K] / np.sqrt(rho[K,None,None])
            bound = np.linalg.eigvalsh(gram(Aiso))[-1]
            assert bound < 1e3
            maxima["whitened_norm_sq"] = max(maxima["whitened_norm_sq"],float(bound))
    for basis in ((F,I,N),Vk):
        x, y = rng.normal(size=(2,d))
        x[~keep] = 0.
        y[~keep] = 0.
        e, j, s = [mat(x,b) for b in basis]
        delta = rng.normal(size=(p,p))
        delta = .5*(delta+delta.T)
        Z = e+delta
        radius = op(e+j+s-delta)
        radius = max(radius,op(e+j+s+delta),.1)
        fixed = clip(j+Z, radius)
        counts["projected"] += int(op(j+Z)>radius+1e-9)
        X1, X2 = e-Z, j+Z+s-fixed
        err("reverse_decomp",X1+X2+fixed,e+j+s)
        assert np.linalg.norm(X2) <= np.linalg.norm(s)+1e-9
        err("forward_decomp",(e+j+s-fixed)-(e-Z),X2)
        yj = mat(y,basis[1])
        fixed2 = clip(yj+Z,radius)
        assert np.linalg.norm(fixed2-fixed) <= np.linalg.norm(yj-j)+1e-9
        eps = .25/radius
        KL = gaussian_kl(np.eye(p)+eps*fixed,np.eye(p)+eps*fixed2)
        assert -1e-8 <= KL <= eps**2*np.linalg.norm(yj-j)**2 + 1e-8
        counts["clips_checked"] += 1

for _ in range(150):
    check_labels()
for d in [1,3,5,9,13,17,25,31]:
    for _ in range(80):
        check_ruler(d)
print("counts",dict(counts))
print("maxima",dict(maxima))
