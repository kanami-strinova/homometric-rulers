"""Finite checks for fwd-depth.md and fwd-depth-all.md, using Python 3 + NumPy.

This checks the self-consistent deletion, coverage, local left inverses,
predictable coefficient algebra and a scalar characteristic function. It
does not establish the analytic estimates or the statistical risk theorem.
"""
from itertools import product
from math import log, sqrt, ceil, log2
import numpy as np

rng = np.random.default_rng(4741912)


def op(a):
    return float(np.linalg.norm(a, 2)) if a.size else 0.


def cnormal(shape):
    return (rng.normal(size=shape) + 1j*rng.normal(size=shape))/sqrt(2.)


def counts(h,d):
    return np.bincount(h.ravel(), minlength=d)


def peel(pts,t,b,cost,stress=False):
    d = int(pts[-1])+1
    depths = np.minimum(pts+1,d-pts)
    order = np.arange(len(pts))
    h = np.abs(pts[:,None]-pts)
    c = counts(h,d)
    assert c.min()>0
    b0 = 1 << ceil(log2(2*t))
    groups = []
    h1 = []
    cover = np.zeros(d)
    omitted = np.zeros(d)
    gross = np.zeros(d)
    charge = 0.
    limit = 0.
    levels = np.zeros(len(pts),dtype=int)
    k = 0
    while True:
        bound = (2**k)*b0
        S = order[depths<bound]
        L = S if k==0 else S[depths[S]>=bound//2]
        levels[L] = k
        c0 = counts(h[np.ix_(S,S)],d)
        F = (10. if k==0 else 64.*2**k) if stress else 64.*2**k*(1+k)**8
        gross += counts(h[np.ix_(L,S)],d)
        charges = np.zeros(d)
        while True:
            hk = h[np.ix_(L,S)]
            a = counts(hk,d)
            den = np.maximum(a,c0/F)
            fee = (1/den[hk]).sum(axis=1)
            if len(L)==0 or fee.max()<=b+1e-12:
                break
            row = int(np.argmax(fee))
            h1.append(L[row])
            charges += counts(hk[row],d)/np.where(den>0,den,1.)
            L = np.delete(L,row)
        assert np.max(charges)<=1+log(F)+1e-10
        limit += (1+log(F))*np.count_nonzero(c0)
        charge += charges.sum()
        C = (c0>0)&(a>=c0/F)
        cover += a*C
        omitted += a*(~C)
        groups.append((L,S,a,den,C,c0,F))
        if bound>ceil(d/2):
            break
        k += 1
    h1 = np.array(h1,dtype=int)
    assert b*len(h1)<=charge+1e-10 and charge<=limit+1e-10
    assert np.all(gross>=c/2)
    assert np.max(omitted/c)<=1/8+1e-12
    q = cover/c
    I = q>=.25
    J = ~I
    assert np.all(counts(h[h1,:],d)[J]>=c[J]/8)
    m = c.copy()
    m[1:] //= 2
    def high(R,C):
        hk = h[np.ix_(R,C)]
        return ((hk<=d-t)/m[hk]).sum(axis=1)>cost+1e-12
    H2 = order[high(order,h1)]
    H3 = h1[high(h1,H2)]
    H4 = H2[high(H2,H3)]
    rem = [(np.setdiff1d(order,H2),h1),(np.setdiff1d(h1,H3),H2),
           (np.setdiff1d(H2,H4),H3)]
    idx = np.arange(d)
    pcov = (I*c + counts(h[np.ix_(H3,H4)],d))*(idx<=d-t)
    assert np.array_equal(counts(h[h1,:],d),sum(
        counts(h[np.ix_(L,S)],d) for L,S in rem+[(H3,H4)]))
    windows = []
    for L,S in rem:
        for mask in (pts<=d-t,pts>=t-1):
            u,v = L[mask[L]],S[mask[S]]
            hs = h[np.ix_(u,v)]
            assert ((1/m[hs]).sum(axis=1)<=cost+1e-10).all()
            pcov += counts(hs,d)
            windows.append((u,v))
    assert np.all(pcov[idx<=d-2*t]>=c[idx<=d-2*t]/8)
    return groups,q,I,h,c,levels,windows,H3,H4,sum(omitted)


def exhaustive():
    total = cases = both = live = 0
    for d in range(2,13):
        for mask in product(range(2),repeat=d-2):
            p = np.flatnonzero((1,)+mask+(1,))
            if counts(abs(p[:,None]-p),d).min()==0:
                continue
            total += 1
            for t in range(1,min(d//2,3)+1):
                for b,cost in ((.65,2.1),(1.5,1.9),(2.4,1.5),(4.25,2.3)):
                    _,_,I,_,_,_,_,H3,H4,_ = peel(p,t,b,cost)
                    both += int(I.any() and not I.all())
                    live += int(len(H3)*len(H4)>0)
                    cases += 1
    print("complete rulers", total, "deletions", cases,
          "both I,J nonempty", both, "active H3 x H4",live)


def geometric():
    maxerr = leakage = pred = ca = 0.
    checks = tails = omitted = mixing = residual = 0
    for case in range(161):
        d = [23,37,48,64][case%4]
        m = d
        pts = np.unique(np.r_[0,1,d-2,d-1,np.flatnonzero(rng.random(d)<.73)])
        if counts(abs(pts[:,None]-pts),d).min()==0:
            continue
        t = int(rng.integers(1,max(3,d//8)))
        b,cost = rng.uniform(.8,5),rng.uniform(1.,4)
        if case==160:
            # Force a nonzero nuisance column at the relaxed first-layer cap.
            d=m=48
            pts=np.setdiff1d(np.arange(d),[2,3,5,7,13,22,39])
            t,b,cost=12,2.5,1.8
        groups,q,I,h,c,levels,windows,H3,H4,missing = peel(
            pts,t,b,cost,case==160)
        checks += 1
        omitted += missing>0
        residual += len(H3)*len(H4)>0
        G = cnormal((len(pts),m))
        G = np.eye(len(pts),m) + .03*G/op(G)
        delta = rng.normal(size=d)
        full = np.abs(np.arange(d)[:,None]-np.arange(d))
        delta = delta/op(delta[full])
        V = delta[h]
        x = np.sqrt(c)*delta
        M = V*(levels[:,None]<levels)
        aggregate = np.zeros((I.sum(),len(pts),m),dtype=complex)
        lhs = np.zeros(d,dtype=complex)
        parts = np.zeros(d)
        tag = np.arange(d)
        for L,S,a,den,C,c0,F in groups:
            if not C.any():
                continue
            hrect = h[np.ix_(L,S)]
            B = ((hrect[None,:,:]==tag[:,None,None])
                 /np.sqrt(np.where(den>0,den,1.))[:,None,None])
            design = (B@G[S]).reshape(d,-1).T
            R = np.linalg.pinv(design[:,C])
            assert op(R)<=2
            nuisance = design[:,~C]@(np.sqrt(c0[~C]/F)*delta[~C])
            raw = R@((V[L]@G).ravel()-nuisance)
            weight = np.sqrt(a[C]/c[C])
            lhs[C] += weight*raw
            parts[C] += (a[C]>0)
            W = np.zeros((d,len(L),m),dtype=complex)
            W[C] = weight[:,None,None]*R.reshape(C.sum(),len(L),m)
            aggregate[:,L] = W[I]/q[I,None,None]
        mixing += (parts[I]>1).any()
        assert op(aggregate.reshape(int(I.sum()),len(pts)*m))<=4+1e-9
        causal = np.einsum('dim,ij->djm',aggregate,M)
        pred = max(pred, op(causal.reshape(I.sum(),len(pts)*m)))
        assert pred<=4.*max(1.,2*log2(d))
        noise = np.einsum('djm,jm->d',causal,G)
        direct = np.einsum('dim,im->d',aggregate,M@G)
        err = np.linalg.norm(lhs[I]/q[I]-x[I]-noise)
        maxerr = max(maxerr,err)
        ca = max(ca,float(np.linalg.norm(direct-noise)))
        tails += op(noise)>1e-10
        assert err<1e-9 and ca<1e-9
        # Check the independent full-window slots and the final left inverse.
        def basis(rows,cols):
            dij = h[np.ix_(rows,cols)]
            return (dij[None,:,:]==tag[:,None,None])/np.sqrt(c[:,None,None])
        def cols(B):
            return B.reshape(d,-1).T
        U = 10**rng.uniform(0,6)
        exact = [np.eye(d)[I]*(tag<=d-t),cols(basis(H3,H4))*(tag<=d-t)]
        fullmap = exact.copy()
        for L,S in windows:
            if len(L)==0 or len(S)==0:
                continue
            B = basis(L,S)
            eta = cnormal((len(S),len(S)))
            W = np.eye(len(S)) + eta/(1000*sqrt(U)*op(eta))
            exact.append(cols(B))
            fullmap.append(cols(B@W))
        E,T = np.vstack(exact),np.vstack(fullmap)
        good = tag<=d-2*t
        assert np.min(np.diag(E.T@E)[good])>=1/8-1e-10
        assert op(T.conj().T@T-E.T@E)<=1/(32*sqrt(U))
        R = np.linalg.pinv(T[:,good])
        H = R@(T*((tag<=d-t)&(~good)))
        assert op(R)<=4 and sqrt(U)*op(H)<=.5+1e-10
        leakage = max(leakage,op(R@T-H-np.eye(d)[good]))
        assert leakage<1e-9
    assert omitted>0
    print("designs",checks,"nonzero predictable terms",tails,
          "recovered from >1 level",mixing,
          "nonzero omitted data",omitted,"active residual block",residual)
    print("max residuals first/causal/final",
          format(maxerr,'.4g'),format(ca,'.4g'),format(leakage,'.4g'),
          "max normalized coefficient norm",format(pred,'.4g'))


def completion():
    # A scalar, nonlinear predictable transform with random total variance.
    g = cnormal((150000,5))
    total = np.zeros(len(g),dtype=complex)
    vv = np.zeros(len(g))
    for k in range(4):
        coeff = .45*np.exp(1j*total.imag)/(1+abs(total))
        vv += abs(coeff)**2
        total += coeff*g[:,k]
    z = total + np.sqrt(1-vv)*g[:,-1]
    err = max(abs(np.mean(np.exp(1j*(a*z.real+b*z.imag)))
                  -np.exp(-(a*a+b*b)/4))
              for a,b in [(1,0),(0,2),(1,1),(-2,1),(2,2)])
    assert err<.015
    print("random-variance completion: variance range",
          format(vv.min(),'.3g'),format(vv.max(),'.3g'),
          "max CF discrepancy",format(err,'.4g'))


if __name__=="__main__":
    exhaustive()
    geometric()
    completion()
