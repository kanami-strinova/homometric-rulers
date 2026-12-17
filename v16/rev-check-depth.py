"""Finite checks for fwd-depth-all. Small dimensions and deliberately varied
thresholds stress the deterministic identities, not their asymptotic rates.
"""
import os
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
import numpy as np
from collections import Counter

rng = np.random.default_rng(20261217211)
cases, worst = Counter(), Counter()

def norm(a):
    return 0. if not a.size else np.linalg.norm(a,ord=2)

def checkclose(key, a, b):
    err = float(np.max(np.abs(np.asarray(a)-np.asarray(b)),initial=0))
    assert np.isfinite(err) and err < 2e-9, (key,err)
    cases[key] += 1
    worst[key] = max(worst[key],err)

def complex_normal(shape):
    return (rng.normal(size=shape)+1j*rng.normal(size=shape))/np.sqrt(2)

def check_family(d, t, chance, threshold, fbase, power, stress=False):
    # The two end blocks and arithmetic progression ensure completeness.
    step = int(np.sqrt(d))
    A = np.unique(np.r_[np.arange(step),np.arange(0,d,step),d-1,
                        np.flatnonzero(rng.random(d)<chance)])
    p = A.size
    lag = abs(A[:,None]-A)
    dep = np.minimum(A+1,d-A)
    def cnt(a):
        return np.bincount(a.ravel(),minlength=d)
    c = cnt(lag)
    assert (c>0).all()
    delta = rng.normal(size=d)
    delta /= norm(delta[abs(np.arange(d)[:,None]-np.arange(d))])
    X = delta[lag]
    x = delta*np.sqrt(c)
    b0 = 1 << (2*t-1).bit_length()
    levels = np.maximum(0,np.floor(np.log2(dep)).astype(int)-int(np.log2(b0))+1)
    q = np.zeros(d)
    high = np.zeros(p,dtype=bool)
    layer = []
    Flist = []
    for k in range(int(levels.max())+1):
        b = (2**k)*b0
        s = np.flatnonzero(dep<b)
        rows = np.flatnonzero(levels==k)
        L = list(rows)
        # Stress only the algebra with an externally specified high set.
        # This has no bearing on the asymptotic size bound for that set.
        if stress and k==0:
            high[rows[1:]]=True
            L=list(rows[:1])
        F = fbase*(2**k)*(k+1)**power
        Flist.append(F)
        cloc = cnt(lag[np.ix_(s,s)])
        floor = cloc/F
        bill = np.zeros(d)
        while True:
            h = lag[np.ix_(L,s)]
            reps = cnt(h)
            den = np.maximum(floor,reps)
            remove = np.flatnonzero(np.sum(1/den[h],axis=1)>threshold)
            if not remove.size:
                break
            j = int(remove[0])
            row = L.pop(j)
            high[row] = True
            bill += cnt(lag[row,s])/np.maximum(den,1e-8)
        assert np.max(bill) <= 1+np.log(F)+1e-9
        active = (cloc>0)&(reps>=floor)
        q += np.where(active,reps/c,0)
        layer.append((s,np.array(L,dtype=int),F,cloc,reps,den,active))
        cases["clipped-variable-nonzero"] += int(np.any((reps>0)&~active))
    assert sum(1/f for f in Flist)<=1/8+1e-10
    assert np.max(q)<=1+1e-10
    I = q>=.25
    assert np.all(cnt(lag[high,:])[~I]/c[~I]>=.125-1e-12)
    cases["deterministic"] += 1
    cases["mixed-I-J"] += int(I.any() and (~I).any())
    # Verify the terminal rectangles, directed counts, and both windows.
    h1 = np.flatnonzero(high)
    use = np.arange(p)
    local_cost = (lag<=d-t)*np.where(lag>0,2,1)/c[lag]
    h2 = np.flatnonzero(local_cost[h1,:].sum(axis=0)>threshold)
    h3 = h1[local_cost[np.ix_(h1,h2)].sum(axis=1)>threshold]
    h4 = h2[local_cost[np.ix_(h3,h2)].sum(axis=0)>threshold]
    tally = cnt(lag[np.ix_(h3,h4)])
    coverage = tally.copy()
    for rows,cols in [(np.setdiff1d(use,h2),h1),
                      (np.setdiff1d(h1,h3),h2),
                      (np.setdiff1d(h2,h4),h3)]:
        tally+=cnt(lag[np.ix_(rows,cols)])
        for flag in [A<=d-t,A>=t-1]:
            coverage+=cnt(lag[np.ix_(rows[flag[rows]],cols[flag[cols]])])
    assert np.array_equal(tally,cnt(lag[high,:]))
    keep = np.arange(d)<=d-2*t
    assert np.all((coverage/c+I.astype(float))[keep]>=1/8-1e-12)
    cases["nonempty-terminal"] += int(bool(h3.size and h4.size))
    if d>100 or not I.any():
        return
    m = 64 if stress else 32
    G = complex_normal((p,m))
    read = np.zeros(d,dtype=complex)
    extra = np.zeros(d,dtype=complex)
    M = X*(levels[:,None]<levels)
    upper = np.zeros_like(read)
    for k,(s,L,F,cloc,reps,den,act) in enumerate(layer):
        if not act.any():
            continue
        h = lag[np.ix_(L,s)]
        B = np.zeros((len(L),m,d),dtype=complex)
        for i in range(len(L)):
            # A single lag can occur twice in a row.
            np.add.at(B[i].T,h[i],G[s]/np.sqrt(m*den[h[i]])[:,None])
        mat = B.reshape((-1,d))
        R = np.linalg.pinv(mat[:,act])
        if not np.allclose(R@mat[:,act],np.eye(sum(act)),rtol=1e-8,atol=1e-8):
            cases["rank-deficient-skipped"] += 1
            return
        wrong = R@mat[:,~act]
        local = (np.sqrt(cloc)*delta)[~act]
        observed = R@(X[L]@G).ravel()/np.sqrt(m)-wrong@local/np.sqrt(F)
        hidden = R@(X[L]@(G*(levels>k)[:,None])).ravel()/np.sqrt(m)
        strict = R@(M[L]@G).ravel()/np.sqrt(m)
        checkclose("strict-upper",strict,hidden)
        checkclose("layer-inverse",observed-hidden,(np.sqrt(reps)*delta)[act])
        w = np.sqrt(reps[act]/c[act])/np.maximum(q[act],.25)
        read[act] += observed*w
        extra[act] += hidden*w
        for j in range(k+1,len(layer)):
            future = G*(levels==j)[:,None]
            upper[act] += w*(R@(X[L]@future).ravel())/np.sqrt(m)
        cases["nonzero-local-correction"] += int(norm(wrong@local)>1e-12)
    checkclose("all-I",read[I]-extra[I],x[I])
    checkclose("predictable-sum",extra[I],upper[I])
    cases["nonzero-hidden"] += int(norm(upper[I])>1e-12)
    worst["strict-upper-ratio"] = max(worst["strict-upper-ratio"],norm(M))

if __name__=="__main__":
    for j in range(145):
        d = int(rng.integers(22,84))
        t = int(rng.integers(1,max(2,d//9)))
        # Include the paper cutoff and a smaller cutoff to stress the mask.
        fb,powj = (64,8) if j%2==0 else (16,0)
        check_family(d,t,rng.uniform(.1,.95),
                     rng.choice([.24,.55,.9,1.2,1.7,2.3,3.6,9,20]),fb,powj)
    # Larger sizes, deterministic counts only.
    for j in range(40):
        check_family(150+j,int(rng.integers(5,24)),rng.uniform(.1,1),
                     rng.uniform(.2,3.5),64,8)
    for d in (77,80,95,99):
        check_family(d,21,1.,1e3,64,8,stress=True)
    assert cases["nonzero-local-correction"]>=4
    print(dict(sorted(cases.items())))
    print(dict(sorted(worst.items())))
