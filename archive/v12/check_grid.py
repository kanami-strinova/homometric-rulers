"""Small checks for the single-endpoint frame proof. No minimax risks are simulated."""
import itertools
import numpy as np
from scipy.linalg import eigh
from threadpoolctl import threadpool_limits

def check(A,H,r,p):
    A=np.array(A)
    k=len(A)
    d=A[-1]+1
    lag=abs(A[None,:]-A[:,None])
    assert len(set(lag.ravel()))==d
    a=-(1+r)*(1-H**-2)/2
    assert abs(a)<=0.5
    C=np.eye(k)*(1+.75*r)+a*(lag==1)
    ev,Q=eigh(C)
    Csq=(Q*np.sqrt(ev))@Q.T
    cols=[]
    s=1
    while s<=H:
        for c in range(0,d,s):
            if len(set(range(c-s+1,c+s)) - set(A))==0:cols.append((s,c))
        s*=2
    scales,centres=np.array(cols).T
    F=np.maximum(0,scales[None,:]-abs(A[:,None]-centres[None,:])) /np.sqrt(scales)
    X=Csq @ F
    frame=eigh(X@X.T,eigvals_only=True)
    assert frame[0]>1e-7
    V=np.asarray([F.T@(lag==h)@F for h in range(d)])
    m=F.shape[1]
    G=V.reshape(d,-1)@V.reshape(d,-1).T
    ps=np.minimum(1,p*(1+scales*(scales/H)**.25))
    # Divide every ordered pair by its chosen endpoint and form E[(Ge-G)G^-1(Ge-G)] exactly.
    delta=np.zeros((d,d))
    grams=[]
    for j in range(m):
        w=V[:,scales<=scales[j],j]
        gh=w @ w.T
        w=V[:,scales<scales[j],j]
        gh+=w@w.T
        grams.append(gh)
        delta+=(1/ps[j]-1)*(gh@np.linalg.solve(G,gh))
    assert np.allclose(sum(grams),G)
    penalty=eigh(delta,eigvals_only=True)[-1]*p*r**2
    assert penalty<100
    return frame[0],frame[-1],penalty

def rank_test():
    # Order j, dimension 3, N=2 < 3. Compare Hermite Gram restricted inverse vs rank two bound.
    # det(I-tXY)^(-1) for n=2 supplies coefficients via complete homogeneous polynomial recurrence.
    import math
    rng=np.random.default_rng(67841)
    p=3
    unit=np.eye(p)
    basis=[np.diag(v) for v in unit]
    for i,j in itertools.combinations(range(p),2):
        basis.append((np.outer(unit[i],unit[j])+np.outer(unit[j],unit[i]))/np.sqrt(2))
    for degree in [3,4,5]:
        ix=np.array(list(itertools.combinations_with_replacement(range(6),degree)))
        fac=np.array([math.sqrt(math.factorial(degree)/math.prod(math.factorial(v) for v in np.bincount(e))) for e in ix])
        m=ix.shape[0]
        val=rng.normal(size=(2*m,6))
        val/=np.linalg.norm(val,axis=1)[:,None]
        V=np.prod(val[:,ix],axis=2)*fac
        X=np.einsum('ij,jab->iab',val,basis)
        tr=val@val.T
        s= X@X
        traceX=np.trace(X,axis1=1,axis2=2)
        t2=np.eye(3)[None,:,:]*(traceX**2-np.trace(s,axis1=1,axis2=2))[:,None,None]/2-traceX[:,None,None]*X+s
        c2=t2.reshape(len(V),-1) @ t2.reshape(len(V),-1).T
        det=np.linalg.det(X)
        c3=np.outer(det,det)
        h=[np.ones_like(tr), tr]
        h.append(tr**2-c2)
        for j in range(3,degree+1):
            h.append(tr*h[-1]-c2*h[-2]+c3*h[-3])
        pinv=np.linalg.pinv(V)
        G=pinv@h[-1]@pinv.T
        G=(G+G.T)/2
        ev,U=eigh(G)
        assert ev[0]>-1e-7
        small=ev<1e-7
        star=np.where(np.all(np.isin(ix,[0,3,4]),axis=1))[0]
        leak=np.linalg.norm(U[star][:,small])
        assert leak<1e-7
        Ui=U[star][:,~small]
        cost=eigh((Ui/ev[~small])@Ui.T,eigvals_only=True)[-1]
        assert cost<2**degree*math.factorial(degree)+1e-6
        print(f'j={degree} ambient={m} nullity={sum(small)} star={len(star)} star-to-kernel={leak:.2g} max inverse={cost:.6f}')

if __name__=='__main__':
    with threadpool_limits(limits=1):
        rank_test()
        rng=np.random.default_rng(892714)
        res=[]
        for d in [5,8,10,14,17,25,33,46,61,79,97,128]:
            for j in range(4):
                A=set(range(d))
                if j>0:
                    for _ in range(4):
                        B=set(range(d))-set(rng.choice(np.arange(1,d-1),size=max(1,d//(6*j)),replace=False))
                        if len({abs(x-y) for x in B for y in B})==d:
                            A=B
                            break
                for H in [1,1.8,2,4,7.8,8,11,16,32,64,512]:
                    for p in [1/8192,0.13]:
                        res.append(check(sorted(A),H,0.5/H**2,p))
        print('cases',len(res))
        print('frame eigenvalue range',min(a for a,b,c in res),max(b for a,b,c in res))
        print('worst p*r^2 times variance operator norm',max(c for a,b,c in res))
