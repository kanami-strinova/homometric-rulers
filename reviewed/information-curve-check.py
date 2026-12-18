"""Finite checks of Sections 4-5 of information-curve.md, using NumPy."""
from math import isqrt
from collections import Counter
import numpy as np
P=(0,1,2,6,8,11)
Q=(0,1,6,7,9,11)
def diffs(A):
    return Counter(x-y for x in A for y in A)
counts=diffs(P)
assert counts==diffs(Q)
assert set(counts)==set(range(-11,12))
assert P!=Q and tuple(sorted(11-u for u in P))!=Q
for t in (2,3,4,5,6):
    q=t*t
    D=4*q+7
    R=set(range(t)) | set(range(0,q,t))
    S={x for x in range(D+1) if x%q in R or x<q or x==D}
    m=diffs(S)
    pair=[{23*x+y for x in S for y in low} for low in (P,Q)]
    d=23*D+12
    assert len(pair[0])==len(pair[1])==6*len(S)
    assert pair[0]!=pair[1] and {d-1-x for x in pair[0]}!=pair[1]
    full=diffs(pair[0])
    assert full==diffs(pair[1])
    for h in range(d):
        k=(h+11)//23
        assert 0<full[h]==m[k]*counts[h-23*k]
        assert d-h<=46*q*full[h]
print("Exact pair counts for 5 small products passed")
for j in (7,30,53,76,99):
    d=j**8
    D,left=divmod(d-12,23)
    assert not left
    t=4*j
    q=t*t
    R=set(range(t)) | set(range(0,q,t))
    assert D>=q
    for v in range(q):
        first=(-v)%t
        assert first in R and (first+v)%q in R
    cycles,rem=divmod(D+1,q)
    size=cycles*len(R)+sum(x<rem for x in R)+q-len(R)+int(D%q not in R)
    p=6*size
    n=isqrt(j**5-1)+1
    assert p<=j**7 and 20*p>=j**7
    assert 46*q*p*p<=20*d*d
    print('j',j,'p',p,'d',d,'n',n,'n^2/d',format(n*n/d,'.5g'))
    if j==7:
        x=np.arange(D+1)
        a=((x%q<t)|(x%t==0)|(x<q)|(x==D)).astype(float)
        assert a.sum()==size
        L=1<<(2*D).bit_length()
        r=np.fft.irfft(abs(np.fft.rfft(a,L))**2,L)[:D+1]
        assert np.max(abs(r-np.rint(r)))<1e-6
        m=np.rint(r).astype(np.int64)
        assert (2*q*m>=D+1-x).all()
        total=0
        for e,c in counts.items():
            h=23*x+e
            valid=(h>=0)&(h<d)
            total+=int(valid.sum())
            assert (d-h[valid]<=46*q*m[valid]*c).all()
        assert total==d
        print('j=7 numerical lag checks',total)
rng=np.random.default_rng(20261218)
runs=0
for d in (2,3,4,5,7,11,12,23,40):
    h=np.arange(d)[:,None]-np.arange(d)
    for a in (-.5,-.2,0,.35,.5):
        center=np.eye(d)+a*(abs(h)==1)
        mats=[np.eye(2)] if d==2 else [
          (1 if (2*k)%d==0 else 2)*np.cos(2*np.pi*k*h/d)/d
          for k in range(d//2+1) if a*np.cos(2*np.pi*k/d)>=-1e-14]
        assert len(mats)>=d/8
        assert np.linalg.eigvalsh(2*center-sum(mats)).min()>=-1e-10
        for i,X in enumerate(mats):
            assert np.max(abs(X@X-X))<1e-10
            for Y in mats[:i]: assert np.max(abs(X@Y))<1e-10
        for p in sorted({2,d//2+1,d}):
            S=np.sort(rng.choice(d,p,replace=False))
            sm=np.ix_(S,S)
            L=np.linalg.inv(np.linalg.cholesky(center[sm]))
            A=np.array([L@X[sm]@L.T for X in mats])
            tr=np.trace(A,axis1=1,axis2=2)
            assert tr.sum()<=2*p+1e-9 and (tr<=32*p/d).sum()>=d/16
            if len(mats)<=9:
                from itertools import product
                combos=np.array(list(product((-1,1),repeat=len(mats))))
                energy=np.mean(np.sum((combos @ A.reshape(len(mats),-1))**2,axis=1))
                assert abs(energy-np.sum(A*A))<1e-8
            runs+=1
print('Projection checks passed',runs)

# Support reduction. Deterministically choose each within-block sign
# against the running sum in the whitened Frobenius inner product.
from itertools import product
def gaussian_kl(v,w,n):
    chol=np.linalg.inv(np.linalg.cholesky(w))
    z=np.linalg.eigvalsh(chol @ v @ chol.T)
    return (n/2)*np.sum(z-1-np.log(z))

families=0
flips=0
detchecks=0
for d,marks in [(2,[0,1]),(3,[0,1,2]),(12,P),(12,Q),
                (14,[0,1,2,3,5,6,8,10,13]),(14,[0,1,3,4,5,6,8,11,13])]:
    h=np.arange(d)[:,None]-np.arange(d)
    sm=np.ix_(marks,marks)
    p=len(marks)
    for a in (-.5,-.1,0,.3,.5):
        center=np.eye(d)+a*(abs(h)==1)
        mats=[np.eye(2)] if d==2 else [
            (1 if (2*k)%d==0 else 2)*np.cos(2*np.pi*k*h/d)/d
            for k in range(d//2+1) if a*np.cos(2*np.pi*k/d)>=-1e-14]
        L=np.linalg.inv(np.linalg.cholesky(center[sm]))
        A=np.array([L @ X[sm] @ L.T for X in mats])
        keep=np.flatnonzero(np.trace(A,axis1=1,axis2=2)<=32*p/d)
        assert len(keep)>=d/16
        for k in range(1,min(4,len(keep))+1):
            blocks=[]
            for ids in np.array_split(keep,k):
                B=np.zeros((p,p))
                T=np.zeros((d,d))
                for i in ids:
                    sign=1 if (B*A[i]).sum()<=0 else -1
                    B+=sign*A[i]
                    T+=sign*mats[i]
                assert (B*B).sum()<=(A[ids]**2).sum()+1e-9
                assert (T*T).sum()>=len(ids)-1e-9
                blocks.append(T)
            for n,radius in ((8,1.),(73,.03)):
                amp=np.sqrt(1e-5*min(radius**2,d*k/(p*p*n)))
                laws={}
                for bits in product((-1,1),repeat=k):
                    shift=amp*sum(b*X for b,X in zip(bits,blocks))
                    true=center+shift
                    assert np.linalg.norm(shift,2)<=radius+1e-10
                    assert np.linalg.eigvalsh(true-.5*center).min()>-1e-9
                    laws[bits]=true[sm]
                    D=L @ shift[sm] @ L.T
                    I=np.eye(p)
                    # Integral of the squared Gaussian likelihood in two forms.
                    l2=-n*np.linalg.slogdet(I+D)[1]-(n/2)*np.linalg.slogdet(2*np.linalg.inv(I+D)-I)[1]
                    closed=-(n/2)*np.linalg.slogdet(I-D @ D)[1]
                    assert abs(l2-closed)<1e-9
                    detchecks+=1
                assert len(laws)==2**k
                for bits,V in laws.items():
                    for i in range(k):
                        target=list(bits)
                        target[i]*=-1
                        assert gaussian_kl(V,laws[tuple(target)],n)<1/8
                        flips+=1
                families+=1
print('Block families',families,'directed one-bit KL checks',flips,
      'likelihood identities',detchecks,'passed')
