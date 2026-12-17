"""Finite identity checks. Requires NumPy."""
import numpy as np
from numpy.polynomial.legendre import leggauss
from math import pi
rng=np.random.default_rng(20261217)
norm=lambda A: np.linalg.norm(A,ord=2)
mx=0.
for p in (2,3,4):
    basis=[]
    for i in range(p):
        for j in range(i,p):
            v=np.zeros((p,p))
            v[i,j]=v[j,i]=1 if i==j else 1/np.sqrt(2)
            basis.append(v)
    for k in range(12):
        d=rng.integers(1,len(basis)+1)
        Q,_=np.linalg.qr(rng.normal(size=(len(basis),d)))
        B=np.einsum('ij,ikl->jkl',Q,basis)
        B*=rng.uniform(.01,1,(d,1,1)) if k%2 else 1.
        M=np.einsum('hij,kij->hk',B,B)
        T=B.transpose(2,1,0)
        b=max(1.,norm(sum(x@x.T for x in B)))
        K=np.einsum('iah,jbh->ajbi',T,T)
        K0=K.reshape(p*p,p*p)
        tr=np.einsum('ajai->ji',(K0@K0).reshape(K.shape))
        assert norm(K0)<b+1e-10 and norm(tr)<b+1e-10
        assert np.allclose(tr,np.einsum('jah,ial,lh->ji',T,T,M))
        K01=np.kron(K0,np.eye(p))
        K02=K01.reshape((p,)*6).transpose(0,2,1,3,5,4).reshape(K01.shape)
        assert norm(K01@K02)<=b+1e-10
        assert norm(K01+K02)<=np.sqrt(b*b+4*b)+1e-10
        D=[np.kron(v[:,None],t) for v in np.eye(2) for t in T]
        P=np.block([[a@b1.T for a in D] for b1 in D])
        exact=np.einsum('ab,cd,ijkl->aicjbkdl',np.eye(2),np.eye(2),K.transpose(1,0,3,2))
        exact=exact.transpose(0,1,2,3,6,5,4,7).reshape(P.shape)
        mx=max(mx,np.max(np.abs(P-exact)))
assert mx<1e-10
print("symmetric matrix families",36,"max column-swap residual",mx)

angle=2*pi*np.arange(192)/192
dirs=np.stack((np.cos(angle),np.sin(angle)),1)
err=0.
x,w=leggauss(80)
r=(x[:,None]+1)/2
S=r[:,:,None]*dirs[None,:,:]
for inc in (1,-1):
    for shift in ([.7,-.9],[.35,.2],[-.9,.8]):
        sh=np.array(shift)
        for y in ([0.,1.4],[-.5,.3]):
            y=np.array(y)
            A=(1-r**2)[:,:,None]**2*sh
            J=1-4j*inc*(1-r**2)*(S@sh)
            f=lambda s:np.exp(-1j*(s@y)-.5*np.sum(s*s,axis=-1))
            diff=f(S+1j*inc*A)*J-f(S)
            total=np.sum(w[:,None]*r*diff)*pi/len(angle)
            err=max(err,abs(total))
assert err<1e-10
print("disk contour quadratures",12,"max absolute discrepancy",err)
mx=0.
for k,n,p in [(1,2,3),(2,4,12),(4,6,3),(4,4,2)]:
    for _ in range(15):
        X=rng.normal(size=(k,p))*.02
        C=np.eye(k)-X@X.T
        B=rng.normal(size=(k,n))
        V=rng.normal(size=(p,n))
        S=rng.normal(size=(k,n))
        D=rng.normal(size=(k,n))
        U=C@B+X@V
        T=S-1j*(B-D)
        Delta=.05*(rng.normal(size=X.shape)+1j*rng.normal(size=X.shape))
        M=X+Delta
        left=-1j*np.sum(T*(U-M@V))-.5*np.trace(T.T@(np.eye(k)-M@M.T)@T)
        right=-.5*np.trace(B.T@C@B)-.5*np.trace((S+1j*D).T@C@(S+1j*D))
        right+=1j*np.sum(T*(Delta@V))+np.sum((T@T.T@X)*Delta)+.5*np.trace(T.T@Delta@Delta.T@T)
        mx=max(mx,abs(left-right))
assert mx<1e-10
print("complex square completions",60,"max residual",mx)

def counts(x):
    return np.bincount([b-a for a in x for b in x if b>=a],minlength=max(x)+1)
def bound_check(x):
    m=counts(x)
    if not np.all(m):
        return False
    p,d=len(x),len(m)
    delta=np.abs(np.subtract.outer(x,x))
    N=np.eye(p)/p
    for h in range(1,d):
        A=(delta==h).astype(float)
        N+=A@A/(2*m[h])
    eigen=np.linalg.eigvalsh(N)[::-1]
    u=max(np.minimum(np.arange(1,p+1),eigen))
    assert abs(np.trace(N)-d)<1e-8 and u<=np.sqrt(d)+1e-9
    # At the largest t in each interval the right side is smallest.
    for t in set(m):
        v=min(p/t,2*np.sum(1/m[m>=t]))
        R=sum(m<t)
        assert u<=.5*(v+np.sqrt(v*v+4*R))+1e-9
        assert np.all(eigen<=R/np.arange(1,p+1)+v+1e-9)
    return True

total=0
pairs=0
for d in range(2,14):
    classes={}
    for mask in range(2**(d-2)):
        x=[0]+[i for i in range(1,d-1) if mask&(1<<(i-1))]+[d-1]
        if not bound_check(x):
            continue
        total+=1
        if x<=[d-1-i for i in reversed(x)]:
            key=tuple(counts(x))
            pairs+=classes.get(key,0)
            classes[key]=classes.get(key,0)+1
print("complete rulers, d=2..13, both orientations",total,"nontrivial pairs modulo reflection",pairs)
for D in range(6,81):
    U=[0,1,2,3,5]
    V=sorted(5-i for i in U)
    lift=lambda A:[D*k+i for k in A for i in range(D) if i!=1]
    x,y=lift(U),lift(V)
    assert x!=y and x!=[6*D-1-i for i in reversed(y)]
    m=counts(x)
    assert np.array_equal(m,counts(y)) and min(m)>0
    assert min(m[:5*D])>=D-4
    assert np.all(m[5*D:]>=D-np.arange(D)-2)
    if D<=10:
        assert bound_check(x) and bound_check(y)
print("dense nonmirror examples with complete identical histograms, D=6..80",75)

