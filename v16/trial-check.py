"""Finite identity checks only. No Monte Carlo minimax claim."""
import numpy as np
from collections import Counter
from scipy.optimize import linprog
rng=np.random.default_rng(730017)
def ruler(K):
    H=5*K+4
    C=2*H-1
    d=H+C*(H-1)
    F=set(range(4)) | {5*i+v for i in range(1,K+1) for v in (2,3)}
    A={x+C*y for x in F for y in F}
    B={x+C*(H-1-y) for x in F for y in F}
    def hist(S):
        return Counter(x-y for x in S for y in S if x>=y)
    a,b=hist(A),hist(B)
    assert a==b and len(a)==d and A!=B and {d-1-x for x in A}!=B
    assert a[0]==len(A)==len(B)==(2*K+4)**2
    for i in range(1,K+1):
        for j in range(1,K+1):
            x,y=5*i+3,5*j+3
            t=x+C*y
            assert a[t]==1 and t in A and C*(H-1-y) in B and C*(H-1)+x in B
            assert all(i0-1 not in S and i0+t+1 not in S for S,i0 in
                [(A,0),(B,C*(H-1-y))])
    return (K,d,a[0])
print("Complete, nonmirror, equal histograms, unique edge checks", [ruler(K) for K in range(4,10)])
def diff(A,B):
    return {a-b for a in A for b in B}
def add(A,B):
    return {a+b for a in A for b in B}
def quad(D):
    F=sorted(x for x in diff(D,D) if x>0)
    t=np.arange(2*max(F,default=1)+1)*2*np.pi/(2*max(F,default=1)+1)
    r=np.outer(F,t)
    L=np.vstack((np.ones_like(t), np.cos(r), np.sin(r)))
    b=np.zeros(len(L)); b[0]=1
    sol=linprog(rng.random(len(t)), A_eq=L, b_eq=b, bounds=(0,None),method="highs")
    assert sol.success and np.allclose(L@sol.x,b,atol=1.e-7)
    keep=sol.x>1.e-12
    assert int(keep.sum())<=len(L)
    return t[keep],sol.x[keep]
def e(I,t):
    return np.exp(1j*np.multiply.outer(np.array(sorted(I)),t))
err1=err2=0.
for i in range(30):
    I=set(rng.choice(np.arange(1,18),size=5,replace=False))
    U=set(rng.choice(np.arange(1,13),size=4,replace=False))
    l=i%3+1
    S={0}
    for k in range(l): S=add(S,I)
    D=diff(S,U)
    t,w=quad(D)
    x=rng.uniform(-np.pi,np.pi,21)
    z=rng.normal(size=len(I))/len(I)
    u=x[:,None]-t[None,:]
    est=(e(U,u).sum(0)*e(D,u).sum(0))@(w*(z@e(I,t))**l)/len(U)
    err1=max(err1,np.max(np.abs(est-(z@e(I,x))**l)))
    V=add(I,I)
    t,w=quad(V)
    R=sum(sum(v==a+b-c for a in I for b in I for c in I) for v in I)**.5 * len(I)**.5
    a=np.array([sum(v==aa+b-c for aa in I for b in I for c in I) for v in sorted(I)])/R
    s=e(I,x[:,None]-t[None,:]).sum(0)
    est=(s*abs(s)**2)@(w*(z@e(I,t)))/R
    err2=max(err2,np.max(np.abs(est-((a*z)@e(I,x)))))
print("30 sparse quadratures, 21 angles each; power and cubic reconstruction max errors",err1,err2)
assert max(err1,err2)<1e-6

# Check real window Gram bounds, both even/odd U, and all row feasibility.
for U in range(3,65):
    ell=np.arange(1,(U-1)//2+1)
    s=np.arange(1-U,U)
    B=((1-abs(s)/U)/U)[:,None]*np.cos(2*np.pi*np.outer(s,ell)/U)
    assert np.linalg.eigvalsh(B.T@B)[0]>=1/(8*U)-1e-12
    H=(e(s,np.linspace(-np.pi,np.pi,191)).T@B)
    assert np.max(np.abs(H.imag))<1e-11 and H.real.min()>-1e-11
    assert H.real.sum(axis=1).max()<=.5+1e-11
    assert np.max((B**2).sum(0))<=2/U+1e-11
print("Window orthogonality, coefficient norms, feasibility: 62 sizes")
# Vector-channel I-MMSE as an integral over t, with a hidden mixture label:
# X=(W1, W2) independent fair signs, W=W1. The W2 MMSE cancels.
from scipy.special import roots_hermitenorm
from scipy.integrate import quad as integral
z,w=roots_hermitenorm(240); w=w/np.sqrt(2*np.pi)
def im(t):
    return np.log(2)-w@np.logaddexp(0,-2*(t+np.sqrt(t)*z))
def mmse(t):
    return w@((1-np.tanh(t+np.sqrt(t)*z))**2)
merr=0.
for t in (.01,.1,.25,.4,.7,1.,1.5,2.,3.):
    val=integral(mmse,t/2,t)[0]
    merr=max(merr,abs(val-2*(im(t)-im(t/2))))
    assert mmse(t)<=2*val/t+1.e-9 and val<=2*np.log(2)+1.e-9
print("I-MMSE mixture label: 9 integrations, max error",merr)
assert merr<1e-7
