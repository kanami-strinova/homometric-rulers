"""Finite checks for the v16 follow-up; no asymptotic claims."""
from collections import Counter
import numpy as np
from scipy.linalg import solve_triangular
from math import comb
rng=np.random.default_rng(14719)
mx=np.zeros(6); cases=0
for U in range(16,50):
    H=12*U+1
    ls=np.arange((U+7)//8,U//4+1)
    s=np.arange(-U+1,U)
    A=np.cos((2*np.pi/U)*np.outer(ls,s))*(1-abs(s)/U)/U
    assert np.linalg.eigvalsh(A@A.T)[0]>=1/(8*U)-1.e-12
    for l,row in zip(ls,A):
        z=np.exp(2j*np.pi*l/U)
        c=np.cumsum(z**np.arange(U))[:-1]
        b=np.correlate(c,c,'full').real/U**2
        mx[0]=max(mx[0],np.max(np.abs(np.convolve(b,[-1,2,-1])-row)))
        assert max(abs(b))<8/U
        cases+=1
    # Arbitrary carriers, including negative indices, exact periodic extraction
    j=np.array([-4,-3,0,5,11])
    y=rng.normal(size=(len(j),4*U+1))
    u=rng.uniform(-3,3)
    x=rng.uniform(-3,3)
    off=(x+np.arange(H)*2*np.pi)/H
    def F(m):
        return (np.sinc(m*off/(2*np.pi))/np.sinc(off/(2*np.pi)))**2*m
    ker=2*F(8*U)-F(4*U)
    p=(np.exp(1j*np.outer(u+off,np.arange(4*U+1)))@y.T)*np.exp(1j*np.outer(u+off,H*j))
    direct=np.sum((y@np.exp(1j*u*np.arange(4*U+1)))*np.exp(1j*j*(H*u+x)))
    mx[1]=max(mx[1],abs((p.sum(axis=1)@ker)/H-direct))
    assert np.mean(abs(ker))<=3.000001
print("Windows",cases,"sizes",34,"second difference / carrier errors",mx[:2])
assert mx[0]<1.e-12 and mx[1]<1.e-8
def whiten(G,L):
    R=solve_triangular(L,G,lower=True)
    return solve_triangular(L,R.T,lower=True).T
for U in (16,17,23,24,31):
    d=18*U
    h=11*U
    for dense in (False,True):
        S=np.arange(d) if dense else np.sort(rng.choice(d,d//3,replace=False))
        r=S[:,None]-S[None,:]
        v=abs(r)-h
        L=np.union1d(S,S+1)
        dd=abs(L[:,None]-L[None,:])-h
        D=(S[:,None]==L).astype(float)-((S[:,None]+1)==L).astype(float)
        l=(U+7)//8
        z=np.exp(2j*np.pi*l/U)
        y=np.maximum(1-abs(v)/U,0)*np.cos(v*(2*np.pi*l/U))/U
        c=np.cumsum(z**np.arange(U))[:-1]
        b=np.correlate(c,c,'full').real/U**2
        G=b[np.clip(dd+U-2,0,2*U-4)]*(abs(dd)<=U-2)
        mx[2]=max(mx[2],np.max(abs(y-D@G@D.T)))
        for a in (-.5,-.37,0.,.5):
            T=np.eye(len(S))+a*(abs(r)==1)
            X=y*(-1.)**r if a>0 else y
            raw=whiten(X,np.linalg.cholesky(T))
            ratio=np.sum(raw**2)/np.sum(G**2)
            assert ratio<16.000001
            mx[3]=max(mx[3],ratio)
print("40 whitening checks, factorization error and max ratio (bound 16)",mx[2:4])
assert mx[2]<1.e-12
# Unbiased polynomial substitution, compare expansion at zero and at the true mean
from itertools import combinations
for n in range(2,16):
    a=rng.normal(size=n)
    u=rng.normal()
    f=rng.normal(size=n//2+1)
    def avg(x,k):return sum(np.prod(t) for t in combinations(x,k))/comb(n,k)
    q=sum(v*avg(a,k) for k,v in enumerate(f))
    g=np.polynomial.Polynomial(f)(np.polynomial.Polynomial([u,1])).coef
    w=sum(v*avg(a-u,k) for k,v in enumerate(g))
    mx[4]=max(mx[4],abs(w-q))
assert mx[4]<1.e-8
print("14 U-statistic identities, error",mx[4])
# A concrete nonconstant family of counts
for U in (80,81,90,128):
    M=U//4
    for rho in range(1,M+1):
        t=M//rho
        R=set(range(0,2*U,t))
        a=Counter(v-w for w in range(M) for v in R)
        for b in range(U+1):
            assert rho<=a[b]<=3*rho
            mx[5]+=1
print("Two coarse blocks, constant-step low digits, verified counts",int(mx[5]))
print("All checks passed")
