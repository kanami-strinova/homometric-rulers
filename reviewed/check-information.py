"""Test identities used in information.md. The probability test uses a finite
unbiased channel, not the matrix replacement theorems."""
import numpy as np
from itertools import product
rng=np.random.default_rng(20261218)

def paths(S,h):
    counts=[]
    for a in S:
        if a-h in S:
            continue
        b=a
        while b+h in S:
            b+=h
        counts.append(1+(b-a)//h)
    return sorted(counts,reverse=True)

A={0,1,2,3,5,6,8,10,13}
B={0,1,3,4,5,6,8,11,13}
assert A!=B and A!={13-b for b in B}
for h in range(1,14):
    assert paths(A,h)==paths(B,h) and paths(A,h)[0]>1
print("Two-lag impossibility example, matching path lists:",13)
worst=0.
for _ in range(200):
    # Work conditionally on S. X and X' share a posterior given Y.
    d=int(rng.integers(2,9))
    prior=rng.dirichlet(np.ones(d))
    W=rng.dirichlet(np.ones(5),size=d)
    code=rng.dirichlet(np.ones(4),size=d)
    read=rng.normal(size=(5,3))
    x=W@read
    v=rng.dirichlet(np.ones(d),size=4)@x
    mass=prior[:,None]*W
    post=mass/mass.sum(0)
    # indices X,Y,X',V
    p=mass[:,:,None,None]*post.T[None,:,:,None]*code[None,None,:,:]
    assert abs(p.sum()-1)<1e-12
    def H(*dims):
        a=p.sum(axis=tuple(set(range(4))-set(dims)))
        return -np.sum(a*np.log(a))
    ii=H(0)+H(1)-H(0,1)
    jj=H(0)+H(2)-H(0,2)
    gap=H(0,2)+H(0,1)-H(0)-H(0,1,2)
    idata=H(0,3)+H(0,1)-H(0)-H(0,1,3)
    assert idata<=gap+1e-10 and idata<=H(2)+H(3)-H(2,3)+1e-10
    lhs=np.einsum('ijka,ias,ijs->',p,v[None,:,:]-x[:,None,:],read[None,:,:]-x[:,None,:])
    rhs=np.einsum('ijka,as,iks->',p,v,x[None,:,:]-x[:,None,:])
    worst=max(worst,abs(lhs-rhs),abs(ii-jj-gap))
assert worst<1e-10
print("Posterior and conditional information identities:",200,"maximum residual",worst)

for _ in range(1000):
    dim=int(rng.integers(2,40))
    w=rng.uniform(0.01,5.,size=dim)
    E=rng.normal(size=(15,dim))*2.**rng.uniform(-6,3,size=(15,1))
    noise=rng.normal(size=dim)
    P=(2.**np.arange(15))*rng.uniform(0.001,1.)
    r=(E*E)@w
    Z=max(0.,max(4*(E@(w*noise))**2/r-P/2))
    j=np.argmin((E-noise)**2@w+P)
    assert .75*r[j]+.5*P[j] <= min(1.25*r+1.5*P)+2*Z+1e-9
print("Penalized selection inequalities:",1000)
