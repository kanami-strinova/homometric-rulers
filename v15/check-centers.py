"""Finite tests of the identities in global-A-iterated.md. Requires NumPy."""
import numpy as np
rng=np.random.default_rng(1417)
mx=0.
cases=0
for p,m in [(4,2),(9,3),(13,4),(24,5)]:
    delta=abs(np.subtract.outer(np.arange(p),np.arange(p)))
    hset=[h for h in range(p) if p-h>m]
    D=np.array([(delta==h)/np.linalg.norm(delta==h) for h in hset])
    coeff=lambda x:np.einsum('hij,ij->h',D,x)
    proj=lambda x:np.einsum('h,hij->ij',coeff(x),D)
    def solve(gs,M,Z,C,A):
        prev=np.zeros_like(Z)
        for g,Mj in zip(gs,M):
            W=A+proj(prev)+proj((Mj-C-prev)@g@g.conj().T)/m
            if Mj is truth:
                err=proj((Z-prev)@(g@g.conj().T/m-np.eye(p)))
                assert np.linalg.norm(W-A-proj(Z)-err)<1e-10
            prev=W
        return prev
    for _ in range(45):
        T=rng.normal(size=p)[delta]
        Z=T/np.linalg.norm(T,2)
        C=np.eye(p)
        truth=C+Z
        A=rng.normal(size=(p,p))
        A=(A+A.T)/(2*p)
        randomg=lambda:(rng.normal(size=(p,m))+1j*rng.normal(size=(p,m)))/np.sqrt(2)
        gs=[randomg() for a in range(3)]
        W=solve(gs,[truth]*3,Z,C,A)
        U=[rng.normal(size=(p,p)) for _ in gs]
        dW=solve(gs,[truth+y for y in U],Z,C,A)-W
        h=np.zeros_like(Z)
        for g,y in zip(gs,U):
            h=h-proj(h@g@g.conj().T)/m+proj(y@g@g.conj().T)/m
        mx=max(mx,np.linalg.norm(h-dW))
        S=rng.normal(size=(p,p))+1j*rng.normal(size=(p,p))
        g=gs[-1]
        q=gs[0]
        left=proj(S@(g@g.conj().T-q@q.conj().T))
        right=proj(S@(g-q)@g.conj().T)+proj(S@q@(g-q).conj().T)
        mx=max(mx,np.linalg.norm(left-right))
        cases+=1
assert mx<1e-9
print('complex center recurrence, derivative and design-difference checks',cases,'max residual',mx)
