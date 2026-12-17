"""Deterministic small checks for global.md. Requires NumPy."""
import numpy as np
from itertools import combinations
rng=np.random.default_rng(202614)
count=0
cores=0
mixed=0
maxerr=0.
for d in range(2,13):
    for bits in range(2**(d-2)):
        pts=np.array([0]+[i for i in range(1,d-1) if bits & (1<<(i-1))]+[d-1])
        dist=np.abs(pts[:,None]-pts)
        p=len(pts)
        m=np.bincount(dist[np.triu_indices(p)],minlength=d)
        if np.min(m)==0:
            continue
        w=np.sum(1./m[dist],axis=1)
        assert abs(w.sum()-(2*d-1))<1e-9
        count+=1
        for c in [0.8,1.,1.2]:
            H=w>c*w.mean()
            L=~H
            dd=dist[H,:][:,H]
            mh=np.bincount(dd[np.triu_indices(len(dd))],minlength=d)
            J=(2*mh>=m)
            I=~J
            C=m.copy()
            C[1:]*=2
            AA=(dist[L,:,None]==np.arange(d)).transpose(2,0,1)/np.sqrt(C[:,None,None])
            M=np.einsum('ikl,jkl->ij',AA,AA)
            assert np.all(np.diag(M)[I]>=.25-1e-10)
            assert np.linalg.norm(M-np.diag(np.diag(M)))<1e-10
            if L.any():
                assert np.linalg.norm(np.einsum('hik,hjk->ij',AA,AA),2) <= w[L].max()+1e-9
            for threshold in (0.9,1.,1.9,2.9):
                P=mh>threshold
                assert (mh[P]/m[P]).sum()<=H.sum()**2/threshold+1e-9
            cores+=1
            if not (I.any() and J.any() and L.any()):continue
            mixed+=1
            g=(rng.normal(size=(p,36))+1j*rng.normal(size=(p,36)))/np.sqrt(2)
            R=(AA@g).reshape(d,-1).T
            Rinv=np.linalg.pinv(R[:,I])
            assert np.linalg.norm(Rinv@R[:,I]-np.eye(I.sum()))<1e-8
            x=rng.normal(size=d)
            err=np.linalg.norm(Rinv@R@x-x[I]-Rinv@R[:,J]@x[J])
            maxerr=max(maxerr,err)
assert maxerr<1e-8
print('complete rulers d=2..12',count,'row partitions',cores,'mixed designs',mixed,'max leakage identity residual',maxerr)
# Scaled power checks do not estimate the constants in the theorems.
for j in range(2,200):
    d=j**10
    n=j**4
    p=j**8
    assert d*d==n**5 and p==n*n and n*p*p==d*d
print('integer boundary checks',198)
