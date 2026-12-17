"""Independent finite tests for the new estimates. Requires numpy.
The experiments test identities, not statistical minimax optimality.
"""
import numpy as np
from math import comb, log, exp
from checks import tables, counts

def local_gram():
    cases = 0
    for d in range(2,17):
        for A,B in tables(d):
            m=counts(A)
            ah=m*np.where(np.arange(d)==0,1,2)
            for bb in [B,A]:
                dif=abs(bb[:,None]-bb)
                M=np.eye(d)[dif].transpose(2,0,1)/np.sqrt(ah)[:,None,None]
                dist=abs(np.arange(d)[:,None]-np.arange(d))
                start=np.maximum.accumulate(np.where(np.diff(bb,prepend=-2)>1,bb,-1))
                dep=1+bb-start
                for a,r in [(-.5,1.e-7),(.5,.001),(-.45,.1),(.2,.2),(0.,1.)]:
                    C=(1+.75*r)*np.eye(len(bb))+a*(dif==1)
                    W=np.linalg.inv(np.linalg.cholesky(C))
                    L=(W@M@W.T).reshape((d,-1)).T
                    H=((1+r)/(1-2*abs(a)+r))**.5
                    t=abs(a)/(1+.75*r)
                    z=(1-4*t*t)**.5
                    xi=2*t/(1+z)
                    major=xi**dif*(1-xi**(2*np.minimum.outer(dep,dep)))/z/(1+.75*r)
                    assert np.max(abs(np.linalg.inv(C))-major)<1e-8
                    f=np.minimum(1.,m/H)
                    upper=H**3*np.exp(-.4*dist/H)*np.outer(f,f)*np.sqrt(np.minimum.outer(m,m)/np.maximum.outer(m,m))
                    assert np.max(abs(L.T@L)/upper)<512
                    cases+=1
    print('Half-line kernel and Gram envelope tests:',cases)

def constructions():
    # Scaled instances of the deterministic architecture. q and b set independently.
    cases=0
    for b in [3,4,8,12]:
        q=1024*b*b
        D=6*q
        x=3*q//2+100*b*np.arange(1,b+1)
        E=4*q+np.arange(1,b+1,2)
        c=np.arange(1,1+len(E))
        u=np.zeros(D)
        u[:q-4*b]=1
        u[2*q+4*b:4*q-4*b]=1
        u[5*q+4*b:]=1
        u[x]=1
        for e,k in zip(E,c): u[x[k:]+e]=0
        assert not np.array_equal(u,u[::-1])
        v=np.zeros_like(u)
        def acf(a):
            size=1<<(2*len(a)-1).bit_length()
            b=np.fft.irfft(abs(np.fft.rfft(a,size))**2,size)[:len(a)]
            assert abs(b-np.round(b)).max()<1e-5
            return np.round(b).astype(np.int64)
        base=acf(u)
        assert np.array_equal(base[E],c)
        h=np.setdiff1d(np.arange(4*q-32*b,4*q+32*b+1),E)
        assert base[h].min()>=b
        A=np.r_[u,u,v,u]
        B=np.r_[u,v,u,u]
        assert not np.array_equal(A,B[::-1])
        m=acf(A)
        assert min(m)>0 and np.array_equal(m,acf(B))
        assert np.array_equal(m[3*D+E],c)
        co=[3,1,1,1,0]
        for t in range(4):
            assert np.array_equal(m[t*D:(t+1)*D],co[t]*base+co[t+1]*np.r_[0,base[:0:-1]])
        assert (1./m).sum()-(1./c).sum() < 30*log(D)
        cases+=1
    print('Deterministic construction checks:',cases,'largest ambient dimension',len(A))

if __name__=='__main__':
    local_gram()
    constructions()
    print('PASS. Finite identities and bounds only.')
