"""Finite design algebra checks. These do not prove a statistical risk bound.
Run Python 3 with NumPy. The normalized covariance designs below are
deterministic near-isometries with random complex perturbations.
"""
from itertools import product
import numpy as np
from math import sqrt

rng = np.random.default_rng(38528546)

def op(M):
    return np.linalg.norm(M,2) if M.size else 0.

def clip(M,t):
    eig,U=np.linalg.eigh(M)
    return (U*np.clip(eig,-t,t))@U.T

def split(points,m,t,b,l,check=True):
    S=points
    d=len(m)
    W=sum(1/np.maximum(m[:max(0,d-t+1)],l))
    levels=[]
    for stage in range(3):
        h=np.abs(S[:,None]-S)
        cost=np.sum((h<=d-t)/m[h],axis=1)
        high=cost>b
        if check:
            upper=2*d/b if stage==0 else 4*l*W/b+8*len(S)*W/b**2
            assert high.sum()<=upper+1e-8
        levels.append((S,S[~high]))
        S=S[high]
    return levels,S

def exhaustive():
    count=calls=0
    for d in range(2,13):
        for z in product(range(2),repeat=d-2):
            pts=np.flatnonzero((1,)+z+(1,))
            m=np.bincount(np.abs(pts[:,None]-pts).ravel(),minlength=d)
            if min(m)==0:
                continue
            m[1:]//=2
            count+=1
            for t in range(d+2):
                for b,l in ((.9,2),(2.51,4),(6.28,8)):
                    split(pts,m,t,b,l)
                    calls+=1
    print('rulers',count,'three-layer recurrences',calls)

def columns(B):
    return B.reshape(len(B),-1).T

def designs():
    trials=nonzero=full_layers=0
    largestH=largest_error=0.
    d=25
    h=np.arange(d)
    for z in range(400):
        pts=np.unique(np.r_[0,1,d-1,d-2,np.flatnonzero(rng.random(d)<.63)])
        dist=np.abs(pts[:,None]-pts)
        c=np.bincount(dist.ravel(),minlength=d)
        if min(c)==0:
            continue
        m=c.copy()
        m[1:]//=2
        t=int(rng.integers(3,7))
        b=rng.uniform(1.6,5.8)
        F=10**rng.uniform(0,8)
        levels,S=split(pts,m,t,b,3.7)
        full_layers+=all(len(L)>0 for _,L in levels)
        Ltrue=[]
        Lexpect=[]
        def basis(rows,cols):
            dif=np.abs(rows[:,None]-cols)
            return (dif[None,:,:]==h[:,None,None])/np.sqrt(c[:,None,None])
        for side in (0,1):
            def window(R):
                return R[R>=t-1] if side else R[R<=d-t]
            for R,L in levels:
                T=window(R)
                if len(T)==0 or len(window(L))==0:
                    continue
                B=basis(window(L),T)
                p=len(T)
                noise=rng.normal(size=(p,p))+1j*rng.normal(size=(p,p))
                G=np.eye(p)+noise/(80*sqrt(F)*op(noise))
                Ltrue.append(columns(B@G))
                Lexpect.append(columns(B))
        HR=columns(basis(S,S))*(h<=d-t)
        M=np.vstack(Ltrue+[HR])
        M0=np.vstack(Lexpect+[HR])
        I=h<=d-2*t
        J=(~I)&(h<=d-t)
        gram=M.conj().T@M
        gram0=M0.T@M0
        assert np.min(np.diag(gram0)[I])>=.5-1e-9
        assert op(gram0-np.diag(np.diag(gram0)))<1e-12
        assert op(gram-gram0)<=1/(8*sqrt(F))

        R=np.linalg.pinv(M[:,I])
        H=R@(M*J)
        assert op(R)<=2+1e-9 and sqrt(F)*op(H)<=.5+1e-9
        nonzero+=op(H)>1e-11
        largestH=max(largestH,sqrt(F)*op(H))
        # Apply the two coordinates of the joint normalized design.
        out=R@M-(sqrt(F)*H)@(np.eye(d)/sqrt(F))
        err=op(out-np.eye(d)[I])
        assert err<1e-9
        largest_error=max(largest_error,err)
        trials+=1
    print('window designs',trials,'nonzero leakage',nonzero,
          'all three layers active',full_layers)
    print('max sqrt(F)*norm(H)',format(largestH,'.5g'),
          'max operator residual', format(largest_error,'.5g'))

def projection_check():
    triggers=0
    worst=0.
    for d in (32,64,128):
        ix=np.arange(d)
        dist=np.abs(ix[:,None]-ix)
        for _ in range(20):
            delta=rng.normal(size=d)
            T=delta[dist]
            T=T/op(T)
            # Select positive entries for J and a few near lags for F.
            J=(T>0)*(dist>d//16)*T
            F=(dist<=d//16)*T
            N=T-J-F
            U=1.1*F
            radius=1+op(U-F)
            W=clip(J+U,radius)
            triggers+=op(J+U)>radius+1e-9
            worst=max(worst,np.linalg.norm(T-W-(F-U))/np.linalg.norm(N))
            assert worst<=1+1e-9
    print('clipping active',triggers,'of 60, max projection ratio',format(worst,'.5g'))
    assert triggers>0

if __name__=='__main__':
    exhaustive()
    designs()
    projection_check()
