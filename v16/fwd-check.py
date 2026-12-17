"""Finite checks for fwd-cubic, fwd-rectangular, and rev-eta. Python 3 with NumPy."""
from itertools import product, combinations
import numpy as np
from math import sqrt, ceil

rng = np.random.default_rng(210734001)
max_abs = {}
counts = {}

def same(a, b, key, tol=2e-10):
    err = float(np.max(np.abs(a-b), initial=0))
    assert np.isfinite(err) and err < tol, (key,err)
    max_abs[key] = max(max_abs.get(key,0), err)
    counts[key] = counts.get(key,0) + 1

def norm(a):
    return float(np.linalg.norm(a,2))

def cn(shape):
    return (rng.normal(size=shape)+1j*rng.normal(size=shape))/sqrt(2)

def lag_matrices(points):
    points=np.asarray(points)
    dist = np.abs(points[:,None]-points)
    d = int(dist.max())+1
    c = np.bincount(dist.ravel(),minlength=d)
    if np.any(c==0):
        return
    mats=(dist[None,:,:]==np.arange(d)[:,None,None])/np.sqrt(c[:,None,None])
    m=c.copy()
    m[1:]//=2
    return mats,m

def adj(a):
    return a.conj().swapaxes(-2,-1)

def step(G,B,Z,A,l):
    m=G.shape[1]
    R=G@adj(G)/m
    gram=np.einsum('hab,kab->hk',(B@G).conj(),B@G)/m
    H=np.linalg.inv(gram)
    Q=lambda X: np.einsum('hab,ab->h',B,X)
    T=lambda z: np.einsum('h,hab->ab',z,B)
    W=A+T(H@(Q((Z-A)@R)+l))
    S=Z-W
    same(Q(S@R),-l,'normal')
    return W,H

def cubic():
    for p in (3,4,6,9):
        for m in (2,5,9):
            for run in range(4):
                B=lag_matrices(np.arange(p))[0][:1+run%(p-1)]
                h=len(B)
                A=rng.normal(size=(p,p)); A=A+A.T
                Z=rng.normal(size=(p,p)); Z=Z+Z.T
                l=rng.normal(size=h)
                G=cn((p,m))
                Q=lambda X: np.einsum('hab,ab->h',B,X)
                T=lambda z: np.einsum('h,hab->ab',z,B)
                W,H=step(G,B,Z,A,l)
                S=Z-W
                G0=cn((p,m)); W0,_=step(G0,B,Z,A,l)
                R=G@adj(G)/m
                delta=R-G0@adj(G0)/m
                same(W-W0,T(H@Q((Z-W0)@delta)),'two_designs')
                V=cn((p,m))
                ep=5e-6
                Wp,_=step(G+ep*V,B,Z,A,l)
                Wm,_=step(G-ep*V,B,Z,A,l)
                same((Wp-Wm)/(2*ep),T(H@Q(S@(V@adj(G)+G@adj(V))/m)),'center_derivative',2e-6)
                # Equation (7) before Gaussian integration. No finite-difference substitution.
                C=np.einsum('jh,jab->hab',H,B)
                direct=np.zeros_like(C)
                for i,a in product(range(p),range(m)):
                    dR=np.zeros_like(R)
                    dR[i]=G[:,a].conj()/m
                    dGram=np.einsum('jab,kab->jk',B,B@dR)
                    dC=np.einsum('jh,jab->hab',-H@dGram@H,B)
                    direct[:,:,i]+=dC@G[:,a]/m
                L=np.sum(C@R@B,axis=0)
                same(direct,-L@C/m,'stein_contraction')
                same(L,adj(L),'stein_symmetry')
                assert np.linalg.eigvalsh(L).min()>-1e-8

def slot_matrix(U,f,r,k,slot):
    n=f*r**k
    dims=(f,)+(r,)*k
    inds=np.arange(n).reshape(dims)
    perm=(0,slot)+tuple(i for i in range(1,k+1) if i!=slot)
    v=np.transpose(inds,perm).ravel()
    P=np.empty((n,n))
    P[np.ix_(v,v)]=np.kron(U,np.eye(r**(k-1)))
    return P

def slots():
    for f,r,d in ((2,2,3),(3,2,5),(2,3,4)):
        for run in range(3):
            A=rng.normal(size=(d,f,r))
            A/=norm(A.reshape(d,-1))
            b=max(1,norm(np.sum(A@adj(A),axis=0)))
            c=max(1,norm(np.sum(adj(A)@A,axis=0)))
            K=np.einsum('hai,hdj->ajdi',A,A).reshape(f*r,f*r)
            pt=lambda V: V.reshape(f,-1,f,V.shape[0]//f).transpose(2,1,0,3).reshape(V.shape)
            for power in (1,2):
                U=K if power==1 else K@K
                assert norm(pt(U))<=b**(power-1)+1e-10
                for k in (2,3,4):
                    P=[slot_matrix(U,f,r,k,i) for i in range(1,k+1)]
                    W=np.linalg.multi_dot(P)
                    same(pt(W),np.linalg.multi_dot([pt(Y) for Y in P[::-1]]),'partial_transpose_reverse')
                    assert norm(W)<=c*b**((power-1)*k)+1e-9
                    # The 4th power expansion by equality type, with all 6 pairs.
                    if k==4:
                        S=sum(P);D=sum(Y@Y for Y in P)
                        eq1=3*(D@S@S+S@D@S+S@S@D)/3
                        eq1+=sum(Y@S@Y@S + S@Y@S@Y + Y@S@S@Y for Y in P)
                        eq2=D@D+sum(Y@D@Y for Y in P)+sum(Y@Z@Y@Z for Y in P for Z in P)
                        eq3=sum(Y@Y@Y@S+Y@Y@S@Y+Y@S@Y@Y+S@Y@Y@Y for Y in P)
                        eq4=sum(Y@Y@Y@Y for Y in P)
                        dist=sum(np.linalg.multi_dot([P[i] for i in t]) for t in product(range(4),repeat=4) if len(set(t))==4)
                        same(S@S@S@S-eq1+eq2+2*eq3-6*eq4,dist,'fourth_mobius')

def eta():
    nobj=0
    ngroup=0
    for d in range(2,11):
        for subset in product(range(2),repeat=d-2):
            pts=np.array([0]+[i+1 for i,s in enumerate(subset) if s]+[d-1])
            result=lag_matrices(pts)
            if result is None: continue
            mats,m=result
            p=len(pts);eye=np.eye(p)
            nobj+=1
            dist=np.abs(pts[:,None]-pts)
            for a,r in ((0.,1.),(-.25,.2),(-.49,.01),(-.5,.125),(-.5,1e-4)):
                H=sqrt((1+r)/(1+2*a+r))
                M=ceil(H)
                C=(1+r/2)*eye+a*(dist==1)
                W=np.linalg.inv(C)
                e,q=np.linalg.eigh(C)
                Wh=(q/np.sqrt(e)[None,:])@q.T
                same(Wh@Wh,W,'inverse_sqrt')
                vals=rng.normal(size=d)
                mfull=np.abs(np.arange(d)[:,None]-np.arange(d))
                vals*=r/norm(vals[mfull])
                grouping={}
                for h in range(d):
                    grouping.setdefault(min(h%M,(-h)%M),[]).append(h)
                joined=np.zeros((d,d))
                for J in grouping.values():
                    ngroup+=1
                    delta=np.where(np.isin(np.arange(d),J),vals,0)
                    assert norm(delta[mfull])<=2*r*(1+1e-8)
                    joined+=delta[mfull]
                    nums=np.sum(np.isin(dist,J)/m[dist],axis=1)
                    P=np.diag((nums<=1/H).astype(float))
                    Pp=eye-P
                    A=P@mats[J]@(P+2*Pp)
                    B=Pp@mats[J]@Pp
                    M1=(Wh@A@Wh)/H**1.5
                    B1=(Wh@B@Wh)/H**1.5
                    same((M1+adj(M1))/2+B1,Wh@mats[J]@Wh/H**1.5,'eta_split')
                    R=np.sum(B@W@B,axis=0)
                    K=np.sum(B1@B1,axis=0)
                    same(K,Wh@R@Wh/H**3,'eta_gram')
                    assert norm(K)<=np.max(np.sum(W@R,axis=1))/H**3+1e-10
                    gram1=np.einsum('hij,kij->hk',M1,M1)
                    gram2=np.einsum('hij,kij->hk',A,W@A@W)/H**3
                    same(gram1,gram2,'eta_cross_gram')
                assert norm(joined)/(16*H**1.5)<=r/4+1e-10
    print('complete rulers',nobj,'group instances',ngroup)
if __name__=='__main__':
    cubic()
    slots()
    eta()
    for key in sorted(counts):
        print(key,counts[key],'maximum absolute residual',format(max_abs[key],'.4g'))
