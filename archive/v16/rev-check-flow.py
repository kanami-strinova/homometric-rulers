"""Finite linear algebra checks for rev-replicas, rev-flow, rev-star.
They do not verify the rates or integration arguments.
"""
import os
os.environ['OPENBLAS_NUM_THREADS']='1'
os.environ['OMP_NUM_THREADS']='1'
import numpy as np
from collections import Counter

rng = np.random.default_rng(332364)
loops, errors = Counter(), Counter()

def check(key, actual, expected):
    error=float(np.max(np.abs(np.asarray(actual)-np.asarray(expected)),initial=0))
    assert np.isfinite(error) and error<2e-10, (key, error,actual,expected)
    loops[key]+=1
    errors[key]=max(errors[key],error)

def posterior_replicas(p, d):
    b = rng.normal(size=(d,p,p))
    b = (b+b.transpose(0,2,1))/2
    b /= np.linalg.norm(b,ord=2,axis=(1,2))[:,None,None]
    prob=rng.dirichlet(np.ones(d))
    u = rng.normal(size=d)
    ids = np.indices((d,)*6).reshape(6,-1)
    wt = np.prod(prob[ids],axis=0)*(u[ids[0]]-u[ids[1]])*(u[ids[2]]-u[ids[3]])
    tags=b[ids]
    b1,b3=tags[0],tags[2]
    d4=tags[:4].sum(axis=0)-3*tags[4]
    d5=tags[:5].sum(axis=0)-4*tags[5]
    d42=(tags[:4]@tags[:4]).sum(axis=0)-3*tags[4]@tags[4]
    val=lambda mat: wt@np.trace(mat,axis1=1,axis2=2)
    p2=b1@b3
    p3=b1@p2+p2@b3
    p4=b1@b1@p2+b1@p2@b3+p2@b3@b3
    mean=np.einsum('d,dij->ij',prob,b)
    cent=b-mean
    target=prob*(u-prob@u)
    g=np.einsum('d,dij->ij',target,cent)
    k=np.einsum('d,dij,dkl->ijkl',target,cent,cent)
    t=np.einsum('ijkl,jkli',k,k)
    e=prob@np.trace(cent@g@cent@g,axis1=1,axis2=2)
    check('posterior-2',val(p2),np.trace(g@g))
    check('posterior-3',val(-p3+p2@d4),-3*np.trace(g@g@mean))
    check('posterior-4',val(p4-p3@d4-p2@d42+p2@d4@d5),
          4*np.trace(g@g@mean@mean)+2*np.trace(g@mean@g@mean)-2*e+t)

def ridge(p,m):
    s=np.array([1.,-1.,1.,-1.])
    # Projection and all products require only the first two moments of g.
    g=np.array([1.,1.,-1.,-1.])
    prob=(1+s*m)/4
    v=1-m**2
    T=np.sqrt(p)*(s-m)+g
    def remainder(h):
        return h-prob@h-T*(prob@(h*T))/(prob@(T*T))
    r1,r2=remainder(s),remainder(s*T)
    check('ridge-11',prob@(r1*r1),v/(1+p*v))
    check('ridge-12',prob@(r1*r2),-2*np.sqrt(p)*m*v/(1+p*v))
    check('ridge-22',prob@(r2*r2),v+4*m*m*p*v/(1+p*v))
    a=v/(1+p*v)
    c=-2*m*np.sqrt(p)*v/(1+p*v)**2
    assert prob@(remainder(s*(a+c*T))**2)>=16*m**4*p**2*v**3/(1+p*v)**5-1e-13

def star(p,n):
    G=rng.normal(size=(p,n))
    obs=rng.normal(size=(p+n,))
    w=obs[p:]
    t=rng.uniform(.01,.45)
    r2=rng.uniform(.01,.25)
    tau=r2/p
    s=rng.uniform(0,4*n)
    lam=1-t*t*r2
    design=np.vstack((np.sqrt(2*s)*np.eye(p),t*G.T))
    kg=tau*design@design.T+np.diag(np.r_[np.ones(p),lam*np.ones(n)])
    score=np.linalg.solve(kg,obs)
    m0=tau*design.T@score
    check('star-alignment',G.T@m0-t*r2*w,lam*np.hstack(
        (np.sqrt(2*s)*tau*G.T,t*r2*(G.T@G/p-np.eye(n))))@score)
    v=rng.normal(size=(p,))
    v*=.42/np.linalg.norm(v)
    B=np.zeros((p+1,p+1))
    B[1:,0]=v
    B[0,1:]=v
    z=np.vstack((w,G))
    r=np.linalg.solve(np.eye(p+1)+t*B,B@z)
    top=G.T@v-t*(v@v)*w
    lower=np.outer(v,w-t*(G.T@v))
    check('star-score',r,np.vstack((top,lower))/(1-t*t*(v@v)))

if __name__=='__main__':
    for d in (2,3,4):
        for p in (2,3,5):
            for repeat in range(10):
                posterior_replicas(p,d)
    for p in (1,2,10,1000,10000):
        for m in np.linspace(-.99999,.99999,41):
            ridge(p,m)
    for p in (3,9,25,87):
        for n in (1,3,10):
            for repeat in range(12):
                star(p,n)
    print(dict(sorted(loops.items())))
    print(dict(sorted(errors.items())))
