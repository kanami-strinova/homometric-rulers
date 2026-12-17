"""Finite checks for pairing.md and obstruction.md. Python 3 + numpy."""
import itertools
import numpy as np

rng = np.random.default_rng(145701006)
def counts(a):
    size=1<<(2*len(a)-1).bit_length()
    x=np.fft.rfft(a,n=size)
    y=np.fft.irfft(x*x.conj(),n=size)[:len(a)]
    assert np.max(np.abs(y-y.round()))<1e-3
    return y.round().astype(np.int64)

def pair():
    cases=0
    max_ratios=[0.0]*4
    for d in range(3,18):
        for _ in range(12):
            B=np.arange(d)[rng.random(d)>.28]
            B=np.unique(np.r_[B,0,d-1])
            m=np.bincount(abs(np.subtract.outer(B,B)).ravel(),minlength=d)
            if m.min()==0: continue
            a=m
            H=float(rng.uniform(1.2,9))
            r=.2/H**2
            rho=(1+r)*(1-H**-2)/2
            C=np.eye(len(B))*(1+3*r/4)-rho*(np.abs(np.subtract.outer(B,B))==1)
            lam,Q=np.linalg.eigh(C)
            W=(Q/np.sqrt(lam))@Q.T
            step=rng.integers(1,d,size=d)
            gamma=np.zeros(d)
            X=np.zeros(4*d+1)
            F=np.eye(d)
            slots=np.arange(-2*d,2*d+1)
            for h,k in enumerate(step):
                b=np.union1d(B,B-k)
                gamma[h]=(np.abs(np.subtract.outer(b,b))==h).sum()/m[h]
                for g in ({-h,h}):
                    for y in (g+k,g-k):
                        if 0<=y<d: F[y,h]-=.5
                    X+=k**2*gamma[h]*np.maximum(k-abs(slots-g),0)
            assert np.min(np.diag(F))>=.5
            def whiten(F):
                return np.stack([(W@F[np.abs(np.subtract.outer(B,B)),i]@W).ravel()/np.sqrt(a[i]) for i in range(d)],axis=1)
            L=whiten(F)
            op=np.linalg.norm(L,2)**2
            assert op<=4*X.max()+1e-10
            assert (L**2).sum()<=8*np.sum(step**3*gamma)+1e-10
            max_ratios[0]=max(max_ratios[0],op/(4*X.max()))
            max_ratios[1]=max(max_ratios[1],(L**2).sum()/(8*np.sum(step**3*gamma)))
            F=np.eye(d)
            buckets={}
            for h in range(1,d):
                buckets.setdefault((int(h/H),int(a[h]//2).bit_length()),[]).append(h)
            for v in buckets.values():
                for h,k in zip(v[::2],v[1::2]):
                    F[k,h]=F[h,k]=-1
            max_ratios[2]=max(max_ratios[2],np.linalg.norm(whiten(F),2)**2/H**3)
            theta=np.arange(2*d)*np.pi/d
            M=np.cos(np.outer(theta,np.arange(d)))
            G=F*(M.T@M/len(M))
            assert np.max(abs(G-np.diag(np.r_[1,.5*np.ones(d-1)])))<1e-10
            # Formula (7) in obstruction.md, arbitrary signed F with all rows.
            F=rng.normal(size=(d,d))
            s=int(rng.integers(1,d-1))
            z=rng.normal(size=d)
            z[:s+1]=0
            theta=np.arange(4*d)*np.pi/(2*d)
            M=np.cos(np.outer(theta,np.arange(d)))
            q=(d-np.arange(d))/d
            a1=2*np.mean(np.cos(s*theta)*np.sum((M*(F.diagonal()*z)@F.T)*(M*(q*np.r_[1,2*np.ones(d-1)])),axis=1))
            a2=sum(z[h]*F[h,h]*sum(q[k]*F[k,h] for k in [h-s,h+s] if k<d) for h in range(s+1,d))
            assert abs(a1-a2)<1e-10
            max_ratios[3]=max(max_ratios[3],abs(a1-a2))
            cases+=1
    print("Random exact-formula checks (floating point), cases =",cases)
    print("max observed [Lambda/(4 Xi), HS^2/(8 sum), paired Lambda/H^3, abs angular error] =",max_ratios)

def families():
    test=[]
    for p in (8,11,15,21): test.append((p,[0]))
    for t in (1,2,3):
        p=100*3**t
        vals=[p//5+sum(a*3**i for i,a in enumerate(bits)) for bits in itertools.product(range(2),repeat=t)]
        test.append((p,sorted({x for v in vals for x in (v,p-v)})))
    sizes=[]
    out=[]
    for p,E in test:
        W=4
        N=12*W**2 # smaller absolute constant than in the asymptotic family
        D=N*p
        B=np.zeros((N,p),dtype=np.int8)
        B[:N//2,0]=1
        B[N//2:]=1
        B[N//2:,E]=0
        B[:W]=1
        B[3*N//4:3*N//4+W]=1
        B[-1]=1
        R=B.ravel()
        A=np.r_[R,R,0*R,R]
        B=np.r_[R,0*R,R,R]
        assert not np.array_equal(B,A) and not np.array_equal(A,B[::-1])
        m=counts(B)
        assert np.array_equal(m,counts(A)) and m.min()>=1
        idx=np.arange(4*D)
        bad=np.isin(idx%p,E)
        nb=np.maximum(np.r_[m[1:],0],np.r_[0,m[:-1]])
        ratio=(nb[~bad]/m[~bad]).max()/p
        assert ratio<=20
        if E==[0]:
            v=m[::p]
            c=max((v[1:]/v[:-1]).max(),(v[:-1]/v[1:]).max())
            assert c<=30
        else:
            e=set(E)
            assert not any((2*x-y)%p in e for x in e for y in e if x!=y)
            v=m.reshape(-1,p)[:,E]
            c=(v.max(axis=1)/v.min(axis=1)).max()
            assert c<=20
        I=3*D+3*N*p//4+np.array(E)
        assert (m[I]>=p*W/2).all() and (m[I]<=4*p*W).all()
        sizes.append(4*D)
        out.append((p,len(E),round(float(c),6),round(float(ratio),6)))
    print("Two finite families: d =",sizes)
    print("[p, |E|, max rare-group factor, max regular adjacent factor/p] =",out)

def obstruction():
    for b in (8,12,16,24):
        M=2*b
        q=1000*b*M
        D=6*q
        R=np.zeros(D,dtype=np.int8)
        R[:q-4*b]=1
        R[2*q+4*b:4*q-4*b]=1
        R[5*q+4*b:]=1
        x=3*q//2+100*b*np.arange(1,M+1)
        V=3*q//2+np.arange(4*b)
        R[V]=1
        R[x]=1
        j=np.arange(1,b+1)
        E=rng.random(b)<.5
        R[(x[:,None]+4*q+j[E]).ravel()]=0
        m=counts(R)
        assert m.min()>0
        assert np.array_equal(m[4*q+j],4*b+M*(~E))
        assert R[(V[:,None]+4*q+j).ravel()].min()==1
        assert not np.array_equal(R,R[::-1])
    print("Reduced count-template tests passed for b = 8, 12, 16, 24.")

if __name__=="__main__":
    pair()
    families()
    obstruction()
