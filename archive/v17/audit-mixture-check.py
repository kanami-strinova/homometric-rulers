"""Independent consistency checks. No asymptotic or originality inference."""
from random import Random
import numpy as np

def coarse():
    H=188
    x=H//4
    e=2*H//3
    es=(e,e+5)
    ban={b+t for b in es for t in (0,1)}
    blocked={H-1-b-r for b in es for r in range(-3,3)}
    special={x} | {x+b for b in ban}
    C=special|{0,H-1}
    order=sorted(set(range(H))-blocked-C)
    Random(0).shuffle(order)
    for i in order:
        if all(i-b not in C and i+b not in C for b in ban): C.add(i)
    for b in ban:
        assert {i for i in C if i+b in C}=={x}
    O=C-special
    assert {i-j for i in O for j in O if i>=j}==set(range(H))-ban
    return H,x,es,C

def count_check():
    H,x,es,C=coarse()
    cases=lags=inner=0
    for U in range(3,9):
        # Enumerate admissible residues for d=j^8 mod 4, and the
        # additional residues 2 and 3 to stress the final base point.
        low=set(range(U))-{1} if U>=4 else set(range(U))
        assert {a-b for a in low for b in low if a>=b}==set(range(U))
        full={0}|{x+b+t for b in es for t in (0,1)}
        for rho in range(1,U+1):
            ordinary={4*U*i+4*b for i in C-full-{x,H-1} for b in low}
            dense={4*(U*i+b) for i in full for b in range(U)}
            left={4*(U*x+b) for b in range(rho)}
            first=ordinary|dense|left
            for rem in range(4*U):
                d=4*U*(H+1)+rem
                last=d-4
                tail=set(range(4*U*(H-1),last-(last%4),4))|{last}
                bases=first|tail
                A={p+k for p in bases for k in (0,1,3)}
                B={p+k for p in bases for k in (0,2,3)}
                assert len(A)==len(B)==3*len(bases) and max(A)==max(B)==d-1
                assert A!=B and A!={d-1-y for y in B}
                aa=sum(1<<a for a in A)
                bb=sum(1<<b for b in B)
                for s in range(d):
                    ma=(aa&(aa>>s)).bit_count()
                    mb=(bb&(bb>>s)).bit_count()
                    assert ma==mb and ma>0
                for b in es:
                    for s in range(4*U*b,4*U*(b+1)+1):
                        assert (aa&(aa>>s)).bit_count()==(2+(s%4==0))*rho
                        inner+=1
                cases+=1;lags+=d
    print("Nonmirror pairs, all lags, in-band counts checked:",cases,lags,inner)

def frequency_check():
    # Random interior evaluation, including every wavenumber from both
    # band boundaries. Check aliasing and the lower bound Gram identity.
    rng=np.random.default_rng(4673)
    worst=0.
    smallest=1.
    for U in range(3,36):
        H=12*U+1
        b=np.array([1,2,9,10])
        L=4*U
        labels=np.arange(1,(U-1)//2+1)
        shifts=np.arange(-(U//2), (U+1)//2)
        W=(1-abs(shifts[:,None]/U))*np.cos((2*np.pi/U)*np.outer(shifts,labels))/U
        smallest=min(smallest,8*U*np.linalg.eigvalsh(W.T@W).min())
        a=(rng.normal(size=L+1)+1j*rng.normal(size=L+1))/np.sqrt(L+1)
        for trial in range(4):
            ang=rng.uniform(low=-np.pi, high=np.pi)
            pts=(ang+2*np.pi*np.arange(H))/H
            def F(M):
                return M*(np.sinc(M*pts/(2*np.pi))/np.sinc(pts/(2*np.pi)))**2
            V=2*F(2*L)-F(L)
            assert abs(V).mean()<=3+1.e-10
            vec=np.polynomial.polynomial.polyval(np.exp(1j*pts),a)
            got=np.exp(1j*np.outer(b*H,pts))@(vec*V/H)
            worst=max(worst,max(abs(got-a.sum()*np.exp(1j*b*ang))))
    assert worst<1e-9 and smallest>1-1e-10
    print("Max extraction error, min 8U times restricted Gram eigenvalue:",worst,smallest)

def entropy_check():
    # The laws are continuous and uniform within each unit cell. The
    # references are uniform on different consecutive runs of cells.
    rng=np.random.default_rng(4731)
    worst=0.
    for rep in range(200):
        p=rng.dirichlet(np.ones(18))
        lam=rng.dirichlet(np.ones(8))
        grid=np.arange(len(p))
        Q=np.ones((len(p),len(lam)))
        for j in range(1,len(lam)):
            a,b=sorted(rng.integers(len(p),size=2))
            Q[:,j]=(a<=grid)&(grid<=b)
        Q/=Q.sum(0)
        z=np.sqrt(Q/p[:,None])
        c=z@lam
        opt=lam[None,:]*z/c[:,None]
        for ker in (opt,.3*opt+.7*Q/Q.sum(1,keepdims=True)):
            def kl(u,v):
                ok=u>0
                return (u[ok]*np.log(u[ok]/v[ok])).sum()
            joint=ker*p[:,None]
            actual=kl(joint,p[:,None]*lam[None,:])+kl(joint,Q*lam[None,:])
            expected=-2*p@np.log(c)+2*kl(joint,p[:,None]*opt)
            worst=max(worst,abs(actual-expected))
    assert worst<1e-11
    print("Max residual for the entropy variational identity:",worst)
def thirds_check():
    from itertools import product
    from scipy.special import ndtr
    words=list(product(range(4),repeat=3))
    centers=np.eye(4,dtype=int)[np.array(words)].reshape(len(words),-1)
    sums=(2*centers[:,None,:]+centers[None,:,:]).reshape(len(words)**2,-1)
    assert len(np.unique(sums,axis=0))==len(words)**2
    # Distinct integer points, all with equal coordinate sum, so the
    # minimum squared separation is at least 2 before division by 3.
    assert np.ptp(sums.sum(1))==0
    # Also test (2) with independent Gaussians, using smaller axis-aligned
    # boxes in each row instead of Euclidean balls; widths below 1/3.
    rng=np.random.default_rng(8891)
    largest=0.
    for i in range(400):
        mean=centers[i%len(centers)]+rng.normal(scale=.04,size=12)
        sd=np.exp(rng.uniform(-4.,1.))
        prob=ndtr((centers+.15-mean)/sd)-ndtr((centers-.15-mean)/sd)
        z=np.sqrt(prob.prod(axis=1)).sum()
        largest=max(largest,z)
        assert z<=1+1e-12
    print("Ordered thirds, Gaussian reference laws, maximum root sum:",len(sums),400,largest)

if __name__=="__main__":
    thirds_check()
    frequency_check()
    entropy_check()
    count_check()
