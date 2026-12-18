"""Finite checks of rev-parity, rev-ruler, rev-alternation and rev-many.
Python 3.10+ and NumPy.  These check identities and small constructions, not
the asymptotic codebook probabilities or the minimax bounds.
"""
import os
os.environ['OPENBLAS_NUM_THREADS']='1'
os.environ['OMP_NUM_THREADS']='1'
import itertools
import math
from collections import Counter
import numpy as np

rng=np.random.default_rng(20261217713)
loops,errors=Counter(),Counter()

def close(key,x,y):
    e=float(np.max(np.abs(np.asarray(x)-np.asarray(y)),initial=0))
    assert np.isfinite(e) and e < 2e-9, (key,e)
    loops[key]+=1
    errors[key]=max(errors[key],e)

def ortho(k,sign):
    u,_,v=np.linalg.svd(rng.normal(size=(k,k)))
    mat=u@v
    mat[:,0]*=np.sign(np.linalg.det(mat))*sign
    return mat

def code_checks():
    for k in (4,6,8,10):
        for n in range(1,k):
            for _ in range(6):
                x,y=rng.normal(size=(2,k,n))
                o=ortho(k,1)
                u=np.linalg.qr(x,mode="complete")[0][:,-1]
                op=(np.eye(k)-2*np.outer(u,u))@o
                close('det-flip',np.linalg.det(op),-1)
                close('rank-test',np.sum(x*(o@y)),np.sum(x*(op@y)))
                t=rng.uniform(.0001,.24)
                cov=np.block([[np.eye(k),t*o],[t*o.T,np.eye(k)]])
                second=np.linalg.slogdet(cov)[1]+.5*np.linalg.slogdet(
                    2*np.linalg.inv(cov)-np.eye(2*k))[1]
                close('likelihood',-n*second,-n*k*np.log(1-t*t))
    for k,d in ((4,5),(6,3)):
        q=16
        group=np.arange(d)%2
        walsh=np.array([[1]*q,[1,-1]*(q//2)])
        words=np.asarray([[ortho(k,w) for w in walsh[v]] for v in group])
        for v in (0,1):
            coeff=[]
            idx=[]
            for row in itertools.product(range(d),repeat=k):
                mat=np.stack([words[w,:,:,j] for j,w in enumerate(row)],axis=-1)
                sig=(walsh[v]@np.linalg.det(mat))/q
                if len(set(row))==1:
                    close('pure-walsh',sig,int(v==group[row[0]]))
                    continue
                # Exact sign cancellation at one block of each mixed product.
                j=next(a for a in range(k) if row[a]!=row[0])
                moved=words[row[0],0].copy()
                moved[:,[0,j]]*=-1
                new=mat[0].copy()
                new[:,0]=moved[:,0]
                close('mixed-preserve',np.linalg.det(moved),
                      np.linalg.det(words[row[0],0]))
                close('mixed-cancel',np.linalg.det(new),-np.linalg.det(mat[0]))
                idx.append(row)
                coeff.append(sig)
            ix,co=np.asarray(idx),np.asarray(coeff)
            for _ in range(12):
                a=rng.normal(size=d)
                a/=np.sum(abs(a))
                point=np.einsum('r,raij->aij',a,words)
                truth=(walsh[v]@np.linalg.det(point))/q
                pure=np.sum(a[group==v]**k)
                close('convex-walsh',truth,pure+co@np.prod(a[ix],axis=1))
                assert abs(truth-pure)<=np.max(abs(co))+1e-12

def grid_base(spec,r):
    """The explicit arithmetic progression and two-small-block repair."""
    assert r%3==1
    h=r*r
    p=max(w for _,_,w in spec)
    stride=16*p*(1+sum(a*b for a,b,_ in spec))
    offset=0
    special={}
    planted=set()
    maps=[]
    for j,(a,b,w) in enumerate(spec):
        start=h//4+j*stride
        x=[start+4*p*u for u in range(a)]
        y=[start+2*h//3+4*p*(offset+a-1+a*v) for v in range(b)]
        for pt in x+y:
            planted.update(range(pt,pt+w))
        maps.append((x,y))
        for left,right in itertools.product(x,y):
            for z in range(1-w,w):
                lag=right-left+z
                assert lag not in special and lag%r not in (0,r-1)
                special[lag]={(left+i,right+i+z) for i in range(w) if 0<=i+z<w}
        offset+=a*b
    old=planted|set(range(r))|{h-1}
    banned=set()
    def ban(pts):
        for u in pts:
            for s in special:
                banned.add(u-s)
                banned.add(u+s)
    ban(old)
    dropped=[v for v in range(r,h,r) if v in banned]
    old.update(set(range(r,h,r))-set(dropped))
    ban(old)
    gaps=[]
    for v in dropped:
        residue=sorted(set(range(v-r+1,v+1))-special.keys())
        for _,arr in itertools.groupby(enumerate(residue),lambda t:t[1]-t[0]):
            vals=[v0 for _,v0 in arr]
            gaps.append((vals[0],vals[-1]-vals[0]))
    for a,s in gaps:
        b=math.ceil(math.sqrt(s+1))
        c=set(range(b))
        d=set(range(0,s-b+2,b))|{s-b+1}
        assert {i+j for i in c for j in d}==set(range(s+1))
        rel={b-1-i for i in c}|{b-1+a+j for j in d}
        for _ in range(10000):
            x=int(rng.integers(h-a-s))
            pts={x+y for y in rel}
            if not(pts&banned or pts&old):
                break
        else:
            raise RuntimeError('translation search failed')
        old.update(pts)
        ban(pts)
    assert min(old)==0 and max(old)==h-1
    for lag,goal in special.items():
        assert {(i,i+lag) for i in old if i+lag in old}==goal
        loops['special-representatives']+=1
    arr=np.asarray(sorted(old))
    covered=np.zeros(h,dtype=bool)
    for u in arr:
        covered[np.abs(arr-u)]=True
    assert np.all(covered)
    loops['complete-base']+=1
    loops['small-block-repair']+=len(gaps)
    return h,maps,len(old)

def multibit():
    labels=list(itertools.product((0,1),repeat=2))
    plan=[(2,2,3,t) for t in labels]+[(1,3,2,(0,0)),(1,3,1,(1,1)),
                                     (1,3,3,None),(2,2,2,None)]
    sizes=[]
    maps=[]
    powers=[]
    scale=1
    for digit,r in enumerate((1315,601,523)):
        spec=[]
        for a,b,w,t in plan:
            if digit==0:
                entry=(a,b,w)
            elif t is None:
                entry=(1,1,1)
            elif t[digit-1]==0:
                entry=(a,b,1)
            else:
                entry=(b,a,1)
            spec.append(entry)
        h,table,count=grid_base(spec,r)
        sizes.append(h)
        maps.append(table)
        powers.append(scale)
        scale*=2*h-1
        assert count>=2
    dim=(scale+1)//2
    used={s:set() for s in labels}
    seen=set()
    for j,(a,b,w,target) in enumerate(plan):
        left={s:set() for s in labels}
        right={s:set() for s in labels}
        centers=[]
        for u,v in itertools.product(range(a),range(b)):
            xs,ys=maps[0][j]
            pts={}
            lag=ys[v]-xs[u]
            for bit in range(2):
                hi,lo=maps[bit+1][j]
                uu,vv=(0,0) if target is None else (
                    (u,v) if not target[bit] else (v,u))
                x,y=hi[uu],lo[vv]
                pts[bit]=(x,y)
                lag+=powers[bit+1]*(y-x)
            assert dim//2 < lag < 3*dim//4
            centers.append(lag)
            for z in range(1-w,w):
                assert lag+z not in seen
                seen.add(lag+z)
                rem=lag+z
                digs=[]
                for h in sizes:
                    l=(rem+h-1)%(2*h-1)-(h-1)
                    digs.append(l)
                    rem=(rem-l)//(2*h-1)
                assert rem==0 and digs[0]==ys[v]-xs[u]+z
                assert all(digs[i+1]==y-x for i,(x,y) in pts.items())
            for s in labels:
                x0,y0=xs[u],ys[v]
                for bit,(x,y) in pts.items():
                    hi=sizes[bit+1]-1
                    delta,eps=(x,y) if not s[bit] else (hi-y,hi-x)
                    x0+=powers[bit+1]*delta
                    y0+=powers[bit+1]*eps
                assert y0-x0==lag and 0<=x0<y0<=dim-w
                left[s].add(x0)
                right[s].add(y0)
                loops['aligned-edges']+=1
        if a==1:
            assert len(set(y-x for x,y in zip(centers,centers[1:])))==1
        for s in labels:
            expected=(a,b) if target is None or s==target else (a*b,a*b)
            assert (len(left[s]),len(right[s]))==expected
            assert left[s].isdisjoint(right[s])
            for origin in left[s]|right[s]:
                points=set(range(origin,origin+w))
                assert used[s].isdisjoint(points)
                used[s].update(points)
            loops['orientation']+=1

def fourier():
    for a,b in ((1,3),(4,4),(6,6)):
        for q in (1,2,3):
            for p in (8*q,8*q+1,21*q+2):
                z=rng.normal(size=(q,a,b))
                z/=np.linalg.norm(z,axis=(1,2))[:,None,None]
                f=np.zeros((p,a,b))
                for i,zi in enumerate(z,1):
                    f[2*i-1]=f[1-2*i]=zi
                    f[2*i]=f[-2*i]=-zi
                coeff=np.fft.ifft(f,axis=0)
                close('real',coeff.imag,0.)
                coeff=coeff.real
                ix=np.arange(p)
                circ=coeff[(ix[None,:]-ix[:,None])%p]
                close('zero',coeff[0],0.)
                for u,v in itertools.product(range(a),range(b)):
                    # Distinct orientated bands including the reversed case.
                    h=2_000_000-500*(b*u+v)
                    lag=np.arange(1-p,p)
                    sq=coeff[lag%p,u,v]**2
                    close('shift-norm',2*(p-abs(lag))@sq,8*np.sum(z[:,u,v]**2))
                    close('full-norm',2*(3_000_000-h-lag)@sq/1e6,
                          16*(3_000_000-h)*np.sum(z[:,u,v]**2)/p/1e6)
                for freq,fi in enumerate(f):
                    eigen=np.exp(2j*np.pi*freq*ix/p)
                    got=np.einsum('ijuv,j->iuv',circ,eigen)
                    close('fourier-block',got,eigen[:,None,None]*fi)

if __name__=='__main__':
    code_checks()
    multibit()
    fourier()
    print(dict(sorted(loops.items())))
    print(dict(sorted(errors.items())))
