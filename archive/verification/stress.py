"""Exact tests. Python 3.10+, NumPy. Independent of the manuscript programs.
Try: python -B stress.py 20. Every statistic used in assertions is integral.
"""
from collections import defaultdict,Counter
from itertools import combinations
from fractions import Fraction as F
from math import lcm
import numpy as np,sys

def hist(x,d):
    return tuple((x&(x>>h)).bit_count() for h in range(d))
def signweight(d,h):
    return (1 if not h else 2)*(d-h)
def points(x):
    return [i for i in range(x.bit_length()) if x>>i&1]
def mask(a):
    return sum(1<<i for i in a)
def overlap(x,h,t):
    y=x&(x>>abs(h))
    return (y&(y>>abs(t))).bit_count()
def make_profiles(d):
    # Finite real moving averages and spectra at frequencies pi, pi/2.
    # Each list uses integers; actual correlations are divided by entry zero.
    out={}
    for a in [[1], [1,0,1],[1,0,-1],[2,-3,1,2], [1,-2,1,-2,1],[1]*9, [2,0,0,-1]]:
        out[str(a)]=[sum(u*v for u,v in zip(a,a[h:])) for h in range(2*d+1)]
    out['quarter']=[(1,0,-1,0)[i%4] for i in range(2*d+1)]
    out['pi']=[(-1)**i for i in range(2*d+1)]
    out['constant']=[1]*(2*d+1)
    out['almost singular']=[1000*((1,0,-1,0)[i%4])+int(i==0) for i in range(2*d+1)]
    return out

def exact(s,d,m,profiles,stats):
    u=points(s); k=len(u)
    delta=np.abs(np.subtract.outer(u,u))
    # h=0 counts diagonal entries once; other lags count both directions.
    masks=(np.arange(d)[:,None,None]==delta[None,:,:]).astype(np.int64)
    den=lcm(*m); L=den*den
    w=[signweight(d,h) for h in range(d)]
    W=sum(a*(L//b) for a,b in zip(w,m))
    V=sum(a*(L//(b*b)) for a,b in zip(w,m))
    assert W*k*k>=L*d**3 and V*k*k>=W*d
    # Independent trace coefficients of the quadratic Gaussian loss.
    I2=(delta==2).astype(np.int64)
    R=masks@I2
    tr=lambda A,B:np.einsum('hij,hji->h',A,B)
    poly=tuple(sum(2*y*int(t)*(den//b)**2//(4 if h else 1)
            for h,(y,b,t) in enumerate(zip(w,m,a))) for a in [tr(masks,masks),2*tr(masks,R),tr(R,R)])
    a,b,c=poly
    triples=overlap(s,1,1)
    assert a==W+d*(L//k)
    assert b==4*(d-1)*triples*(L//m[1]**2) and 0<=b<=L*(d-1)
    shared=(2*d*m[2]*(L//k**2)+2*(d-2)*(L//m[2]))
    var=sum(2*y*overlap(s,h,2)*(L//m[h]**2) for h,y in enumerate(w))
    assert c==shared+var and 0<=var<=2*(W-V)
    # Independent trace with integer correlation matrices.
    losses={}
    for name,r in profiles.items():
        assert 2*k**4*max(map(abs,r))**2<2**62
        Z=masks@np.array(r,dtype=np.int64)[delta]
        traces=tr(Z,Z)
        actual=0
        for h,(y,b0,t) in enumerate(zip(w,m,traces)):
            scale=4 if h else 1
            res=2*int(t)
            assert res>=0
            if res==0:stats['zero lag variances']+=1
            assert res*4 >= (r[0]+r[2*h])**2*b0*scale
            assert res*2*k >= (r[0]+r[2*h])**2*b0*b0*scale
            actual+=res*y*(den//b0)**2//scale
        assert 4*actual*k*k>=L*d**3*r[0]**2 and 2*actual*k>=L*d*d*r[0]**2
        J=r[0]**2+2*sum(t*t for t in r[1:d])
        lead=0
        for h in range(d):
            term=m[h]*r[0]**2+2*sum(overlap(s,h,t)*r[t]**2 for t in range(1,d-h))
            lead+=term*w[h]*(L//m[h]**2)
        assert W*r[0]**2<=lead<=W*J-(J-r[0]**2)*V
        assert 0<actual<=2*lead
        losses[name]=(actual,J)
        stats['exact trace losses']+=1
    return poly,W,V,den,losses

def main(limit):
    assert 12<=limit<=20
    stats=Counter()
    record=None
    for d in range(3,limit+1):
        cl=defaultdict(list); profiles=make_profiles(d)
        for t in range(1<<(d-2)):
            x=(1<<(d-1)) | (t<<1) | 1
            m=hist(x,d)
            if min(m)==0:continue
            stats['complete before reflection']+=1
            if x<=int(format(x,'b')[::-1],2):cl[m].append(x)
        for m,lst in cl.items():
            if len(lst)<2:continue
            stats['nontrivial classes']+=1
            stats['representatives']+=len(lst)
            data=[exact(x,d,m,profiles,stats) for x in lst]
            for (i,(a,W,V,den,L)),(j,(b,_,_,_,T)) in combinations(enumerate(data),2):
                stats['nontrivial pairs']+=1
                assert a[0]==b[0] and abs(a[1]-b[1])<=(d-1)*den**2
                assert abs(a[2]-b[2])<=2*(W-V)
                stats['linear differences']+=int(a[1]!=b[1])
                stats['quadratic differences']+=int(a[2]!=b[2])
                if abs(a[1]-b[1])==(d-1)*den**2:stats['linear coefficient attained']+=1
                for name,r in profiles.items():
                    v,J=L[name];t=T[name][0]
                    assert max(v,t)*r[0]**2<=16*J*min(v,t)
                for z in [F(1,2),F(-1,2),F(1,100),F(-1,100),F(0),F(1,10**9),-F(1,10**9)]:
                    u,v=[q[0]+z*q[1]+z*z*q[2] for q in [a,b]]
                    k=m[0]
                    p=F(k*k,d*d)
                    loss=max(u,v)/min(u,v)-1
                    assert loss<=(2*z*z+p*abs(z))/(1-p*max(0,-z))
                    assert loss<=((d-1)*den**2*abs(z)+2*z*z*(W-V))/(W-(d-1)*den**2*max(0,-z))
                    stats['ratio tests']+=1
                    if z==F(1,100) and (record is None or loss>record[0]):
                        record=(loss,d,points(lst[i]),points(lst[j]))
    print('Dimensions 3 to',limit)
    print(dict(stats))
    print('Largest tested ratio at +0.01:',1+record[0],record[1:])
    a=mask([0,1,2,6,8,11]); b=mask([0,1,6,7,9,11])
    assert hist(a,12)==hist(b,12)
    def value(s):
        poly,_,_,d,_=exact(s,12,hist(s,12),{},stats)
        return sum(q*F(1,100)**t for t,q in enumerate(poly))/d**2
    assert value(a)/value(b)==F(765839,765017)
    print('Opening ratio',value(a)/value(b))
    print('PASS')
if __name__=='__main__':
    main(int(sys.argv[1]) if len(sys.argv)>1 else 20)

