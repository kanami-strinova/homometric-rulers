"""Model-independent discrete checks, then exact signed-lag transfer checks.
All lower ruler and translated positions are constructed independently here.
Requires Python 3.10+, no third-party packages.
"""
from fractions import Fraction as F
from collections import Counter
from itertools import product
from math import isqrt, lcm
from random import Random
stats=Counter()
def bits(I):
    out=0
    for x in I:out|=1<<x
    return out
def marks(s):
    while s:
        b=s&-s; yield b.bit_length()-1;s^=b
def grid(D,T,wantbad=False):
    M=2*D+1;n=T//M
    assert n>=4
    a=1+isqrt(n-1)
    if not wantbad and not n%a:a+=1
    j=n//a
    P=sorted(set([i*M for i in range(a)]+[i*a*M for i in range(1,j+1)]+[T]))
    dif=Counter(v-u for u in P for v in P)
    if wantbad:return P,dif
    assert all(v-u>=M for u,v in zip(P,P[1:]))
    centers=sorted(dif)
    assert all(v-u<=M for u,v in zip(centers,centers[1:]))
    assert len(P)==a+j+1
    assert (len(P)-2)**2<=4*(n+3)
    low=P[:a];high=P[a:-1]
    E=({u-v for z in (low,high) for u in z for v in z}|
        {T-u for u in P}|{u-T for u in P})
    assert len(E)<=8*a-3
    assert all(t in E or (t%M==0 and cnt==1) for t,cnt in dif.items())
    stats['grid checks']+=1
    return P,E
def first_negative():
    # Omitting the change of step can merge two translated copies.
    A=[0,1,2,6,8,11];B=[0,1,6,7,9,11]
    for n in range(4,35):
        for rest in range(1,12):
            T=23*n+rest
            P,_=grid(11,T,True)
            x,y=[bits(a+p for a in S for p in P) for S in (A,B)]
            bad=next((h for h in range(T+12) if (x&(x>>h)).bit_count()!=(y&(y>>h)).bit_count()),None)
            if bad is not None:
                print('INVALID grid branch example, D,T,P,h,counts:',11,T,P,bad,
                   (x&(x>>bad)).bit_count(),(y&(y>>bad)).bit_count())
                return
    raise AssertionError('negative control did not fail')
def CDrisk(S,h,r):
    p=list(marks(S&(S>>abs(h))))
    m=len(p)
    assert m
    a=b=0
    for x in p:
        for y in p:
            t=x-y
            a+=r[abs(t)]**2
            b+=r[abs(t+h)]*r[abs(t-h)]
    return F(a,m*m),F(b,m*m)
def transfer(s,D,T,r):
    M=2*D+1;d=T+D+1
    P,E=grid(D,T)
    X=bits(x+p for x in marks(s) for p in P)
    assert X.bit_length()==d and X.bit_count()==s.bit_count()*len(P)
    low={u:CDrisk(s,u,r)[0] for u in range(-D,D+1)}
    U=sum(low.values())/M
    ex=sum(1 for e in E)
    mass=r[0]**2+2*sum(t*t for t in r[1:d])
    lead=cross=diff=boundary=interp=F(0)
    rows=Counter()
    for h in range(1-d,d):
        u=(h+D)%M-D
        w=d-abs(h)
        a,b=CDrisk(X,h,r)
        assert abs(b)<=a
        lead+=w*a;cross+=w*abs(b);interp+=w*low[u]
        bad=[h-e for e in E if abs(h-e)<=D]
        if not bad:
            assert a==low[u]
            rows[u]+=abs(b)
            t=list(marks(X&(X>>abs(h))))
            l=list(marks(s&(s>>abs(u))))
            assert [i-t[0] for i in t]==[i-l[0] for i in l]
        else:
            assert max(a,abs(a-low[u]))<=low[u]+sum(low[t] for t in bad)
            diff+=abs(a-low[u]);boundary+=abs(b)
    for u,t in rows.items():
        assert t*(s&(s>>abs(u))).bit_count()<=mass
    assert max(boundary,diff)<=2*ex*M*U
    assert abs(interp-d*d*U)<=M*M*U
    assert abs(lead-d*d*U)<=(2*d*ex*M+M*M)*U
    assert cross<=(2*d*ex*M+d*M*mass/F(r[0]**2))*U
    stats['exact transfers']+=1
    stats['signed lags']+=2*d-1
def digits(q,l):
    b=l*q;N=q*b;D=18*N
    U={*range(0,b,q),*range(N,7*N+1,q),*range(7*N+b,8*N+1,b)}
    V={*range(q),*(10*N-i*(b+1) for i in range(q))}
    A,B=[bits(x+y for x in U for y in W) for W in (V,{10*N-y for y in V})]
    assert A.bit_count()==B.bit_count()==len(U)*len(V)
    for h in range(D+1):
        s=D-h
        pa,pb=A&(A>>h),B&(B>>h)
        m=pa.bit_count()
        assert m==pb.bit_count()>0
        if s<N:
            y,r=divmod(s,b);x,t=divmod(r,q)
            assert m==y+1-int(x==0 and t<y)
            assert (pa&~(pa<<1)).bit_count()<=1+(x==0)
            p=list(marks(pb))
            assert all(v-u>=b+1-q for u,v in zip(p,p[1:]))
            if x:
                assert list(marks(pa))==list(range(x*q+t-y,x*q+t+1))
                assert p==[x*q+i*(b+1)-q*int(i>t) for i in range(y+1)]
            else:stats['carry lags']+=1
        elif 2*s<3*N:assert 4*m>=q
        elif s<4*N:assert 6*m>=b
        else:assert m>=N+1
    stats['digit pairs']+=1
    stats['digit lags']+=D+1
def motif(N):
    r=isqrt(N-1)+1;l=N//(9*r)
    assert l>=16
    blocks=[set(range(9)),set(range(45,45*r+1,9)),{50*r+i for i in (0,20,31)},
      {9*r*t+37*x for t in range(6,l-9) for x in range(9)},set(range(N-72*r,N+1,9))]
    assert all(min(y)-max(x)>34 for x,y in zip(blocks,blocks[1:]))
    base=set.union(*blocks)
    forbidden={1,11,12,13,20,21,22,32,33,34}
    A,B=[bits(x+y for x in base for y in W) for W in ((0,12,33),(0,21,33))]
    assert A.bit_count()==B.bit_count()==3*len(base)
    for n,s in [(22,A),(21,B)]:
        assert (s&(s>>1)).bit_count()==26 and (s&(s>>1)&(s>>2)).bit_count()==n
    for h in range(N+34):
        assert (A&(A>>h)).bit_count()==(B&(B>>h)).bit_count()>0
    # Every forbidden-neighbour deletion below is done BEFORE constructing the witness pairs.
    I=set(range(200,N//2-69));G=set(range(N,N//2-1,-9))
    if N%2:G.discard(N//2)
    removed={x+t for x in base for t in ({0}|forbidden|{-j for j in forbidden})}
    I-=removed;G-=removed
    X=bits(I);Y=bits(G)
    for h in range(2,N+34):
        s=N+33-h
        if 4*h<=N:
            gap=h+33;count=(X&(X>>gap)).bit_count()
            lower=N//4-300
        else:
            gap=h-33;count=(X&(Y>>gap)).bit_count()
            lower=s//36-40
        assert gap>34 and count>=lower-2*len(removed)
        stats['motif shifts']+=1
    stats['motif bases']+=1
def main():
    first_negative()
    for D,n in product(range(1,9),range(4,93)):
        for e in range(2*D+1):grid(D,n*(2*D+1)+e)
    rng=Random(271828)
    for D in range(1,7):
        for mid in range(1<<(D-1)):
            s=(mid<<1)|1|(1<<D)
            if not all(s&(s>>h) for h in range(D+1)):continue
            for n in [4,5,6,9,12,21,30,59]:
                M=2*D+1;T=n*M+rng.randrange(M);d=D+1+T
                # Mix of atomic and absolutely continuous rational spectra.
                filt=[rng.randrange(-4,5) for _ in range(7)]
                r=[sum(a*b for a,b in zip(filt,filt[t:]))+17*(1,0,-1,0)[t%4] for t in range(d)]
                transfer(s,D,T,r)
    for q,l in product([4,5,6,7,9,12,15,17], [2,3,5,9]):digits(q,l)
    for N in [22500,22501,23841,23842,39000,40000,40001,65536]:motif(N)
    print(dict(stats))
    print('PASS')
if __name__=='__main__':main()

