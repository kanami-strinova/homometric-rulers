"""Check the completion lemma independently using integer shift histograms.

Requires Python 3.10+ with NumPy. Costs scale quadratically in the number
of marks, not quadratically in the span. The examples are finite checks
for the completion operation only, not a test of an extremal rate.
"""
from math import isqrt
from itertools import product
import numpy as np


def ceiling_root(n):
    return isqrt(n-1)+1


def sums(X,Y,strict=False):
    Z={x+y for x,y in product(X,Y)}
    if strict:
        assert len(Z)==len(X)*len(Y)
    return Z


def differences(X,Y):
    return {x-y for x,y in product(X,Y)}


def adjacency(S):
    return {x for x in S if x+1 in S}


def incidence(X,Y,T):
    count=np.zeros(T, dtype=np.int64)
    for x,y in product(X,Y):
        count[(y-x)%T]+=1
    return count


def positive_counts(S,d):
    x=np.array(sorted(S), dtype=np.int64)
    r=np.zeros(d,dtype=np.int64)
    for i,v in enumerate(x):
        # Row indices are distinct since S is a set.
        r[x[i:]-v]+=1
    assert int(r.sum())==len(S)*(len(S)+1)//2
    return r


def complete(U1,U2,V,T,q,P,t,d):
    v=max(V)
    u=max(max(U1),max(U2))
    w=u+v
    D=d-1
    E=D-v
    C=2*t
    K=4*C+8
    assert min(V)==0 and min(U1|U2)>=0
    assert t>=2 and t*T>w+1 and P%q==0
    delta=differences(V,V)
    assert all((not x or (x%P and (abs(x)>=P or x%q))) for x in delta)
    assert set(range(q))<={v+x for x in delta}
    n=isqrt(E//T)
    n-=(n-1)%t
    while T*(n*n+K*n)>E:
        n-=t
    assert n>0 and E < T*(n*n+(K+2*t+1)*n)
    A=(v+P+P)//P
    b=ceiling_root(n)
    g=A*P*b
    length=((K+2*t+3)*T*n+g-1)//g
    L={q*i+A*P*j for i in range(P//q) for j in range(b)}
    R={E-P*i-g*j for i in range(A) for j in range(length)}
    F=set()
    for x in range(v+1):
        if all(x-y not in delta for y in F):
            F.add(x)
    e=2*v+1
    m=ceiling_root(((C+2)*T*n+e-1)//e)
    U0={x+e*i for x in F for i in (*range(m),*range(m,m*m+1,m))}
    p1={T*t*i for i in range(n)}
    p2={T*(C*n+n*i) for i in range(n)}
    Y0=3*g+max(U0)
    for theta in range(g):
        Y=Y0+theta
        if all(not (Y+h-v<=x<=Y+h+u+v)
               for h in p2 if Y+h+u+v>=min(R) for x in R):
            break
    else:
        raise ValueError(f'No phase at n={n}, try a larger n.')
    main={Y+x for x in sums(p1,U1,True)|sums(p2,U2,True)}
    extra=L | {x+2*g for x in U0} | R
    U=main|extra
    assert min(U)==0 and max(U)==E
    assert len(main)==n*(len(U1)+len(U2))
    assert len(U)==len(main)+len(L)+len(U0)+len(R)
    h0=C*n*T+w
    h1=T*(n*n+(C-t-1)*n)-w
    assert h0<=h1 and D-length*g+1<=h1 and e*m*m+v>=h0

    # Tag all potentially altered lags independently of the periodic formulas.
    contaminated=np.zeros(d,dtype=bool)
    contaminated[:h0]=True
    contaminated[h1+1:]=True
    for step in [t*T,n*T]:
        for a in range(n):
            j=a*step
            contaminated[max(0,j-w):j+w+1]=True
    Vminus={v-x for x in V}
    for Vp in (V,Vminus):
        A=sums(U,Vp,True)
        x=np.array(sorted(A),dtype=np.int64)
        for z in sums(extra,Vp,True):
            contaminated[abs(x-z)]=True

    clean=np.flatnonzero(~contaminated)
    mbase=mactual=None
    mismatch=[]
    for Vp in (V,Vminus):
        X=sums(U1,Vp,True)
        Y=sums(U2,Vp,True)
        M=incidence(X,Y,T)
        Z=incidence(adjacency(X),adjacency(Y),T)
        assert int(M.min())>=1
        S=sums(U,Vp,True)
        actual=positive_counts(S,d)
        zactual=positive_counts(adjacency(S),d)
        assert actual[0]==len(S) and int(actual.min())>0
        if mbase is None:
            mbase,mactual=M,actual
        else:
            assert np.array_equal(M,mbase)
            assert np.array_equal(actual,mactual)
        assert np.array_equal(M[clean%T],actual[clean])
        assert np.array_equal(Z[clean%T],zactual[clean])
        idx=np.arange(d)%T
        mismatch.append(np.count_nonzero((M[idx]!=actual)|(Z[idx]!=zactual)))
    print(f'd={d:8d} n={n:4d} t={t} T={T:2d} q={q} v={v:2d} '
          f'k={len(S):5d} phase={theta:4d} clean={len(clean):8d} '
          f'mismatch={tuple(map(int,mismatch))}',flush=True)
    return len(clean),theta


def main():
    if not __debug__:
        raise RuntimeError('Run without -O')
    tests=[
        # U1,U2,V,T,q,P,t,n
        ({0},{0},{0},1,1,1,2,401),
        ({0},{0,1,2},{0},3,1,2,2,437),
        ({0},{0,2},{0,1},4,2,4,2,361),
        ({0,3},{0},{0,1,2},6,3,6,2,441),
        ({0},{0,3,6,9},{0,1,2,15,17,19},12,3,12,5,441),
        ({0},{0,3,6,9},{0,2,4,17,18,19},12,3,12,5,441),
    ]
    checked=phases=0
    for U1,U2,V,T,q,P,t,n in tests:
        assert n%t==1
        K=8*t+8
        for slack in (0,13,(t*n+1)*T-1):
            d=1+max(V)+T*(n*n+K*n)+slack
            ngood,phase=complete(U1,U2,V,T,q,P,t,d)
            checked+=ngood
            phases+=int(phase!=0)
    assert checked>0 and phases>0
    print('All cases passed. Clean positive lags compared:',checked,
          'Nonzero phases:',phases)


if __name__=='__main__':
    main()
