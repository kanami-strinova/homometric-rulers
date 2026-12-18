"""Finite cross-block tests for the low level with no CRT.
Use Python 3.10+ and NumPy. Integer addition is exact. Modular counts
are computed from explicitly constructed integer sets, with *ordinary*
adjacency even though their directed differences are reduced modulo T.
"""
from itertools import product
from math import gcd
import numpy as np


def sums(X,Y):
    R={x+y for x,y in product(X,Y)}
    assert len(R)==len(X)*len(Y)
    return R


def adj(X):
    return {x for x in X if x+1 in X}


def histogram(X,Y,T):
    # Aggregate multiplicities over each starting residue. Some of the
    # X or Y residues can repeat even though the ordinary sums are direct.
    x,cx=np.unique(np.array(list(X),dtype=np.int64)%T,return_counts=True)
    y,cy=np.unique(np.array(list(Y),dtype=np.int64)%T,return_counts=True)
    mask=np.zeros(T,dtype=np.int64)
    for v,c in zip(x,cx):
        mask[(y-v)%T]+=c*cy
    assert int(mask.sum())==len(X)*len(Y)
    return mask


def check(digit,base,k,q,c):
    assert gcd(q,c)==1 and c>=2 and 0 not in digit
    P=base**k
    M={sum(v*base**i for i,v in enumerate(row)) for row in product(digit,repeat=k)}
    m=len(M)
    assert m>4*c and len({(x-y)%P for x,y in product(M,M)})==P
    H=m*P
    W=m*q
    T=W*H
    U1={W*x for x in M}
    U2={q*i for i in range(m)}
    V1={W*(P*j+3*H*j)+r for j in range(m) for r in range(q)}
    V2={W*(x+3*H*(m+i))+c*r for i,x in enumerate(sorted(M)) for r in range(q)}
    V=V1|V2
    assert len(V)==len({v%T for v in V})==2*m*q
    for i in range(q):
        row=sorted(v for v in V if v%q==i)
        assert min(y-x for x,y in zip(row,row[1:]))>T
    A1,A2=sums(U1,V),sums(U2,V)
    B1,B2=sums(U1,{-v for v in V}),sums(U2,{-v for v in V})
    counts=histogram(A1,A2,T)
    assert min(counts)>=q
    assert np.array_equal(counts,histogram(B1,B2,T))
    ZA=histogram(adj(A1),adj(A2),T)
    ZB=histogram(adj(B1),adj(B2),T)
    bad={-x%P for x in M}|{(-x-y)%P for x,y in product(M,M)}
    # In the central strip of the final digit no carry is possible for
    # any pair. The sparse groups occupy precisely the excluded ranges.
    high=np.array([h for h in range(P,H-2*P) if h%P not in bad],dtype=np.int64)
    lo=np.arange(c*q,W-c*q,dtype=np.int64)
    indices=(high[:,None]*W+lo[None,:]).ravel()
    assert len(indices)>0
    assert not ZB[indices].any()
    assert np.array_equal(q*ZA[indices],(q-1)*counts[indices])
    assert np.all(counts[indices]%q==0)
    assert np.all(counts[indices]>=q)
    # A direct check of the lower-bound arithmetic in the cyclic picture.
    u=np.maximum(0,ZA-ZB)/counts
    assert np.all(u<=1-1/counts+1e-12)
    print(f'P={P}, m={m}, q={q}, c={c}, periods={T}, clean={len(indices)}, '
          f'min count={min(counts)}, maximum on clean={max(counts[indices])}',flush=True)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    for q in (3,5,7,9,13):
        check((1,2,4),7,2,q,2)
    for q,c in [(3,2),(5,2),(4,3),(5,3),(5,4),(7,5)]:
        check((1,2,4,10),13,2,q,c) if 4*c<16 else check((1,2,4),7,3,q,c)
    print('All finite examples passed.')
