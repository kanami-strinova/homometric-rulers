"""Numerical companion to 'Sharp risk ratios for homometric sampling ...'.
Use python verify.py with Python 3.10+ and assertions enabled. No dependencies.
All frequency calculations use integers. Reported large-scale diagnostics
use floating point, and the small examples are checked over the rationals.
"""
from fractions import Fraction as F
from math import isqrt, fsum
from random import Random
from itertools import product


def differences(S, d):
    """All nonnegative lag counts via integer polynomial multiplication.

    Each slot uses enough bytes to store d. Coefficients of the product are
    at most d, so there is no carry across slots.
    """
    b = (d.bit_length()+7)//8
    a, rev = bytearray(b*d), bytearray(b*d)
    for i in S:
        assert 0 <= i < d
        a[b*i] = rev[b*(d-1-i)] = 1
    x = int.from_bytes(a, 'little') * int.from_bytes(rev, 'little')
    y = x.to_bytes(b*(2*d-1), 'little')
    return [int.from_bytes(y[i:i+b], 'little') for i in range(b*(d-1),len(y),b)]


def starts(S, h):
    return {x for x in S if x+h in S}


def check_pair(A,B,d):
    m = differences(A,d)
    assert m == differences(B,d) and min(m) > 0
    assert m[0] == len(A) == len(B) and 2*sum(m)-m[0] == m[0]**2
    return m


def small_pair(q, ell):
    assert q >= 4 and ell >= 2
    b = q*ell
    N = b*q
    U = set(range(0,b,q)) | set(range(N,7*N+1,q)) | {8*N-j*b for j in range(q)}
    V = set(range(q)) | {10*N-(b+1)*j for j in range(q)}
    pair = tuple({u+v for u,v in product(U,Y)} for Y in (V,{10*N-v for v in V}))
    assert all(len(S) == 2*q*(ell+6*b+1+q) for S in pair)
    return pair


def translations(D,d):
    M = 2*D+1
    T = d-1-D
    n = T//M
    assert n >= 4
    a = isqrt(n-1)+1
    if n%a == 0:
        a += 1
    j = n//a
    P = list(range(0,a*M,M))+list(range(a*M,(j+1)*a*M,a*M))+[T]
    assert M <= T-j*a*M < a*M and all(y-x >= M for x,y in zip(P,P[1:]))
    return P


def transfer(A,B,d):
    assert min(A) == min(B) == 0 and max(A) == max(B)
    P = translations(max(A),d)
    pair = tuple({x+y for x,y in product(S,P)} for S in (A,B))
    assert all(len(S) == len(A)*len(P) for S in pair)
    return pair


def dense(N, rho, seed):
    """Lemma 8.1. Return one draw, before any selection by W or by size."""
    r = isqrt(N-1)+1
    l = N//(9*r)
    assert l >= 16 and r >= 64 and 0 <= rho <= 1
    U = (set(range(9)) | set(range(45,45*r+1,9)) | {50*r+x for x in (0,20,31)}
         | {9*r*t+37*i for t in range(6,l-9) for i in range(9)}
         | {N-9*j for j in range(8*r+1)})
    V = {0,12,33}
    forbidden = {a-b+e for a,b in product(V,V) for e in [-1,0,1]}
    assert {i for i in forbidden if i>0} == {1,11,12,13,20,21,22,32,33,34}
    pool = set(range(200,N//2-69)) | {N-9*j for j in range(N//18+1)}
    pool.difference_update({u+t for u,t in product(U,forbidden)})
    rng = Random(seed)
    picked = {x for x in sorted(pool) if rng.random() < rho/20}
    U.update(x for x in picked if all(x+t not in picked for t in forbidden if t))
    A,B = ({u+v for u,v in product(U,Y)} for Y in (V,{33-v for v in V}))
    assert len(A) == len(B) == 3*len(U)
    return A,B


def coefficients(S, m, exact=True):
    """Return W and coefficients L0,L1,L2 of L for the lag-two model."""
    d,k = len(m),len(S)
    H = differences(starts(S,2),d)
    T = len(starts(starts(S,1),1))
    divide = F if exact else lambda a,b:a/b
    add = sum if exact else fsum
    W = add(divide((2 if h else 1)*(d-h),v) for h,v in enumerate(m))
    L0 = W + divide(d,k)
    L1 = divide(4*(d-1)*T,m[1]**2)
    L2 = add(divide(4*(d-h)*H[h],v*v) for h,v in enumerate(m))
    L2 += divide(2*(d-2),m[2])
    return W, L0,L1,L2


def matrix_loss(S,delta):
    """Independent exact check. Each symmetric quadratic form has variance
    2 tr[(Q R)^2]. Build Q R explicitly with rational matrix entries.
    """
    d = max(S)+1
    R = [[F(i==j)+delta*int(abs(i-j)==2) for j in range(d)] for i in range(d)]
    loss = F(0)
    for h in range(d):
        I = starts(S,h)
        Z = [[F(0)]*d for _ in range(d)]
        for i in I:
            for a,b in [(i,i+h),(i+h,i)]:
                for j in range(d):
                    Z[a][j] += R[b][j]/(2*len(I))
        loss += 2*(2 if h else 1)*(d-h)*sum(Z[i][j]*Z[j][i] for i,j in product(S,S))
    return loss


def examples():
    P = ({0,1,2,6,8,11},{0,1,6,7,9,11})
    Q = ({0,1,2,3,4,6,7,8,11},{0,1,4,5,6,7,8,9,11})
    for pair in P,Q:
        m = check_pair(*pair,12)
        for S in pair:
            assert m == [len(starts(S,h)) for h in range(12)]
            W,a,b,c = coefficients(S,m)
            for z in [F(-1,2),F(-1,8),F(0),F(1,100),F(1,2)]:
                L = matrix_loss(S,z)
                assert L == a+b*z+c*z*z and W/2 <= L <= 2*(1+2*z*z)*W
    values = [matrix_loss(S,F(1,100)) for S in P]
    assert values == [F(765839,7500),F(765017,7500)]
    assert values[0] > (1+F(2,10000))*values[1]
    print('Opening example:',*values,'ratio',values[0]/values[1])
    m = check_pair(*Q,12)
    a,b = [differences(starts(S,2),12) for S in Q]
    assert [x-y for x,y in zip(a,b)] == [0,-1,0,-1,1,0,1,0,0,0,0,0]
    assert 4*sum(F(x-y,v*v) for x,y,v in zip(a,b,m))/23 == F(1,69)
    print('Sparse quadratic coefficient for U:',F(1,69))
    for d in [104,105,118,127,128,149,555,2300,10000,50000,130000]:
        A,B = transfer(*Q,d)
        m = check_pair(A,B,d)
        ca, cb = [coefficients(S,m,False) for S in (A,B)]
        assert ca[1] == cb[1]
        print('Transferred pair, d, k, normalized quadratic coefficient:',
              d,len(A),round((ca[3]-cb[3])/d**2,8))


def geometry():
    tests = 0
    for D in range(1,9):
        M = 2*D+1
        for n in range(4,51):
            for t in range(M):
                d = D+1+n*M+t
                P = translations(D,d)
                centers = sorted({x-y for x,y in product(P,P)})
                assert centers[-1] == d-D-1 and max(y-x for x,y in zip(centers,centers[1:])) <= M
                bins = [d//M + int(i < d%M) for i in range(M)]
                for i in range(M):
                    count = sum(z*bins[(j+i)%M] for j,z in enumerate(bins))
                    assert abs(M*count-d*d) <= M*M
                tests += 1
    print('Terminal remainders and weights:',tests)
    for q,ell in product([4,5,6,7,8,11,13,16,21],[2,3,4,7]):
        A,B = small_pair(q,ell)
        N = q*q*ell
        b = q*ell
        D = 18*N
        m = check_pair(A,B,D+1)
        w = F(0)
        for s in range(N):
            y,z = divmod(s,b)
            x,t = divmod(z,q)
            assert m[D-s] == y+1-int(x==0 and t<y)
            w += F(1,m[D-s])
        assert w == (b+1)*sum(F(1,j) for j in range(1,q+1))-1
        assert min(m[:14*N+1]) >= N+1
        assert all(4*m[D-s]>=q if 2*s<3*N else 6*m[D-s]>=b for s in range(N,4*N+1))
        if q==6 and ell==4:
            assert [sorted(starts(S,2457)) for S in (A,B)] == [[10,11,12,13,14,15],[12,37,62,87,106,131]]
    print('Small rulers: 36 parameter pairs. Figure 1 and reciprocal multiplicities verified.')


def motif_checks():
    for N,rho,seed in [(22499,0,0),(22500,0,0),(22501,0,0),(65537,1,17),
                       (100000,0.75,19),(150000,0.5,23)]:
        A,B = dense(N,rho,seed)
        d = N+34
        m = check_pair(A,B,d)
        assert m[1] == 26
        assert [len(starts(starts(S,1),1)) for S in (A,B)] == [22,21]
        ca,cb = [coefficients(S,m,False) for S in (A,B)]
        assert ca[:2] == cb[:2]
        assert abs((ca[2]-cb[2])/d-4*(d-1)/(26**2*d)) < 1e-12
        assert abs(ca[3]-cb[3]) <= 2*ca[0]
        if rho:
            assert len(A) <= rho*d
        print('Motif, d, rho (0 for skeleton), k, W/d:',d,rho,len(A),round(ca[0]/d,4))


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Enable Python assertions.")
    examples()
    geometry()
    motif_checks()
    print('All checks passed.')
