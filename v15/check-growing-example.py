"""Finite, rescaled block tests. Uses NumPy. No files are changed."""
from itertools import product
import numpy as np


def corr(points, d):
    # Round the linear autocorrelation and check the residual.
    f = np.zeros(d)
    f[list(points)] = 1
    assert f.sum() == len(points)
    length = 1 << (2*d-1).bit_length()
    z = np.fft.rfft(f, n=length)
    a = np.fft.irfft(z.real*z.real+z.imag*z.imag, n=length)[:d]
    ans = np.rint(a).astype(np.int64)
    assert np.max(np.abs(a-ans)) < 1e-7
    assert int(ans.sum()) == len(points)*(len(points)+1)//2
    return ans


def brute(points, d):
    ans = np.zeros(d, dtype=np.int64)
    for i,x in enumerate(points):
        for y in points[i:]:
            ans[y-x] += 1
    return ans


def lift(p, digits):
    return sorted(4*x+v for x,v in product(p,digits))


def lifted_counts(m):
    q = np.zeros(4*len(m), dtype=np.int64)
    q[::4] = 3*m
    for r in (1,2,3):
        q[r::4] = m
        q[r:-4:4] += m[1:]
    return q


def run(N,k,s,T):
    e,w = 2*N//3,N//1000
    l,y = N-6*w,N-1-3*w
    x = y-e
    C = (set(range(e))-set(range(l-e-1,N-e))) | set(range(l,l+w)) | set(range(N-w,N))
    assert not C.intersection([x,y,y+1]) and w >= 1
    M = corr(C,N)
    assert np.array_equal(np.where(M==0)[0],[e,e+1])
    U = k*k
    R = {a for a in range(U) if a<T*T or U-1-a<T*T or a%(T*T)<T or a%T == 0}
    r = corr(R,U)
    assert np.all(2*T*T*r>=np.arange(U,0,-1))
    wide = [i*k+b for i in range(k) for b in range(s)]
    P0 = {u*U+a for u,a in product(C,R)}
    P1 = {x*U+a for a in range(k*s)} | {v*U+a for v,a in product((y,y+1),wide)}
    assert len(P1)==3*k*s and not P1.intersection(P0)
    P = P0 | P1
    d = 4*N*U
    E = slice(e*U,(e+1)*U+1)
    band = slice(4*e*U,4*(e+1)*U+1)
    mp = corr(P,N*U)
    assert np.all(mp[E]==s*s) and np.all(mp>0)
    assert np.all(corr(P0,N*U)[E]==0)
    expected = lifted_counts(mp)
    Hcounts = lifted_counts(brute(sorted(P1),N*U))
    a,b = lift(P,(0,1,3)),lift(P,(0,2,3))
    assert a!=b and a!=[d-1-u for u in b[::-1]]
    assert a[0]==b[0]==0 and a[-1]==b[-1]==d-1
    for ruler,digits in [(a,(0,1,3)),(b,(0,2,3))]:
        assert np.array_equal(corr(ruler,d),expected)
        H = lift(P1,digits)
        assert np.array_equal(brute(H,d),Hcounts)
    assert expected.min()>0
    assert np.all(expected[band][::4]==3*s*s)
    for v in (1,2,3):
        assert np.all(expected[band][v::4]==2*s*s)
    assert np.array_equal(Hcounts[band],expected[band])
    assert Hcounts[8*U:].max()<=3*s*s
    assert np.all(80*T*T*expected[:d//2+1]>=N*U)
    # Every left special point has exactly k*s right partners per copy
    # in the central band. Check the circular differences term by term.
    for a0 in range(k*s):
        ds = [b0-a0 + (U if b0<a0 else 0) for b0 in wide]
        assert len(set(ds))==k*s and min(ds)>=0 and max(ds)<U
    other = np.ones(d,dtype=bool)
    other[band] = False
    leaks = int(Hcounts[other & (np.arange(d)>=8*U)].sum())
    assert leaks == (9*U-3)*s*s
    # Some long pairs outside the band are expected, including both fringes.
    assert Hcounts[8*U:4*e*U].sum()>0 and Hcounts[4*(e+1)*U+1:].sum()>0
    assert Hcounts[other].sum() + Hcounts[band].sum() == len(H)*(len(H)+1)//2
    assert np.all(expected>=Hcounts)
    print(f"N={N} k={k} s={s} T={T} d={d} p={len(a)} "
          f"J={4*U+1} band-counts={2*s*s},{3*s*s} long-leaks={leaks}")


if __name__=="__main__":
    for args in [(1000,5,1,2),(1001,6,2,2),(1031,7,3,3),
                 (1234,9,4,3),(2000,8,7,3),(3010,10,2,3)]:
        run(*args)
    print("All scaled block checks passed.")

