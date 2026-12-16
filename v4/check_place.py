"""Finite integer checks of the common placement, masks and spacing.

One reduced template uses V_*={0,2,3} and E_L={0}: all four terminal
digits are obtained from V_*-V_* itself. We enumerate the full two rulers,
including every positive lag, with no convolution rounding. A separate
check uses the actual 21-residue high mask, with no large array of length
T. The MA(1) low-digit test uses a shortened replication count.

These are checks of finite identities. They do not establish the uniform
asymptotic bounds, the analytic arc inequality or probabilistic existence.
Requires Python 3.10+ and NumPy. Keep assertions enabled.
"""

from collections import Counter
from hashlib import sha256
from itertools import product
from math import isqrt

import numpy as np


def ceildiv(a, b):
    return (a+b-1)//b


def ceilroot(a):
    return isqrt(a-1)+1


def direct(X, Y):
    out = {x+y for x in X for y in Y}
    assert len(out) == len(X)*len(Y)
    return out


def disjoint(parts):
    union = set().union(*parts)
    assert len(union) == sum(map(len, parts))
    return union


def counts(d, X, Y=None):
    """Histogram by ordinary ordered differences, omitting negative lags."""
    out = np.zeros(d, dtype=np.int32)
    x = np.array(sorted(X), dtype=np.int64)
    if Y is None:
        for i, start in enumerate(x):
            # Entries are distinct within a single row.
            out[x[i:]-start] += 1
    else:
        y = np.array(sorted(Y), dtype=np.int64)
        assert x[-1] < y[0]
        for start in x:
            out[y-start] += 1
    return out


def full_placement():
    n, tau, N, t, B0 = 4, 4, 225, 4, 5
    T = n*tau
    Vstar, W = {0, 2, 3}, {0, 1, 2}
    V = {n*x for x in Vstar}
    v = max(V)
    U1, U2 = {0, 2}, {0, 1, 2}
    w = v+max(U1 | U2)
    C, K = 2*t, 8*t+8
    assert N % t == 1 and N > t*t+K*t
    assert t*T >= 4*(w+1) and B0*T >= v+3*T+2*n
    assert {v-x+y for x in V for y in V} >= set(range(0, T, n))
    assert len({x % T for x in V}) == len(V)

    B = set()
    forbidden = {x-y for x in Vstar for y in Vstar}
    for x in range(max(Vstar)+1):
        if all(x-y not in forbidden for y in B):
            B.add(x)
    e = 2*max(Vstar)+1
    a = ceilroot(ceildiv((C+2)*tau*N, e))
    small = set(range(a)) | {a*j for j in range(1, a+1)}
    coarse = direct(B, {e*x for x in small})
    tiles = direct(coarse, Vstar)
    assert {x-y for x in tiles for y in tiles} >= set(range(e*a*a+v//n+1))
    U0 = direct({n*x for x in coarse}, W)
    b = ceilroot(N)
    g = B0*T*b
    ell = ceildiv((K+2*t+3)*T*N, g)
    # Align a forbidden phase with zero, so that selecting a phase matters.
    E = T*(N*N+K*N) + max(U0) % g
    d = E+v+1
    assert E < T*((N+t)**2+K*(N+t))
    assert E < T*(N*N+(K+2*t+1)*N)
    UL = direct({B0*T*i for i in range(b)}, W)
    UR = direct({E-T*j-g*k for j in range(B0) for k in range(ell)},
                {-x for x in W})
    short = {2*g+x for x in U0}
    I1 = [T*t*i for i in range(N)]
    I2 = [T*(C*N+N*j) for j in range(N)]
    Y0 = 3*g+max(U0)
    # Exclude a whole interval at each right group, including its buffer.
    starts = I1+I2
    near = [s for s in starts if s+Y0+g+3*w >= min(UR)]
    right_arc = {(E+i) % g for i in range(1-B0*T-2*w, v+2*w+1)}
    blocked = {(a-s-Y0-j) % g for s in near
               for a in right_arc for j in range(w+1)}
    assert 0 in blocked and len(blocked) < g
    theta = min(set(range(g))-blocked)
    Y = Y0+theta
    shifts = [Y+i for i in starts]
    assert min(y-x-w for x, y in zip(shifts, shifts[1:])) >= 2*w
    left_main = direct({Y+i for i in I1}, U1)
    right_main = direct({Y+i for i in I2}, U2)
    U = disjoint((UL, short, left_main, right_main, UR))
    assert min(U) == 0 and max(U) == E
    h0 = C*N*T+w
    h1 = (N*N+(C-t-1)*N)*T-w
    assert d-1-h1 < ell*g and h0 <= n*(e*a*a+v//n)
    # Check the index equation independently by enumerating all N^2 gaps.
    index = {(y-x)//T: (i, j) for i, x in enumerate(I1)
             for j, y in enumerate(I2)}
    assert len(index) == N*N
    for f in range(C*N, N*N+(C-t-1)*N+1):
        i, j = index[f]
        assert i == (-f*pow(t, -1, N)) % N
        assert I2[j]-I1[i] == f*T

    dw = Counter(y-x for x in W for y in W)
    sw = Counter(y+x for x in W for y in W)
    short_bound = np.array([dw[r]+dw[r-n] for r in range(n)])
    far_bound = np.array([sw[r]+sw[n+r] for r in range(n)])
    edge_bound = np.array([sw[r] for r in range(n)])
    ref = None
    rulers = []
    for sign, Vsign in [("+", V), ("-", {v-x for x in V})]:
        pieces = [direct(X, Vsign) for X in (UL, short, left_main, right_main, UR)]
        marks = disjoint(pieces)
        rulers.append(marks)
        assert marks == direct(U, Vsign)
        assert min(marks) == 0 and max(marks) == d-1
        left, low, first, second, right = pieces
        assert min(low)-max(left) >= g-v
        assert min(shifts)-max(low) >= 2*w
        for s in near:
            assert all(r <= s+Y-2*w or r >= s+Y+3*w for r in right)
        short_counts = counts(max(low)-min(low)+1, low)[1:h0]
        assert np.all(short_counts >= short_bound[np.arange(1,h0) % n])
        far_counts = counts(d, left, right)[h1+1:][::-1]
        goal = far_bound[np.arange(len(far_counts)) % n]
        goal[:n] = edge_bound
        assert np.all(far_counts >= goal)
        assert min(short_counts) > 0 and min(far_counts) > 0

        X1, X2 = direct(U1, Vsign), direct(U2, Vsign)
        delta = Counter(y-x for x in X1 for y in X2)
        by_residue = Counter((y-x) % T for x in X1 for y in X2)
        assert len(by_residue) == T and min(delta) < 0 < max(delta)
        for diff in delta:
            for h in (h0+(diff-h0) % T, h1-(h1-diff) % T):
                i, j = index[(h-diff)//T]
                assert I2[j]+diff-I1[i] == h
        cross = counts(d, first, second)[h0:h1+1]
        pattern = np.array([by_residue[r] for r in range(T)])
        assert np.array_equal(cross, pattern[np.arange(h0,h1+1) % T])
        all_counts = counts(d, marks)
        assert np.all(all_counts > 0)
        assert int(all_counts.sum()) == len(marks)*(len(marks)+1)//2
        if ref is None:
            ref = all_counts, delta
        else:
            assert np.array_equal(ref[0], all_counts) and ref[1] == delta
        unaffected = int(np.count_nonzero(cross == all_counts[h0:h1+1]))
        assert unaffected > 0
        print(f"  sign={sign} marks={len(marks)} short_lags={h0-1} "
              f"middle_lags={len(cross)} far_lags={len(far_counts)} "
              f"unaffected={unaffected}")
    assert rulers[0] != rulers[1]
    print(f"  d={d} T={T} N={N} phase={theta}/{g}, "
          f"all {d} nonnegative multiplicities agree")


def high(n, F, G):
    """Use the unmodified high mask, including the terminal low offsets."""
    M = (1, 2, 5, 15, 17)
    A = 6
    z = 2*A
    L, H = 5*z*n, 5*z*21
    T = L*H
    tau = T//n
    bases = [L*(21+A*H)*j for j in range(5*z)]
    late = [L*(x+A*H*(5*z+i)) for i, x in enumerate(M)]
    all_bases = sorted(bases + late)
    assert min(y-x for x,y in zip(all_bases, all_bases[1:])) >= (A-1)*T
    star = {x//n for x in bases} | {x//n+j for x in late for j in range(z)}
    assert len(star) == len({x % tau for x in star}) == 10*z
    assert {abs(x-y) for x in star for y in star if abs(x-y) < tau} == set(range(z))
    EL = set(range(0, tau, z))
    assert direct(EL, range(z)) == set(range(tau))
    V = direct(bases, F) | direct(late, direct(range(0, n*z, n), G))
    assert len(V) == 5*z*(len(F)+len(G))
    deficits = {max(V)-x+y for x in V for y in V}
    assert {n*j+f+max(G)-g for j,f,g in product(range(z), F, G)} <= deficits
    print(f"  n={n} T={T} high digits={len(star)} low offsets={len(V)} "
          f"normalized left digits={len(EL)}")
    return M, A, z, L


def gap_mask():
    """Check all reflected seams and the simultaneous 15-part separation."""
    root, p = 8, 64
    b = root**2
    n = 2*b*p
    M, A, z, L = high(n, {0}, {0})
    red = {i for i in range(-n//2, n//2) if i % p}
    R = {0} | {sign*A*n+i for sign in (-1, 1) for i in red}
    Z = range(0, z*n, n)
    shifted = direct(R, {-j for j in Z})
    assert max(shifted)-min(shifted) < L
    for j in range(z):
        assert all(-j*n+i in shifted for i in red)
        assert -j*n in shifted
    clusters = sorted((L*x + sign*A*n + (min(red) if sign else 0),
                       L*x + sign*A*n + (max(red) if sign else 0))
                      for x in M for sign in (-1, 0, 1))
    assert max(y-x for x,y in clusters) <= n
    least = min(q[0]-r[1] for r,q in zip(clusters, clusters[1:]))
    assert least >= (A-1)*n
    print(f"  Reflected neighbor checks={z*len(red)}, clusters={len(clusters)}, "
          f"minimum gap={least}")

    digits = set(range(root)) | set(range(0, b, root))
    W = direct(digits, range(0, n, b))
    assert {y-x for x in digits for y in digits} >= set(range(-root+1, root))
    assert {(y-x) % b for x in digits for y in digits} == set(range(b))
    assert {x+y for x in digits for y in digits} >= set(range(b))
    dw = Counter(y-x for x in W for y in W)
    sw = Counter(y+x for x in W for y in W)
    for r in range(n):
        assert dw[r if 2*r <= n else r-n] >= n//(2*b)
        assert sw[r] >= r//b+1 and sw[r]+sw[n+r] >= n//b

    # Exact rank certificate for the periodic auxiliary group. The
    # primitive 64th complex root has polynomial X^32+1. Reducing that
    # polynomial modulo 257 allows substitution of 3^4. A nonzero
    # determinant modulo 257 implies a nonzero complex determinant.
    prime = 257
    rho = pow(3, 4, prime)
    assert pow(rho, 32, prime) == prime-1
    ranks = []
    for phase in range(b):
        residues = sorted(digits | {(phase-i) % b for i in digits})
        r = len(residues)
        matrix = [[pow(rho, i*j, prime) for j in residues] for i in range(r)]
        for j in range(r):
            pivot = matrix[j][j]
            assert pivot
            inv = pow(pivot, -1, prime)
            for i in range(j+1,r):
                scale = matrix[i][j]*inv % prime
                for h in range(j,r):
                    matrix[i][h] = (matrix[i][h]-scale*matrix[j][h]) % prime
        ranks.append(r)
    print(f"  Gap mask size={len(W)}, exact Vandermonde ranks "
          f"{min(ranks)}..{max(ranks)} for all {b} endpoint phases")


def ma_mask():
    """Check the actual two low-offset sets for a shortened MA(1) mask."""
    M = 10
    D = 6*M+6
    n = 100*D  # One replication, instead of M**4 in the theorem.
    F, G = set(range(0, 5*D, D)), {0, 3}
    high(n, F, G)
    forbidden = {x-y for S in (F,G) for x in S for y in S if x != y}
    prefix = isqrt(D)
    W = {x for x in range(prefix+1) if x % 6 < 3}
    for x in sorted(range(prefix+1, 4*n//5+1),
                    key=lambda v: sha256(str(v).encode("ascii")).digest()):
        if all(x+t not in W for t in forbidden):
            W.add(x)
    assert max(W)+max(F | G) < n
    for digit in (F, G):
        direct(W, digit)
        direct({-x for x in W}, digit)
    dw = Counter(y-x for x in W for y in W)
    sw = Counter(y+x for x in W for y in W)
    assert not any(dw[t] for t in forbidden)
    minimum = min(dw[t] for t in range(-55*n//100, 55*n//100+1)
                  if t not in forbidden)
    assert minimum > 0
    # Check every low difference, every pair of group types and both
    # choices of which side of a tie is the nearest high integer.
    for start, end in product((F,G), repeat=2):
        shifts = {x-y for x in start for y in end}
        for t in range(-n//2, n//2+1):
            assert max(dw[t+i] for i in shifts) >= minimum
    # Integer lower bounds on the actual number of terminal low pairs.
    sh = [sw[r]+sw[r-3] for r in range(11*n//10+1)]
    assert all(v > 0 for v in sh)
    factor = min(v*10000//(r+1) for r,v in enumerate(sh))
    positive = min(sh[r if r >= n//10 else r+n] for r in range(n))
    assert factor > 0 and positive > 0
    print(f"  MA mask size={len(W)}, minimum allowed short count={minimum}, "
          f"terminal count/(r+1)>={factor}/10000, "
          f"minimum after the first digit={positive}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    print("Reduced high template, full placement")
    full_placement()
    print("Gap mask and actual high template")
    gap_mask()
    print("Shortened MA(1) auxiliary mask and actual high template")
    ma_mask()
    print("All finite placement checks passed.")
