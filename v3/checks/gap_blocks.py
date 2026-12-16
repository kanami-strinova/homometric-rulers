"""Finite checks for a flat spectrum supported on a strict subarc.

Python standard library only. The block checks include all four orientations,
signed carries, and ordinary (not circular) neighborhoods. They do not apply
the integer completion lemma. The Fourier check uses rational bounds and
integer arithmetic, with no floating-point quadrature.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import factorial


def direct(a, b):
    values = {x+y for x in a for y in b}
    assert len(values) == len(a)*len(b)
    return values


def check_blocks(p, n, A):
    assert n % (2*p) == 0 and n > A >= 5
    z = n
    P, M = 21, (1, 2, 5, 15, 17)
    m = len(M)
    D = m*z
    L, H = n*z*m, D*P
    T = L*H
    offsets = tuple(i for i in range(1-n//2, n//2) if i % p)
    R = {0} | {A*n+i for i in offsets}
    S = set(range(0, n, p))
    Z = set(range(0, n*z, n))
    assert len(R) == n-n//p+1
    U1 = direct([L*x for x in M], R)
    U2 = direct(S, [n*z*i for i in range(m)])
    bases = [tuple((P+A*H)*i for i in range(D)),
             tuple(x+A*H*(D+i) for i, x in enumerate(M))]
    low = [{0}, Z]
    V = {L*f+t for row in (0, 1) for f in bases[row] for t in low[row]}
    v = max(V)
    assert len(V) == 2*m*z == len({e % T for e in V})
    assert ((len(U1)+len(U2))*len(V))**2 * P*n == T*4*m*m*(n+1)**2
    assert {abs(u-w) for u in V for w in V if abs(u-w) < T} == Z
    assert {v-u for u in V} >= Z
    left_digit = direct(range(n), [n*z*i for i in range(m)])
    assert direct(left_digit, Z) == set(range(L))
    X, Y = direct(U1, V), direct(U2, V)
    Xr, Yr = direct(U1, {v-u for u in V}), direct(U2, {v-u for u in V})

    # At each designated plus start the nearest other mark in its block
    # occurs at the beginning of the translated red group. The second
    # block is entirely blue. This tests distances, not independence.
    assert all(y % p == 0 for y in Y)
    radius = A*n-n//2
    for x0, f in product(M, bases[0]):
        x = L*(x0+f)
        assert x in X and x+radius+1 in X
        assert all(x+i not in X and x-i not in X for i in range(1, radius+1))

    # Every possible reflected start in the designated orientation,
    # including ones contributing to a nonunique high residue.
    usable = 0
    for x0, g, j in product(M, bases[1], range(z)):
        x = L*x0 + v-L*g-n*j
        assert x in Xr
        if j < z-A:
            for i in offsets:
                assert A*n+i in R and n*(j+A) in Z
                assert x+i == L*x0 + A*n+i + v-L*g-n*(j+A)
                assert x+i in Xr
            usable += 1

    # A low difference a plus carry e shifts the high histogram by e.
    # Group a's only if all orientations and carries have identical counts.
    high, digit = {}, {}
    witness = defaultdict(list)
    for o in product((0, 1), repeat=2):
        s, t = o
        high[o] = Counter()
        for x0, f, g in product(M, bases[s], bases[t]):
            r = (g-f-x0) % H
            high[o][r] += 1
            if o == (0, 1):
                witness[r].append((x0, f, g))
        digit[o] = Counter()
        for r0, u, i, j in product(R, U2, low[s], low[t]):
            e, a = divmod(u+j-r0-i, L)
            digit[o][a, e] += 1
            if a % p == 0:
                assert r0 == 0
                if o == (0, 1):
                    assert e == 0 and j == n*((a//n) % z) and u == a-j
    assert len(witness) == H
    keys = sorted((o, e) for o in high for e in {k[1] for k in digit[o]})
    shifted = [[high[o][(r-e) % H] for r in range(H)] for o, e in keys]
    groups = defaultdict(list)
    for a in range(L):
        profile = tuple(digit[o][a, e] for o, e in keys)
        main = sum(c for c, (o, e) in zip(profile, keys) if o == (0, 1))
        assert main == (n//p if a % p else 1)
        groups[a % p == 0, (a//n) % z == 0, profile].append(a)
    brute = None
    if len(X)*len(Y) <= 1_000_000:
        brute = Counter((y-x) % T for x in X for y in Y)
        assert brute == Counter((y-x) % T for x in Xr for y in Yr)

    total = rare = selected = boundary = 0
    minimum = T
    selected_high = [r for r in range(35, H-34) if r % P == 6]
    for (is_rare, j_zero, profile), digits in groups.items():
        counts = [0]*H
        for mult, hist in zip(profile, shifted):
            if mult:
                counts = [v0+mult*add for v0, add in zip(counts, hist)]
        total += len(digits)*sum(counts)
        if brute is not None:
            for a in digits:
                assert all(brute[a+L*r] == c for r, c in enumerate(counts))
        if not is_rare:
            minimum = min(minimum, min(counts))
            continue
        assert min(counts) >= 1
        rare += H*len(digits)
        for a in digits:
            j = (a//n) % z
            boundary += H*int(j >= z-A)
            assert all((a-i) % p != 0 for i in offsets)
        if j_zero:
            continue
        for r in selected_high:
            assert counts[r] == 1
            (x0, f, g), = witness[r]
            for a in digits:
                j = (a//n) % z
                x, y = L*(x0+f), L*g+a
                xr, yr = L*x0+v-L*g-n*j, a-n*j+v-L*f
                assert x in X and y in Y and xr in Xr and yr in Yr
                assert y-x == yr-xr and (y-x) % T == a+L*r
                selected += 1
    assert total == len(X)*len(Y) and rare*p == T
    assert boundary*p*z == A*T and minimum >= n//p
    assert selected == (L//p - L//(p*z))*len(selected_high) > 0
    print(f"p={p} n=z={n} A={A} T={T} profiles={len(groups)}")
    print(f"  pairs={total} rare={rare} selected_unique={selected} "
          f"boundary_rare={boundary} min_nonrare={minimum}")
    print(f"  plus_empty_radius={radius} reflected_starts={usable} "
          f"red_offsets={len(offsets)} brute_both_signs={brute is not None}")


def pi_interval():
    # Machin's identity. Each partial sum ends with a negative term.
    def atan(q):
        s = sum(F((-1)**i, (2*i+1)*q**(2*i+1)) for i in range(16))
        return s, s+F(1, 33*q**33)
    a, b = atan(5)
    c, d = atan(239)
    lo, hi = 16*a-4*d, 16*b-4*c
    scale = 10**20
    return F(int(scale*lo), scale), F(int(scale*hi)+1, scale)


def check_fourier(p, sizes):
    """Enclose the band integral at alpha=1/2, I centered at pi."""
    assert p > 2 and p % 2
    lo, hi = pi_interval()
    scale = 10**16
    # Enclose p*sin(pi*k/p)/pi, reducing by symmetry before Taylor
    # expansion. The last added uncertainty uses the Lipschitz bound.
    sine = {}
    for k in range(1, p):
        x = lo*min(k, p-k)/p
        assert 0 < x < lo/2
        s = sum((-1)**i*x**(2*i+1)/factorial(2*i+1) for i in range(14))
        a, b = p*s/hi, p*(s+x**29/factorial(29)+hi-lo)/lo
        sine[k] = int(scale*a)
        assert 0 < sine[k] <= scale*b <= sine[k]+2

    def coefficient(i):
        if i == 0:
            return scale
        j, k = divmod(abs(i), p)
        if not k:
            return 0
        return (-1)**(abs(i)+j)*(sine[k]//abs(i))

    def corr(h):
        if h == 0:
            return scale
        if h % 2 == 0:
            return 0
        value = int(2*scale/(hi*h))
        assert value <= 2*scale/(lo*h) <= value+2
        return (-1)**(h//2)*value

    for n in sizes:
        assert n % (2*p) == 0
        indices = range(1-n//2, n//2)
        b = {i: coefficient(i) for i in indices}
        assert b[0] == scale and all(b[i] == 0 for i in indices if i and i % p == 0)
        r = [corr(h) for h in range(n)]
        assert max(map(abs, b.values())) <= scale and max(map(abs, r)) <= scale
        # Absolute errors of scaled entries are <=3 for b and <=2 for r.
        # Both true sequences have magnitude <=1 by their integral formulas.
        q = F(sum(b[i]*b[j]*r[abs(i-j)] for i in indices for j in indices),
              scale**3)
        err = F(8*len(indices)**2, scale)
        norm = F(sum(t*t for t in b.values()), scale**2)
        norm_err = F(6*len(indices), scale)
        # Parseval tail = p - ||b||_2^2. The original p*1_I vanishes
        # throughout the support of f=2*1_{|theta|<=pi/2}.
        assert 0 < q-err <= q+err <= 2*(p-norm-norm_err)
        assert 2*(p-norm+norm_err) <= F(4*p*p, 9*(n//2-1))
        a = int((q-err)*10**9)
        b_upper = int((q+err)*10**9)+1
        print(f"p={p} n={n} alpha=1/2: residual variance in "
              f"[{a}, {b_upper}] * 10^(-9)")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so the assertions execute.")
    for args in [(3, 6, 5), (11, 22, 5), (11, 44, 5)]:
        check_blocks(*args)
    check_fourier(11, (22, 44, 88, 176, 352))
    print("All block and rational Fourier checks passed.")
