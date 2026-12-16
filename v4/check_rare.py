"""Integer and rational finite checks for the two-run MA(1) main blocks.

Only the main block templates are tested. A fixed greedy ordering gives
finite fillers whose actual coverage is counted, independently of the
probabilistic existence argument. The filter uses exactly the available
filler pairs in one fixed high solution and one common translation.
"""
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from math import lcm


def direct(a, b, sign=1):
    values = {x+sign*y for x in a for y in b}
    assert len(values) == len(a)*len(b)
    return values


def fillers(D, p, F, G):
    forbidden = {a-b for block in (F, G) for a in block for b in block if a != b}
    cross = direct(F, G, -1)
    red, blue = set(), set()
    vertices = [(c, x) for c in (0, 1) for x in range(10*D, 90*D)]
    for c, x in sorted(vertices, key=lambda v: sha256(str(v).encode("ascii")).digest()):
        here, other, sign = (blue, red, -1) if c else (red, blue, 1)
        if any((x+a) % p in here for a in forbidden):
            continue
        if not any((x+sign*a) % p in other for a in cross):
            here.add(x)
    X = direct(red, G, -1)
    Y = direct(blue, F, -1)
    assert X.isdisjoint(Y)
    # Every cyclic filler displacement, using disjoint binary digits.
    left = sum(1 << x for x in X)
    right = sum(1 << y for y in Y)
    minimum = min((((left << i) | (left >> (p-i))) & right).bit_count()
                  for i in range(1, p))
    assert minimum*1000 >= p
    return red, blue, minimum


def variance(W, denom):
    # Left and right vertices are in independent blocks. For each side
    # X_i=(epsilon_i-epsilon_{i-1})/sqrt(2). The two discrete differences
    # give the coefficient array of the innovation products.
    out = Counter()
    for (x, y), c in W.items():
        out[x, y] += c
        out[x-1, y] -= c
        out[x, y-1] -= c
        out[x-1, y-1] += c
    return Fraction(sum(c*c for c in out.values()), 4*denom*denom)


def filter_check(M, X, red_starts, blue_ends, min_count):
    w = M//4
    # Position M/2 lies in the common interval, with room for both tents.
    hat = {x: w-abs(x-M//2) for x in range(M//2-w+1, M//2+w)}
    assert hat.keys() <= X
    mass = Counter()
    for x, a in hat.items():
        for y, b in hat.items():
            mass[y-x] += a*b
    # Shift s is relative to the central lag. Only these ordinary pairs
    # from the same two blocks enter the correction.
    by_shift = {s: [x for x in red_starts if x+s in blue_ends]
                for s in mass if s}
    assert min(map(len, by_shift.values())) >= min_count
    scale = lcm(*(len(row) for row in by_shift.values()))
    denom = mass[0]*scale
    core = {(x, y): a*b*scale for x, a in hat.items() for y, b in hat.items()}
    repair = {(x, x+s): -mass[s]*(scale//len(row))
              for s, row in by_shift.items() for x in row}
    assert core.keys().isdisjoint(repair)
    combined = {**core, **repair}
    sums = Counter()
    for (x, y), value in combined.items():
        sums[y-x] += value
    assert sums[0] == denom
    assert all(sums[s] == 0 for s in sums if s)
    a, b, c = (variance(T, denom) for T in (core, repair, combined))
    assert a == Fraction(9, (2*w*w+1)**2)
    bound = sum(Fraction(4*mass[s]**2, mass[0]**2*len(row))
                for s, row in by_shift.items())
    assert 0 < b <= bound
    assert c == a+b  # In these examples the two arrays are far apart.
    print(f"  tent width={w}, core variance={a}, nuisance masses all zero")
    print(f"  correction terms={len(repair)}, variance of full estimate "
          f"in [{int(c*10**12)}, {int(c*10**12)+1}] * 10^(-12)")


def test(M, B, z):
    assert M % 10 == 0 and z >= 5
    D = 6*M+6
    p, n = 100*D, 100*D*B
    F = tuple(D*i for i in range(5))
    G = (0, 3)
    R0 = set(range(4, M+1, 2))
    S0 = set(range(0, 4*D+M+1, 5))
    rf, sf, minimum = fillers(D, p, F, G)
    copies = tuple(p*i for i in range(B))
    R = R0 | direct(rf, copies)
    S = direct(S0 | sf, copies)
    for block in (R, S):
        for digit in (F, G):
            vals = direct(block, digit)
            assert min(vals) >= 0 and max(vals) < n
    X = direct(R0, G, -1)
    assert len(X) == M-2 and set(range(3, M-1)) <= X
    left = direct(R0 | rf, G, -1)
    right = direct(S0 | sf, F, -1)
    assert {x % p for x in left} & {y % p for y in right} == X
    rp, sp = direct(R, F), direct(S, G)
    for block, targets in ((rp, direct(R0, F)), (sp, direct(direct(S0, copies), G))):
        assert all((x+i) % n not in block for x in targets for i in (-1, 1))

    mask = (1, 2, 5, 15, 17)
    m, P = len(mask), 21
    L, H = n*z*m, m*z*P
    T = L*H
    V1 = [(P+3*H)*j for j in range(m*z)]
    V2 = [x+3*H*(m*z+i) for i, x in enumerate(mask)]
    J = tuple(n*j for j in range(z))
    low2 = direct(J, G)
    v = L*max(V2)+max(low2)
    chosen = [(u, f0, g0) for u in mask for f0 in V1 for g0 in V2
              if (g0-f0-u) % H == 48]  # 48 is 6 modulo 21.
    (u, f0, g0), = chosen
    high_left = L*(u+f0)
    # Test every rare low digit with this high solution, including the
    # seam j=z-1, checking ordinary differences before reducing modulo T.
    for a in range(0, L, p):
        i, b = divmod(a, n*z)
        j, a0 = divmod(b, n)
        starts = set()
        for r0 in R0:
            for g in G:
                x = r0-g
                (f,) = [f for f in F if (x+f) % 5 == 0]
                s = a0+x+f
                assert s in S
                xp, yp = high_left+r0+f, L*g0+s+n*z*i+n*j+g
                xm, ym = L*u+r0+v-L*g0-n*j-g, s+n*z*i+v-L*f0-f
                assert xp-high_left in rp and s+g in sp
                assert xm == L*u+v-L*g0-n*j+x
                assert ym == v-L*f0+a-n*j+x
                assert yp-xp == ym-xm == L*g0-high_left+a
                assert (ym-xm) % T == 48*L+a
                starts.add(xm)
        assert len(starts) == len(X)

    # Independently count all four orientations at one selected residue,
    # without assuming anything about which direction contributes.
    a = 2*n+n*z
    target = 48*L+a
    heads = {base % H: (base, digit)
             for group, digit in ((V1, F), (V2, low2)) for base in group}
    assert len(heads) == m*(z+1)
    ylow = {f0_: direct(direct(S, digit), [n*z*i for i in range(m)])
            for f0_, digit in ((0, F), (1, low2))}
    assert all(max(y) < L for y in ylow.values())
    count = 0
    for label in mask:
        for base, digit in heads.values():
            shift = L*(label+base)+target
            for r0 in R:
                for g in digit:
                    k, v0 = divmod(shift+r0+g, L)
                    row = heads.get(k % H)
                    if row is not None and v0 in ylow[int(row[1] is low2)]:
                        assert base == f0 and row[0] == g0
                        count += 1
    assert count == M-2
    print(f"M={M} p={p} n={n} z={z} T={T}")
    print(f"  nonzero cyclic shifts={p-1}, minimum filler count={minimum}, "
          f"main multiplicity at least {minimum*B} outside the rare class")
    print(f"  rare low digits={L//p}, selected count={count}, "
          f"consecutive reflected subrun={M-4}")
    # At the chosen a, taking s in the same p-copy as r0 realizes
    # the two displayed low sets exactly. Both sides have the same
    # translations as the special pairs at that a.
    filter_check(M, X, direct(direct(rf, copies), G, -1),
                 direct(direct(sf, copies), F, -1), minimum*B)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions are required.")
    for params in [(10, 1, 5), (20, 2, 6), (40, 2, 7)]:
        test(*params)
    print("All MA(1) main-block and rational filter checks passed.")
