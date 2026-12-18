"""Finite integer checks of variable-width fibers. Python 3, stdlib only."""
from array import array
from math import log
from random import Random
from sys import byteorder


def offsets(U, M, r):
    step = M // r
    return set(range(0, U, step)) | {U - 1}


def band(U, M, r, direct=False):
    """Compute n_b by interval increments, then the mask-convolved counts."""
    assert 1 <= r <= M <= U
    t = M // r
    positions = offsets(U, M, r) | {U}
    delta = [0] * (U + 2)
    for b in positions:
        delta[max(0, b-M+1)] += 1
        delta[b+1] -= 1
    n = []
    curr = 0
    for b in range(U+1):
        curr += delta[b]
        n.append(curr)
        assert max(1, min(M, U-b) // t) <= curr <= 2*r+2
        if b <= U-M:
            assert curr >= r
    assert n[U] == 1
    counts = []
    for b in range(U):
        counts.extend([3*n[b]] + [n[b]+n[b+1]]*3)
    counts.append(3*n[U])
    if direct:
        # Independent enumeration of the actual two contributing fibers,
        # with both end masks, including all negative pre-mask differences.
        for mask in ((0, 1, 3), (0, 2, 3)):
            enumerated = [0]*(4*U+1)
            for a in range(M):
                for b in positions:
                    for i in mask:
                        for j in mask:
                            d = 4*(b-a) + j-i
                            if 0 <= d <= 4*U:
                                enumerated[d] += 1
            assert counts == enumerated
    if 4*M <= U:
        middle = counts[U+1:3*U]
        assert len(middle) == 2*U-1
        assert 2*r <= min(middle) <= max(middle) <= 12*r
    assert min(counts) > 0 and counts[-1] == 3
    inv = sum(1/c for c in counts)
    assert inv <= (10/3)*sum(1/c for c in n) + 1e-8
    assert sum(1/c for c in n) <= U/r + 3*t*(1+log(M)) + 1e-8
    return counts


def coarse_test(H=2304, seed=17):
    K, t = 2, 32
    x = H//4
    es = [2*H//3 + 16*K*K*b for b in (1, 2)]
    forbidden = {u for e in es for u in (e, e+1)}
    special = {x} | {x+u for u in forbidden}
    forced = special | set(range(t)) | set(range(H-t, H))
    blocked = {H-1-v for e in es for v in range(e-3, e+3)}
    assert not blocked & forced
    # A greedy independent set gives a feasible finite configuration.
    # Its density is not used to estimate the asymptotic success probability.
    order = sorted(set(range(H)) - forced - blocked)
    Random(seed).shuffle(order)
    coarse = forced.copy()
    for v in order:
        if all(v-u not in coarse and v+u not in coarse for u in forbidden):
            coarse.add(v)
    for u in forbidden:
        assert {a for a in coarse if a+u in coarse} == {x}
    assert set(range((9*H+19)//20, 11*H//20+1)) <= coarse
    ordinary = sum(1 << a for a in coarse-special)
    for u in range(H):
        assert bool(ordinary & (ordinary >> u)) == (u not in forbidden)
    return H, x, es, coarse


def complete_low(U):
    s = int(U**0.5)+1
    R = set(range(s)) | set(range(0, U, s)) | {U-1}
    assert set(range(U)) <= {a-b for a in R for b in R}
    return R


def lag_table(S, d):
    # Exact integer convolution, no Fourier rounding. Each base-2^16 digit
    # holds at most |S|, so no carry reaches any neighboring coefficient.
    assert min(S) == 0 and max(S) == d-1 and len(S) < 65536
    v = bytearray(2*d)
    w = bytearray(2*d)
    for y in S:
        v[2*y] = w[2*(d-1-y)] = 1
    prod = int.from_bytes(v, "little")*int.from_bytes(w, "little")
    counts = array("H")
    assert counts.itemsize == 2
    counts.frombytes(prod.to_bytes(4*d, "little")[2*(d-1):2*(2*d-1)])
    if byteorder != "little":
        counts.byteswap()
    assert len(counts) == d and counts[0] == len(S)
    assert 2*sum(counts) - len(S) == len(S)**2
    return counts


def whole(data, U, M, r0, r1, rem):
    H, x, es, coarse = data
    assert 1 <= r0 <= r1 <= M <= U and 0 <= rem < 4*U
    d = 4*U*(H+1) + rem
    assert d//(4*U)-1 == H
    R = complete_low(U)
    special = {x: range(M), 0: range(U)}
    for e, r in zip(es, (r0, r1)):
        special[x+e] = offsets(U, M, r)
        special[x+e+1] = [0]
    P = set()
    for l in coarse:
        if l == H-1:
            tail = list(range(4*U*l, d-3, 4))
            tail[-1] = d-4
            P.update(tail)
        else:
            P.update(4*(U*l+b) for b in special.get(l, R))
    A = {p+a for p in P for a in (0, 1, 3)}
    B = {p+a for p in P for a in (0, 2, 3)}
    assert len(A) == len(B) == 3*len(P)
    assert A != B and A != {d-1-b for b in B}
    assert len(A) <= 3*(H*len(R) + (len(es)+4)*U + M + len(es))
    table = lag_table(A, d)
    assert table == lag_table(B, d)
    assert min(table) >= 1
    for e, r in zip(es, (r0, r1)):
        start = 4*U*e
        assert list(table[start:start+4*U+1]) == band(U, M, r, direct=True)
        for S in (A, B):
            left = {a for a in S if a+start in S}
            assert left and all(4*U*x <= a < 4*U*x + 4*M for a in left)
    return d, len(A)


def run():
    n = total = 0
    for U in range(3, 37):
        for M in range(1, U+1):
            for r in range(1, M+1):
                counts = band(U, M, r, direct=True)
                n += 1
                total += len(counts)
    print("band (U,M,r) cases and lags", n, total, flush=True)
    for U, M, r in [(200000, 2000, 2000), (160001, 1599, 795), (120000, 1301, 651)]:
        v = band(U, M, r)
        print("stress U M r t | M*r/U | inv/(U/r) | min/max middle | last",
              U, M, r, M//r, round(M*r/U, 5), round(sum(1/c for c in v)*r/U, 6),
              min(v[U+1:3*U]), max(v[U+1:3*U]), v[-1], flush=True)
    data = coarse_test()
    print("H x es coarse size", data[:3], len(data[-1]), flush=True)
    configs = [(5, 1, 1, 1, 0), (7, 3, 1, 3, 1), (8, 4, 2, 3, 4),
               (9, 7, 2, 7, 33), (13, 3, 1, 2, 48), (17, 4, 2, 4, 65),
               (22, 5, 1, 5, 85), (24, 6, 2, 5, 92)]
    lags = 0
    for args in configs:
        d, size = whole(data, *args)
        print("U M r0 r1 rem | d size", *args, d, size, flush=True)
        lags += d
    print("full ruler cases and all lags", len(configs), lags)
    print("all checks passed")


if __name__ == "__main__":
    run()
