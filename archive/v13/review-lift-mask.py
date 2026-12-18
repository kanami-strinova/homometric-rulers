"""Exact finite checks of the final extension and the two reflected masks."""

from random import Random


H, K, t, seed = 1536, 1, 48, 137
x, e = H // 4, 2 * H // 3 + 16
forbidden = {e, e + 1}
special = {x, x + e, x + e + 1}
forced = (set(range(t)) | set(range(H - t, H)) | special |
          set(range((9 * H + 19) // 20, 11 * H // 20 + 1)))
blocked = {H - 1 - u for u in range(e - 3, e + 3)}


def adjacent(v):
    return {y for u in forbidden for y in (v - u, v + u) if 0 <= y < H}


free = set(range(H)) - forced - blocked - set().union(*(adjacent(v) for v in forced))
rng = Random(seed)
marked = {v for v in sorted(free) if rng.random() < 1 / (20 * K)}
coarse = forced | {v for v in marked if not marked & adjacent(v)}
assert all({v for v in coarse if v + u in coarse} == {x} for u in forbidden)
ordinary = sum(1 << a for a in coarse - special)
assert all(ordinary & (ordinary >> u) for u in range(H) if u not in forbidden)
assert not adjacent(H - e) and H - e in blocked


def lift(U, R, d):
    base = set()
    for v in coarse:
        if v == H - 1:
            points = list(range(4 * U * v, d - 3, 4))
            points[-1] = d - 4
            base.update(points)
            continue
        offsets = range(U) if v in (0, x + e) else {0} if v in special else R
        base.update(4 * (U * v + a) for a in offsets)
    return base


def mask(base, offsets, d):
    points = {a + b for a in base for b in offsets}
    assert len(points) == 3 * len(base) and max(points) == d - 1 and min(points) == 0
    return sum(1 << p for p in points)


def count(bits, lag):
    return (bits & (bits >> lag)).bit_count()


cases = lags = 0
for U, R in [(4, {0, 1, 3}), (8, {0, 1, 4, 6, 7})]:
    assert set(range(U)) <= {a - b for a in R for b in R}
    for rem in range(4 * U):
        if rem % 4 > 1:
            continue
        d = 4 * U * (H + 1) + rem
        base = lift(U, R, d)
        A, B = mask(base, (0, 1, 3), d), mask(base, (0, 2, 3), d)
        assert A != B and A != int(bin(B)[2:][::-1], 2)
        for h in range(d):
            m = count(A, h)
            assert m == count(B, h) and m > 0
            if 4 * U * e <= h <= 4 * U * (e + 1):
                assert m == 2 + (h % 4 == 0)
        unblocked = base | {4 * ((H - e) * U + a) for a in R}
        assert count(mask(unblocked, (0, 1, 3), d), 4 * U * e) >= 6
        cases += 1
        lags += d

print("H K t e seed |S|", H, K, t, e, seed, len(coarse))
print("carry cases, lags", cases, lags)
