"""Exact checks of both Schur cutoffs. No third-party packages required."""
from functools import cache
from math import comb, factorial, prod
from sys import argv


def partitions(k, largest=None):
    if k == 0:
        yield ()
        return
    for row in range(min(k, largest or k), 0, -1):
        for tail in partitions(k-row, row):
            yield (row,) + tail


@cache
def parents(shape):
    result = []
    for i, w in enumerate(shape):
        if i == len(shape)-1 or w > shape[i+1]:
            result.append(shape[:i] + ((w-1,) if w > 1 else ()) + shape[i+1:])
    return result


@cache
def dim(shape):
    return sum(dim(p) for p in parents(shape)) if shape else 1


def transpose(shape):
    return tuple(sum(row > i for row in shape) for i in range(shape[0] if shape else 0))


def frob(shape):
    d = sum(row > i for i, row in enumerate(shape))
    return tuple(row-i-1 for i, row in enumerate(shape[:d]))


def signed_sums(shapes, m, width):
    # At the cut j, a participating shape receives its number of incoming
    # paths. Propagate separately to every later degree by adding one box.
    prev = {}
    for k, layer in enumerate(shapes):
        now = {}
        weights = [(-1)**(k-j)*comb(k, j) for j in range(k+1)]
        for lam in layer:
            paths = [0]*k
            for p in parents(lam):
                for j, value in enumerate(prev[p]):
                    paths[j] += value
            size = (lam[0] if lam else 0) if width else len(lam)
            paths.append(dim(lam) if size <= m else 0)
            now[lam] = paths
            yield lam, sum(w*v for w, v in zip(weights, paths))
        prev = now


def main(maxk):
    shapes = [list(partitions(k)) for k in range(maxk+1)]
    data = {l: (sum(l), frob(l), frob(transpose(l))) for layer in shapes for l in layer}
    total = nz = edge = toprow = 0
    for layer in shapes:
        assert sum(dim(l)**2 for l in layer) == factorial(sum(layer[0]))
    for m in range(maxk+2):
        for width in (False, True):
            masses = [0]*(maxk+1)
            for lam, value in signed_sums(shapes, m, width):
                k, a, b = data[lam]
                if width:
                    a, b = b, a
                denominator = prod(comb(t+m, m) for t in a)
                numerator = (-1)**(k+m*len(a)) * prod(comb(t, m) for t in b)
                assert value * denominator == numerator * dim(lam), (lam, m, width)
                assert bool(value) == all(t >= m for t in b), (lam, m, width)
                assert abs(value) <= 2**k * dim(lam)
                masses[k] += value**2
                if all(t >= m for t in a):
                    masses[k] -= dim(lam)**2
                total += 1
                nz += int(value != 0)
                edge += int(bool(b) and b[-1] == m)
                toprow += int(bool(b) and b[-1] == m-1)
            assert not any(masses)
    print(f"degrees 0..{maxk}, thresholds 0..{maxk+1}, length and width tested separately")
    print(f"partitions={len(data)}, exact identities={total}, nonzero={nz}, zero={total-nz}")
    print(f"nonempty at equality={edge}, one below threshold={toprow}")
    print("All integer and Plancherel mass checks passed.")


if __name__ == "__main__":
    main(int(argv[1]) if len(argv) > 1 else 26)

