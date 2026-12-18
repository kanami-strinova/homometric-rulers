"""Independent finite checks of post-v17 grid formulas. Use python -B audit-grid.py."""
from math import ceil, log, sqrt
import numpy as np


def projection_floor():
    # Two possible variances, scalar identity projection, x = +/- 1/32.
    n = 4096
    kl = n / 2 * (2 / 63 - log(65 / 63))
    test_lower = 2 * (1 - sqrt(kl / 2))  # n times risk
    proposed = 0.25 * (1 + 3 * np.exp(-n / 4)) ** 2
    assert test_lower > proposed
    print("scalar n*lower, n*upper without sigma floor", test_lower, proposed)


def circulant():
    count = 0
    for k in range(1, 65):
        i = np.arange(k)
        V = np.exp(2j * np.pi * np.outer(i, i) / k) / sqrt(k)
        blocks = []
        for j in range(k // 2 + 1):
            v = V[:, sorted({j, (-j) % k})]
            P = v @ v.conj().T
            assert np.max(abs(P.imag)) < 1.e-12
            assert np.max(abs(P)) <= 2 / k + 1.e-12
            assert np.max(abs(P-P[0, (i[None, :]-i[:, None]) % k])) < 1.e-12
            blocks.append(P.real[0])
        B = np.array(blocks)
        gram = (B * np.r_[k, 2 * (k-i[1:])]) @ B.T
        assert np.max(abs(gram - np.diag(np.diag(gram)))) < 1.e-10
        assert abs(np.trace(gram)-k) < 1.e-10
        count += len(blocks)
    print("real Fourier projectors", count)


def stress(U, K, tail):
    # An actual complete ruler with long consecutive runs at both ends.
    d = K * U + tail
    S = np.unique(np.r_[0:37, 0:d:37, d-46:d])
    h = abs(S[:, None] - S)
    m = np.bincount(h.ravel(), minlength=d)
    m[1:] //= 2
    assert m.min() > 0
    # Change signs before constructing the perturbations.
    C = (h == 0).astype(float) - .5 * (h == 1)
    ev, vec = np.linalg.eigh(C)
    W = (vec / np.sqrt(ev)) @ vec.T
    b = U // 4 - 1
    centers = [0, U // 14]
    width = max(2, U // 130)

    def distance(z):
        return np.minimum.reduce([abs((z-c+U//2) % U - U//2)
                                  for c in [0, centers[1], -centers[1]]])

    def keep(z):
        return np.clip(distance(z)/width-1, 0, 1)

    assert np.sum(abs(np.fft.fft(keep(np.arange(U)))))/U <= 4**3 + 1.e-9
    s = np.arange(-b-1, b+2)
    rows = np.arange(ceil(b/8), b//4+1)
    lifts = count = 0
    peak = 0.
    min_sq, max_sq = np.inf, 0.
    for im in (0, 1):
        for k in range(im, K):
            ell = k * U
            w = (2 - int(k == 0)) * (d-ell)
            phase = np.exp(2j*np.pi*np.outer(rows, s)/b) * 1j**im
            base = phase.real * np.maximum(1-abs(s)/b, 0) / b
            z = base * keep(ell + s)
            D = 2 * z[:, 1:-1] - z[:, :-2] - z[:, 2:]
            offset = ell + s[1:-1]
            J = distance(offset) < width
            assert np.max(abs(D[:, J])) == 0
            Q = np.sum(m[abs(offset[~J])]) / U
            gram = U / w * (D * (d-abs(offset)) * (2-int(k==0))) @ D.T
            min_sq = min(min_sq, np.diag(gram).min())
            max_sq = max(max_sq, np.linalg.eigvalsh(gram)[-1])
            assert min_sq > 1.e-8
            for trace in D:
                a = np.zeros(d)
                a[offset[offset >= 0]] = trace[offset >= 0]
                R = W @ a[h] @ W
                peak = max(peak, np.sum(R*R)*U/Q)
                count += 1
            lifts += 1
    return count, lifts, min_sq, max_sq, peak


if __name__ == "__main__":
    projection_floor()
    circulant()
    results = np.array([stress(U, K, t) for U in [263, 384, 517]
                        for K in [1, 2, 4] for t in [0, U-1]])
    print("row coefficients, joint matrices, min individual, max joint, max whitened ratio")
    print(*np.sum(results[:, :2], axis=0).astype(int),
          np.min(results[:, 2]), *np.max(results[:, 3:], axis=0))
