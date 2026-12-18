"""Independent finite checks of fwd-ruler.md. Requires NumPy.
Use explicit complete homometric integer rulers, not sampled abstract blocks.
No asymptotic or statistical conclusions are drawn from these tests.
"""
import numpy as np

rng = np.random.default_rng(98571464)


def kernel_check():
    x = np.r_[np.linspace(0., 1., 129), 10.**-np.arange(1, 15)]
    extreme, near = 0., 0.
    sizes = list(range(8, 70)) + [127, 256, 511, 1023, 2026]
    for p in sizes:
        u = x[:, None] + np.arange(p)
        u = np.where(u > p/2, u-p, u)
        d = (2*p-1)*np.sinc((2*p-1)*u/p)/np.sinc(u/p)
        values = np.abs(d-np.roll(d, -1, axis=1)).sum(axis=1)/p
        extreme = max(extreme, float(values.max()))
        near = max(near, float(values[-1]))
    assert extreme < 30
    print('kernel', len(x)*len(sizes), 'max', extreme, 'near pole', near)


def base(h, blocks, bands):
    """Insert required short intervals and fill missing lags greedily."""
    forced = {0, h-1}
    for start, length in blocks:
        forced.update(range(start, start+length))
    if min(forced) < 0 or max(forced) >= h:
        return None
    forbidden = []
    for center, length in bands:
        for shift in range(1-length, length):
            lag = center + shift
            if sum(u+lag in forced for u in forced) != length-abs(shift):
                return None
            forbidden.append(lag)
    assert len(set(forbidden)) == len(forbidden)
    offsets = np.r_[forbidden, -np.array(forbidden, dtype=int)]
    covered = np.zeros(h, dtype=bool)
    possible = np.ones(h, dtype=bool)
    pts = set()

    def add(t):
        if t in pts:
            return
        pts.add(t)
        covered[np.abs(t-np.fromiter(pts, dtype=int))] = True
        bad = t + offsets
        possible[bad[(0 <= bad) & (bad < h)]] = False

    for start in sorted(forced):
        add(start)
    possible[list(pts)] = True
    for lag in range(h-1, 0, -1):
        if covered[lag]:
            continue
        choices = np.flatnonzero(possible[:-lag] & possible[lag:])
        if not len(choices):
            return None
        start = int(rng.choice(choices))
        add(start)
        add(start+lag)
    arr = np.array(sorted(pts))
    cnt = np.bincount((arr[None, :] - arr[:, None]).ravel()+h-1)
    assert covered.all() and cnt.min() > 0
    for center, length in bands:
        for shift in range(1-length, length):
            assert cnt[h-1+center+shift] == length-abs(shift)
    return arr


def make_base(layers, high=False):
    # high uses one common center and singleton representatives
    spread = 1 if high else max(p for _, p in layers)
    size = sum(m for m, _ in layers)
    step = 2*spread + 1
    start = 18*step*size*(1 if high else len(layers))
    for h in range(start, 8*start, start//5+1):
        pairs = []
        blocks = set()
        bands = []
        offset = 0
        for j, (m, p) in enumerate(layers):
            p = 1 if high else p
            left = h//4 + (0 if high else j*(step*size+3*spread))
            edges = []
            for _ in range(m):
                right = left + 2*h//3 + offset
                blocks.add((left, p))
                blocks.add((right, p))
                bands.append((right-left, p))
                edges.append((left, right))
                offset += step
            pairs.append(edges)

        for _ in range(3):
            points = base(h, blocks, bands)
            if points is not None:
                return h, points, pairs
    raise ArithmeticError('No base ruler found')


def Fourier(p):
    t = np.arange(p)
    cols = [np.ones(p)/np.sqrt(p)]
    for f in range(1, (p+1)//2):
        cols += [np.sqrt(2/p)*trig(2*np.pi*f*t/p)
                 for trig in (np.cos, np.sin)]
    if p % 2 == 0:
        cols.append((-1.)**t/np.sqrt(p))
    F = np.array(cols).T
    assert np.max(np.abs(F.T @ F-np.eye(p))) < 1.e-12
    return F


def count(points, d):
    # Exact integer counts, avoiding an exhaustive dense difference matrix
    # when the number of points is large.
    c = np.zeros(d, dtype=np.int64)
    for i, u in enumerate(points):
        c[points[i:]-u] += 1
    return c


def model(layers):
    h, u, low = make_base(layers)
    k, v, high = make_base(layers, high=True)
    stride = 2*h-1
    d = stride*(k-1)+h
    A = np.sort((stride*v[:, None]+u).ravel())
    B = np.sort((stride*(k-1-v[:, None])+u).ravel())
    ca, cb = count(A, d), count(B, d)
    assert ca.min() > 0 and np.array_equal(ca, cb)
    assert np.all(A[1:] > A[:-1]) and np.all(B[1:] > B[:-1])
    assert np.any(A != B) and np.any(A != d-1-B[::-1])
    lag_coefs = np.zeros(d)
    spectral = 0.
    predicted = 0.
    shift_pred = 0.
    copies = 0
    layouts = []
    for j, (m, p) in enumerate(layers):
        q = p//8
        gamma = 1./(500*(j+1)**2*np.sqrt(m))
        z = rng.normal(size=(q, m))
        z /= np.linalg.norm(z, axis=1, keepdims=True)

        rr = np.arange(1-p, p)
        W = np.zeros((p, m))
        for a in range(1, q+1):
            for f in (2*a-1, -(2*a-1)):
                W[f] = z[a-1]
            for f in (2*a, -2*a):
                W[f] = -z[a-1]
        b = np.fft.ifft(W, axis=0)
        assert np.max(np.abs(b.imag)) < 1.e-12
        assert np.max(np.abs(b[0])) < 1.e-12
        F = Fourier(p)
        targets = [np.diag(F.T @ (b.real[(np.arange(p)[:,None]-np.arange(p))%p,i]) @ F)
                   for i in range(m)]
        xs = [x + stride*X for (x, _), (X, _) in zip(low[j], high[j])]
        assert len(set(xs)) == 1
        leaves = []
        pairs = []
        freq = []
        for i, ((x, y), (X, Y)) in enumerate(zip(low[j], high[j])):
            lag = y-x+stride*(Y-X)
            assert 3*d/5 <= lag <= 4*d/5
            freq.append(lag)
            assert np.array_equal(ca[lag+rr], p-np.abs(rr))
            lag_coefs[lag+rr] = gamma*b.real[rr, i]
            predicted += 16*gamma**2/p*(d-lag)*(z[:,i]@z[:,i])
            leaves.append(y+stride*Y)
            pairs += [x+stride*(k-1-Y), y+stride*(k-1-X)]
        assert len(set(np.diff(freq))) <= 1
        D = np.zeros((p, m))
        for a in range(q):
            D[4*a+1:4*a+3] = z[a]
            D[4*a+3:4*a+5] = -z[a]
        assert np.max(np.abs(D-np.array(targets).T)) < 1.e-11
        layouts.append((p, [xs[0]]+leaves, pairs, F, gamma*D))
        spectral += 60*gamma*np.abs(z).sum(axis=1).max()
        copies += 4*q
        shift_pred += 8*gamma**2*np.sum(z**2)

    err = 0.
    for role, points in enumerate((A, B)):
        active = []
        for p, centers, neighbors, F, D in layouts:
            starts = (centers, neighbors)[role]
            pos = np.concatenate([x+np.arange(p) for x in starts])
            assert np.isin(pos, points).all()
            assert len(np.unique(pos)) == len(pos)
            if active:
                assert np.max(np.abs(lag_coefs[np.abs(pos[:,None]-np.concatenate(active))])) == 0.
            active.append(pos)
            physical = lag_coefs[np.abs(pos[:,None]-pos)]
            V = np.kron(np.eye(len(starts)), F)
            target = np.zeros_like(physical)
            for i in range(D.shape[1]):
                x, y = ((0, i+1), (2*i, 2*i+1))[role]
                a, b = slice(p*x, p*x+p), slice(p*y, p*y+p)
                target[a,b] = np.diag(D[:,i])
                target[b,a] = np.diag(D[:,i])
            err = max(err, np.max(np.abs(V.T @ physical @ V - target)))
    assert err < 1.e-12
    nonzero = np.flatnonzero(lag_coefs)
    actual = 2*(d-nonzero) @ (lag_coefs[nonzero]**2)
    assert abs(actual-predicted) < 1.e-12*actual
    shift = 2*ca[nonzero] @ (lag_coefs[nonzero]**2)
    assert abs(shift/shift_pred-1.) < 1.e-12
    theta = rng.uniform(0., 2*np.pi, 2000)
    sym = 2*np.cos(theta[:,None]*nonzero) @ lag_coefs[nonzero]
    assert np.max(np.abs(sym)) <= spectral < 1.
    print('d', d, 'points', len(A), 'layers', len(layers),
          'copies', copies, 'full loss rel err', abs(actual-predicted)/actual,
          'sample rel err', abs(shift/shift_pred-1.), 'block max err', err)


if __name__ == '__main__':
    kernel_check()
    for config in [[(2,8)], [(3,9)], [(2,17)], [(2,8), (2,9)],
                   [(2,16), (1,9)], [(3,8), (1,8), (1,8)],
                   [(2,9), (1,17)], [(2,9), (1,9), (1,9)]]:
        model(config)
