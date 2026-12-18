"""Small, deterministic checks for four-regimes.tex. No simulation of minimax risks."""
import numpy as np

def weight_updates(rng):
    W = 384
    delta = 0.08
    k = np.arange(W)
    good = skipped = 0
    lost = 0.
    for _ in range(20):
        w, S = np.ones(W), np.zeros(W)
        for j in range(120):
            x = np.cos(2*np.pi*k*rng.integers(1,W+1)/W)
            if any(abs(np.mean(f*g))>delta for g in [x,2*x*x-1] for f in [w,w*w,w*S]):
                skipped += 1
                continue
            y = rng.uniform(-1,1)
            lam = np.sign(y)*rng.random()/8
            new_w = w*(1+lam*x)
            new_S = S+y*x
            assert np.mean(new_w**2) <= (1+lam**2)*np.mean(w*w)+2*delta
            assert np.mean(new_w*new_S-w*S) >= -2*delta + lam*y*(np.mean(w)-delta)/2 - 1e-13
            u = new_w*(new_w>np.exp(.5))
            assert np.mean(u) <= np.exp(-.5)*np.mean(new_w**2)
            assert np.mean(u*new_S) <= (j+1)*np.mean(u)
            w, S = new_w-u, new_S
            good += 1
            lost += np.mean(u)
    print('Scaled stress test of weighted score and second moment, successful/skipped:', good, skipped, 'total removed over 20 runs:',round(lost,5))

def fejer(t,N):
    return np.abs(np.sinc(N*t)/np.sinc(t))**2*N

def reconstruct(rng):
    error = 0.
    for B in range(2,40):
        grid = np.arange(8*B)/(8*B)
        freqs = np.arange(1-2*B,2*B)
        z = rng.normal(size=freqs.size)+1j*rng.normal(size=freqs.size)
        N = lambda t: np.exp(2j*np.pi*t[:,None]*freqs)@z
        target = rng.random(30)
        t = (target[:,None]-grid[None,:]+.5)%1-.5
        V = 2*fejer(t,4*B)-fejer(t,2*B)
        assert np.all(np.mean(abs(V),axis=1)<3+1e-10)
        error = max(error,np.max(abs(V@N(grid)/(8*B)-N(target))))
    assert error < 1e-9
    print('Reconstruction with shifted grid, 1140 evaluations, max error:',error)

def comb():
    from collections import defaultdict
    counts = defaultdict(list)
    for d in range(5,16):
        for mask in range(1<<(d-2)):
            s = [0]+[i+1 for i in range(d-2) if (mask>>i)&1]+[d-1]
            a = np.array(s)
            c = tuple(np.bincount(np.abs(a[:,None]-a).ravel()))
            counts[c].append(set(s))
    def factor(s):
        result = []
        s = set(s)
        while s:
            j=min(s)
            block={j,j+1,j+3}
            if not block.issubset(s):
                return []
            result.append(j)
            s.difference_update(block)
        return result
    families = members = 0
    for c, sets in counts.items():
        if not any(factor(s) for s in sets):
            continue
        families+=1
        for s in sets:
            members+=1
            assert factor(s) or factor({max(s)-i for i in s})
            assert not any(set(range(i,i+4)) <= s for i in s)
    print('Homometry classes containing the 0,1,3 direct factor for d=5..15:',families,'members:',members)

if __name__ == '__main__':
    rng = np.random.default_rng(609827)
    weight_updates(rng)
    reconstruct(rng)
    comb()
