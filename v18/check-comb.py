"""Scaled comb tests. Verify whole rulers and matrix identities, not asymptotics."""
from random import Random
import numpy as np

def find_layout():
    H = 188
    x = H//4
    es = (125,130)
    taboo = {e+a for e in es for a in (0,1)}
    holes = {H-1-e-s for e in es for s in range(-3,3)}
    fixed = {x}|{x+v for v in taboo}
    chosen = {0,H-1}|fixed
    order = sorted(set(range(H))-chosen-holes)
    Random(0).shuffle(order)
    for a in order:
        if not (taboo & {abs(a-b) for b in chosen}):
            chosen.add(a)
    plain = chosen-fixed
    assert all({a for a in chosen if a+v in chosen}=={x} for v in taboo)
    assert {abs(a-b) for a in plain for b in plain} == set(range(H))-taboo
    return H,x,es,plain

def histogram(points,d):
    N = 1 << (2*d-2).bit_length()
    z = np.zeros(N)
    z[list(points)] = 1
    y = np.fft.rfft(z)
    v = np.fft.irfft(y*y.conj(),N)[:d]
    assert np.max(abs(v-v.round())) < 1e-5
    return v.round().astype(np.int64)

def whole():
    H,x,es,plain = find_layout()
    pairs = lags = direct = inner = 0
    for step in (2,3,4,5):
        for L in (9,12,19,21):
            V, M = step*L, L//4
            P = {4*(V*c+s) for c in plain-{H-1} for s in range(V) if c==0 or s!=1}
            P.update(4*(V*x+step*i) for i in range(M))
            predicted = {}
            for e,rho in zip(es,(1,max(M//2,2))):
                stride = M//rho
                P.update(4*(V*(x+e)+s) for s in range(2*V)
                         if s%step or s%(step*stride)==0)
                base = [M if b%step else sum((b//step+t)%stride==0 for t in range(M))
                        for b in range(V+1)]
                for b,count in enumerate(base):
                    h = 4*(V*e+b)
                    predicted[h] = 3*count
                    if b%step==0:
                        assert rho <= count <= 2*rho
                    if b<V:
                        for delta in (1,2,3):
                            predicted[h+delta] = count+base[b+1]
            for rem in (0,1,2,3,4*V-1):
                d = 4*V*(H+1)+rem
                end = d-4
                bases = P|set(range(4*V*(H-1),end-end%4,4))|{end}
                S,T = [{b+s for b in bases for s in mask} for mask in ((0,1,3),(0,2,3))]
                assert len(S)==len(T)==3*len(bases) and max(S)==max(T)==d-1
                assert S!=T and S!={d-1-a for a in T}
                m = histogram(S,d)
                assert m.min()>0 and np.array_equal(m,histogram(T,d))
                assert all(m[h]==v for h,v in predicted.items())
                for h in (0,1,3,d//3,4*V*es[0],4*V*es[1]+4*step,d-4,d-1):
                    assert m[h]==sum(y+h in S for y in S)==sum(y+h in T for y in T)
                    direct += 1
                lags += d
                pairs += 1
                inner += len(predicted)
    print("Comb scaled nonmirror pairs, all FFT lags, direct lags, band lags:",pairs,lags,direct,inner)

def lift():
    rng = np.random.default_rng(134)
    cases = 0
    for d in range(3,45):
        for g in range(1,d):
            D = (d+g-1)//g
            z = rng.normal(size=D)
            h = np.arange(d)
            t = np.arange(D)
            v = np.zeros(d)
            v[::g] = z
            T = v[abs(h[:,None]-h)]
            B = z[abs(t[:,None]-t)]
            assert np.allclose(T[::g,::g],B)
            assert np.isclose(np.linalg.norm(T,2),np.linalg.norm(B,2))
            S = np.sort(rng.choice(h, size=(d+1)//2, replace=False))
            mu = np.array([np.count_nonzero(S[:,None]-S==g*k) for k in t])
            assert np.isclose(np.sum(T[np.ix_(S,S)]**2),np.sum((1+(t>0).astype(int))*mu*z*z))
            assert np.all((d-g*t)<=g*(D-t)) and np.all((2*(d-g*t)>=g*(D-t))[:-1])
            cases += 1
    print("Dilation identities and boundary weights:",cases)
if __name__ == "__main__":
    whole()
    lift()
