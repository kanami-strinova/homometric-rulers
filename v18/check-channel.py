"""Normalized integer sets through d=17, including incomplete pairs."""
from itertools import combinations
from collections import defaultdict
import numpy as np

def sets(d):
    classes = defaultdict(list)
    for b in range(1<<(d-2)):
        mask = (b<<1)|1|(1<<(d-1))
        if mask>int(format(mask,"0%db"%d)[::-1],2):
            continue
        key = tuple((mask&(mask>>j)).bit_count() for j in range(d))
        classes[key].append(mask)
    return classes

def spectral(a,b,d):
    p = a.bit_count()
    D = d-1
    e = lambda mask,h: ((mask>>h)&1)+((mask>>(D-h))&1)
    h = next(t for t in range(1,D) if e(a,t)<e(b,t))
    def score(mask):
        return e(mask,h)*(1. if 2*h==D else .5)
    k = (score(a)+score(b))/2
    eps = 1./128
    def bottom(mask):
        s = np.array([i for i in range(d) if mask>>i&1])
        dist = abs(s[:,None]-s[None,:])
        F = np.eye(len(s)) - (1-k*eps**2)*(dist==D)+eps*(dist==h)
        return np.linalg.eigvalsh(F)[0]/eps**2
    y,z = bottom(a),bottom(b)
    assert y>1/16 and z< -1/16
    return min(y,-z)
def main():
    pairs = complete = 0
    smallest = float('inf')
    for d in range(3,18):
        for k,F in sets(d).items():
            for a,b in combinations(F,2):
                smallest = min(smallest,spectral(a,b,d),spectral(b,a,d))
                pairs += 1
                complete += min(k)>0
    print("All nonmirror homometric pairs through d=17, complete pairs, directions:",pairs,complete,2*pairs)
    print("Minimum signed spectral margin divided by eps^2, proved floor:",smallest,1/16)
if __name__=="__main__":
    main()
