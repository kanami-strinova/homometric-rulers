"""Check the deterministic LP, dual and rounding in trial-fwd section 6."""
import numpy as np
from scipy.optimize import linprog

def check(rng):
    d = int(rng.integers(20, 100))
    a = np.flatnonzero(rng.random(d) < rng.uniform(.4, .9))
    h = a[rng.random(len(a)) < rng.uniform(.35, .8)]
    if len(h)<3:
        return None
    def counts(points):
        distances = np.abs(np.subtract.outer(points, points))
        return np.bincount(distances[np.triu_indices(len(points))], minlength=d)
    m, ell = counts(a), counts(h)
    j = np.flatnonzero(ell > 0)
    c = (2-(j==0).astype(float))*m[j]
    rho = ell[j] / m[j]
    directions = (np.abs(np.subtract.outer(h,h))[...,None]==j).astype(float)
    loads = directions.sum(axis=1)/ell[j]
    u, v = loads.shape
    price = rng.uniform(.2, 4.)
    var = 8.0 / rng.integers(1,50)
    eye = np.eye(v)
    z = np.zeros((u,v))
    primal_constraints = np.block([
        [loads, z, np.zeros((u,1))],
        [-np.diag(rho),-eye,-1/c[:,None]]
    ])
    primary = linprog(np.r_[np.zeros(v), np.full(v,var), 1.],
                      primal_constraints, np.r_[np.full(u,price),-rho],
                      bounds=[(0,1)]*v + [(0,None)]*(v+1))
    dual_constraints = np.block([
        [np.zeros((v,u)), -np.diag(rho), eye],
        [-loads.T, np.zeros((v,v)), eye],
        [np.zeros((1,u)), 1/c[None,:], np.zeros((1,v))]
    ])
    secondary = linprog(np.r_[np.full(u,price), np.zeros(v), -np.ones(v)],
                        dual_constraints, np.r_[np.zeros(2*v), 1.],
                        bounds=[(0,None)]*u + [(0,var)]*v + [(0,None)]*v)
    assert primary.success and secondary.success
    assert abs(primary.fun+secondary.fun)<1.e-7
    keep = (primary.x[:v]>=.5)
    b = directions[...,keep] / np.sqrt(directions.sum(axis=(0,1))[keep])
    matrix = np.einsum('ijk,jlk->il', b, b)
    assert np.linalg.eigvalsh(matrix)[-1]<=2*price+1.e-7
    last = linprog(-rho*(~keep),1/c[None,:],[1.],bounds=(0,var))
    assert last.success and -last.fun<=2*primary.fun+1.e-7
    return abs(primary.fun+secondary.fun), primary.fun, int(keep.sum())

def main():
    rng = np.random.default_rng(11715115)
    rows = [value for _ in range(180) if (value:=check(rng)) is not None]
    print(f"LP pairs {len(rows)}, max duality gap {max(r[0] for r in rows):.3g}, "
          f"positive costs {sum(r[1]>1.e-8 for r in rows)}, "
          f"nonempty rounding {sum(r[2]>0 for r in rows)}")
    print("All checks passed.")

if __name__ == '__main__':
    main()
