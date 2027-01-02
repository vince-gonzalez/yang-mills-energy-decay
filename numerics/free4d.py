"""The change of the action in one refinement, for a free scalar field in four dimensions. No simulation.

The box has the sides y, 2y, 2y, 2y (half) or four sides 2y (full), with the mesh a = 1/n. The next mesh
is a/2. Everything is a sum over momenta, because a Gaussian block step (mean over the block plus noise)
keeps the momenta of the coarse lattice apart.

Two lattices for the comparison of the meshes n and 2n:
  unit   both are blocked to the lattice of side 1
  fine   only the mesh 2n is blocked, once, to the lattice of side 1/n
Two bounds for the change dA of the box number:
  ends   2 <g-f>_(half, new) - <H-F>_(full, old)            (Averages Theorem)
  path   max over s of 2 <g-f>_(half, s) - <H-F>_(full, s)  (Counterweight Theorem)
where s goes from the old action (0) to the new one (1).

The last table gives the number itself at a fixed size y for finer and finer meshes, and then for larger y.
"""
import itertools, sys
import numpy as np


def momenta(y, n):
    """momenta of one box on the lattice with side 1/n, physical units, as four broadcastable axes"""
    return lambda half: [2 * np.pi * np.arange((y if (half and i == 0) else 2 * y) * n).reshape([-1 if j == i else 1 for j in range(4)])
                         / (y if (half and i == 0) else 2 * y) for i in range(4)]


def blocked(p, coarse, fine, m):
    """covariance at the coarse momenta p of the field with mesh 1/fine, averaged over blocks of side 1/coarse"""
    k = fine // coarse
    ax = []
    for q in p:
        q = q[..., None] + 2 * np.pi * coarse * np.arange(k)
        s = np.sin(q / (2 * fine))
        with np.errstate(divide="ignore", invalid="ignore"):
            u = np.where(np.abs(s) < 1e-14, 1.0, np.sin(q / (2 * coarse)) / (k * s))
        ax.append((u ** 2, (2 * fine * s) ** 2))
    C = 0.0
    for l in itertools.product(range(k), repeat=4):
        C = C + np.prod(np.broadcast_arrays(*[ax[i][0][..., l[i]] for i in range(4)]), axis=0) / (m * m + sum(ax[i][1][..., l[i]] for i in range(4)))
    return C


def number(y, n, m):
    """box number of the mesh 1/n by the transfer matrix"""
    k = (2 * n * np.sin(np.pi * np.arange(2 * y * n) / (2 * y * n))) ** 2
    e = (k[:, None, None] + k[None, :, None] + k[None, None, :] + m * m) / n ** 2
    w = np.arccosh(1 + e / 2)
    return -np.log(np.tanh(y * n * w / 2)).sum()


def bounds(y, n, m, coarse):
    q = momenta(y, coarse)
    noise = 1.0 / coarse ** 2           # noise of size one in units of the coarse lattice
    step = coarse == n
    R = {}
    for half in (True, False):
        p = q(half)
        new = blocked(p, coarse, 2 * n, m) + noise
        old = blocked(p, coarse, n, m) + (0 if step else noise)
        R[half] = (old, new)
    dA = number(y, 2 * n, m) - number(y, n, m)
    # mean of g-f in the state s, without the part log(Z'/Z), which adds up to dA
    def mean(half, s):
        old, new = R[half]
        P, Q = 1 / old, 1 / new
        return 0.5 * (np.log(Q / P) - (Q - P) / ((1 - s) * P + s * Q)).sum()
    path = [2 * mean(True, s) - mean(False, s) + dA for s in np.linspace(0, 1, 9)]
    ends = 2 * mean(True, 1.0) - mean(False, 0.0) + dA
    return dA, ends, max(path), min(path)


if __name__ == "__main__":
    y = 1
    for m in (2.0, 0.01):
        print(f"\ny = {y}, mass {m}: number of the box {number(y, 32, m):.4f}")
        print(f"{'n':>4}{'dA':>12} | {'unit ends':>11}{'path max':>11} | {'fine ends':>11}{'path max':>11}{'path min':>11}")
        for n in (2, 4, 8):
            a, e1, p1, _ = bounds(y, n, m, 1)
            _, e2, p2, p3 = bounds(y, n, m, n)
            assert a <= min(e1, p1, e2, p2) + 1e-9
            print(f"{n:4d}{a:12.3e} | {e1:11.3e}{p1:11.3e} | {e2:11.3e}{p2:11.3e}{p3:11.3e}", flush=True)

    print("\nThe number of the box at a fixed size, mesh 1/n")
    print(f"{'mass':>5}{'y':>3} |" + "".join(f"{'n=' + str(n):>12}" for n in (8, 16, 32, 64)))
    for m in (2.0, 0.01):
        for y in (1, 2, 3):
            print(f"{m:5}{y:3d} |" + "".join(f"{number(y, n, m):12.6f}" for n in (8, 16, 32, 64) if y * n <= 128), flush=True)
