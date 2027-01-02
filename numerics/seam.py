"""One block step of a massless free field in four dimensions, on tori with n and 2n sites per side (an illustration, not the gauge field).
Blocks of 2^4 sites, weight a for the block average. The constant per site of a step is half the mean of log det of the fluctuation form.
Printed: the constant per site for both tori and the difference. The estimate in Seam.lean asks for a difference of at most J exp(-k n)."""
import numpy as np, itertools
a = 1.


def step(A):
    n = A.shape[0]; m = n // 2; x = 2 * np.pi * np.arange(n) / n; c = np.cos(x / 2) ** 2
    Q = np.einsum('i,j,k,l->ijkl', c, c, c, c)
    cut = lambda X, l: X[tuple(slice(m * i, m * (i + 1)) for i in l)]
    P = np.ones((m,) * 4); s = np.zeros((m,) * 4)
    for l in itertools.product((0, 1), repeat=4):
        if any(l): P = P * cut(A, l); s += cut(Q, l) / cut(A, l)
    A0, Q0 = cut(A, (0,) * 4), cut(Q, (0,) * 4)
    D = A0 * (1 + a * s) + a * Q0                       # det of A + a Q*Q on one fibre, divided by P; finite at momentum zero
    return 1 / (1 / a + s + Q0 / np.where(A0 > 0, A0, 1)) * (A0 > 0), .5 * np.log(P * D).sum() / n ** 4


def flow(n, k):
    x = 2 * np.pi * np.arange(n) / n; e = 4 * np.sin(x / 2) ** 2
    A = e[:, None, None, None] + e[None, :, None, None] + e[None, None, :, None] + e[None, None, None, :]; out = {}
    for _ in range(k):
        m = A.shape[0]; A, out[m] = step(A)
    return out


if __name__ == '__main__':
    for start in (16, 32):
        u, v = flow(start, 3), flow(2 * start, 3)
        for n in u:
            print(f'mesh {start:3d}, step at {n:3d} and {2 * n:3d} sites: {u[n]:.12f} {v[2 * n]:.12f}  difference {u[n] - v[2 * n]: .2e}')
