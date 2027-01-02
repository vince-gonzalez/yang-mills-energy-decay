"""The frozen block step of frozen_mc.py in the limit beta -> infinity, computed exactly as a Gaussian integral (not a simulation, not a Lean proof).
At weak coupling SU(2) becomes three free abelian fields. The form is M = S + g T on links, with the gauge directions D at the sites that are not coarse.
T fixes the torons and the gauge at the coarse sites, so the rank is the same at every coarse momentum and log Z has a limit for the number of the cubes:
N(m) = 16 log Z(m) - log Z(2m) = -(3/2) (16 sum_m F - sum_2m F), F(p) = log det(M + D D*) - 2 log det(D* D), m = coarse sites per side.
A(m) is the number of the box test, with sides m, 2m, 2m, 2m against 2m. Run: python frozen_limit.py"""
import numpy as np, itertools
sites = list(itertools.product((0, 1), repeat=4)); ix = {s: i for i, s in enumerate(sites)}; E = np.eye(4, dtype=int)


def forms(P, g):
    """M and D for the coarse momenta P (k, 4): fields u(x + 2 c) = e^{i P.c} u(x)."""
    k = len(P); M = np.zeros((k, 64, 64), complex)
    def at(x, mu):                     # link variable at x as (index, phase)
        x = np.array(x); return 4 * ix[tuple(x % 2)] + mu, np.exp(1j * P @ (x // 2))
    def add(terms, w):
        v = np.zeros((k, 64), complex)
        for (i, ph), s in terms: v[:, i] += s * ph
        M[:] += w * v[:, :, None].conj() * v[:, None, :]
    for x in sites:
        for m in range(4):
            for n in range(m + 1, 4):
                add([(at(x, m), 1), (at(x + E[m], n), 1), (at(x + E[n], m), -1), (at(x, n), -1)], 1.)
    for m in range(4): add([(at((0,) * 4, m), 1), (at(E[m], m), 1)], g)
    D = np.zeros((k, 64, 15), complex)
    for x in sites:
        for m in range(4):
            y = np.array(x) + E[m]; i = 4 * ix[x] + m; j = ix[tuple(y % 2)]
            if j: D[:, i, j - 1] += np.exp(1j * P @ (y // 2))
            if ix[x]: D[:, i, ix[x] - 1] -= 1
    return M, D


def total(n0, n, g):
    """The sum of F over the momenta of a box with n0, n, n, n coarse sites. Reflections and permutations leave F unchanged, so one momentum per class is enough."""
    w = lambda k, n: 1 if k == 0 or 2 * k == n else 2
    K, W = [], []
    for q in itertools.combinations_with_replacement(range(n // 2 + 1), 3):
        c = len(set(itertools.permutations(q))) * w(q[0], n) * w(q[1], n) * w(q[2], n)
        for k in range(n0 // 2 + 1): K.append((k / n0,) + tuple(x / n for x in q)); W.append(c * w(k, n0))
    K = 2 * np.pi * np.array(K); W = np.array(W, float); assert W.sum() == n0 * n ** 3; s = 0.; low = 9.
    for P, w1 in zip(np.array_split(K, len(K) // 500 + 1), np.array_split(W, len(K) // 500 + 1)):
        M, D = forms(P, g); H = D.conj().transpose(0, 2, 1)
        s += w1 @ (np.linalg.slogdet(M + D @ H)[1] - 2 * np.linalg.slogdet(H @ D)[1])
        low = min(low, np.linalg.eigvalsh(M)[:, 15].min())
    return s, low


if __name__ == '__main__':
    P = np.array([.3, 1.1, 2., .7]); F = lambda P: (lambda M, D: np.linalg.slogdet(M + D @ D.conj().transpose(0, 2, 1))[1] - 2 * np.linalg.slogdet(D.conj().transpose(0, 2, 1) @ D)[1])(*forms(np.array(P), 1.))
    f = F([P, P * [-1, 1, 1, 1], P[[2, 0, 3, 1]]]); assert abs(f - f[0]).max() < 1e-9          # the symmetry that total uses
    for g in (1., 4.):
        ms = (1, 2, 3, 4, 6, 8, 10); T = {}; lo = 9.
        for m in sorted(set(ms) | {2 * m for m in ms}): T[m], l = total(m, m, g); lo = min(lo, l)
        print(f'g = {g}: smallest eigenvalue above the gauge directions at these momenta {lo:.4f}')
        for m in ms: print(f'  m = {m}: N = {-1.5 * (16 * T[m] - T[2 * m]):.3e}   A = {-1.5 * (2 * total(m, 2 * m, g)[0] - T[2 * m]):.3e}')
