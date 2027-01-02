"""Simulation (evidence, not proof) of the number of the cubes N(L) = 16 log Z(L) - log Z(2L) for SU(2) and U(1) in four dimensions.
dN/dbeta = <S>(2L) - 16 <S>(L) and N = 0 at beta = 0 (Ledger Theorem), so N is an integral over beta.
S is the sum of 1 - Re tr U / d over the plaquettes. Cubes with L = 2, 3, 4 are far smaller than the test needs (L >= 256).
Run: python cubes_mc.py SECONDS_PER_POINT PROCESSES"""
import numpy as np, sys, time
from multiprocessing import Pool
from climb_mc import su2, u1
F = {'SU2': su2, 'U1': u1}
# finer steps where dN/dbeta is large: the crossover of SU(2) and the phase transition of U(1) near beta = 1.01
B = {'SU2': np.round(np.r_[np.arange(.3, 1.3, .3), np.arange(1.4, 2.85, .1), np.arange(3., 4.01, .25)], 3),
     'U1': np.round(np.r_[np.arange(.2, .7, .2), np.arange(.7, .95, .05), np.arange(.96, 1.055, .01), 1.075, np.arange(1.1, 1.31, .1), 1.5, 1.75, 2.], 3)}
SIDES = (2, 3, 4, 6, 8)


def job(a):
    g, s, b, sec = a
    N = np.array([s] * 4); f = F[g]
    f(N, b, 1, 1, 0); t0 = time.time(); f(N, b, 5, 5, 1)
    n = max(200, int(sec * 10 / (time.time() - t0)))
    o = f(N, b, max(n // 6, 60), n, int(1e4 * b) + 100 * s)
    m = o[:n // 20 * 20].reshape(20, -1).mean(1)
    return (g, s, b), (m.mean(), m.std(ddof=1) / 20 ** .5)


if __name__ == '__main__':
    sec, P = float(sys.argv[1]), int(sys.argv[2])
    W = {2: .3, 3: .4, 4: .6, 6: 1., 8: 2.}
    jobs = [(g, s, float(b), sec * W[s]) for g in F for s in reversed(SIDES) for b in B[g]]
    with Pool(P) as p:
        R = dict(p.imap_unordered(job, jobs, chunksize=1))
    for g in F:
        x = np.concatenate([[0.], B[g]])
        print(g, '\n  beta' + ''.join(f'{"dN/db(" + str(L) + ")":>19}' for L in (2, 3, 4)) + ''.join(f'{"N(" + str(L) + ")":>17}' for L in (2, 3, 4)))
        C = {}
        for L in (2, 3, 4):
            e = np.array([0.] + [R[g, 2 * L, float(b)][0] - 16 * R[g, L, float(b)][0] for b in B[g]])
            d = np.array([0.] + [np.hypot(R[g, 2 * L, float(b)][1], 16 * R[g, L, float(b)][1]) for b in B[g]])
            dx = np.diff(x); n = np.r_[0., np.cumsum(dx * (e[1:] + e[:-1]) / 2)]
            w = [np.array([((dx[j - 1] if j else 0) + (dx[j] if j < i else 0)) / 2 for j in range(i + 1)]) for i in range(len(x))]; dn = np.array([np.sqrt(((w[i] * d[:i + 1]) ** 2).sum()) for i in range(len(x))])
            C[L] = e, d, n, dn
        for i in range(1, len(x)):
            print(f'{x[i]:6.3f}' + ''.join(f'{C[L][0][i]:11.1f} +-{C[L][1][i]:5.1f}' for L in (2, 3, 4)) + ''.join(f'{C[L][2][i]:10.1f} +-{C[L][3][i]:4.1f}' for L in (2, 3, 4)))
