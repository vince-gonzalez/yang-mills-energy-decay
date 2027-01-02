"""One block step of SU(2) lattice gauge theory in four dimensions with the coarse field frozen at the identity (evidence, not proof).
Weight: exp(-beta S(U) - gamma T(U)). S is the sum of 1 - Re tr U_p / 2 over the plaquettes, T the sum of 1 - Re tr(U_1 U_2) / 2 over the coarse links
(two fine links in a row, starting at a site with even coordinates). gamma = g beta. This is Rule.straight with L = 2 in Template.lean.
Printed: E(n) = <S + g T> / sites on the torus with n sites per side, and E(n) - E(2n). If one step only sees what wraps around, the difference falls
exponentially in n, at every beta. Without the frozen links (g = 0) it falls only like a power at weak coupling.
Run: python frozen_mc.py SECONDS PROCESSES"""
import numpy as np, sys, time
from numba import njit
from multiprocessing import Pool
from climb_mc import mul, tables


@njit
def frozen(n, beta, g, therm, meas, sd):
    np.random.seed(sd); V, f, b = tables(np.array([n] * 4)); U = np.zeros((V, 4, 4)); U[:, :, 0] = 1.; out = np.zeros(meas)
    even = np.zeros((V, 4), np.int64)     # 1: first half of a coarse link, 2: second half, 0: on none
    for x in range(V):
        c = np.array([x % n, x // n % n, x // n ** 2 % n, x // n ** 3]) % 2
        for m in range(4):
            if c.sum() - c[m] == 0: even[x, m] = 1 + c[m]
    for it in range(therm + meas):
        for kind in range(3):
            for x in range(V):
                for m in range(4):
                    s0 = s1 = s2 = s3 = 0.; xm = f[x, m]
                    for k in range(4):
                        if k == m: continue
                        p = U[xm, k]; q = U[f[x, k], m]; r = U[x, k]
                        t = mul(p[0], p[1], p[2], p[3], q[0], -q[1], -q[2], -q[3]); t = mul(t[0], t[1], t[2], t[3], r[0], -r[1], -r[2], -r[3])
                        s0 += t[0]; s1 += t[1]; s2 += t[2]; s3 += t[3]
                        y = b[x, k]; p = U[f[y, m], k]; q = U[y, m]; r = U[y, k]
                        t = mul(p[0], -p[1], -p[2], -p[3], q[0], -q[1], -q[2], -q[3]); t = mul(t[0], t[1], t[2], t[3], r[0], r[1], r[2], r[3])
                        s0 += t[0]; s1 += t[1]; s2 += t[2]; s3 += t[3]
                    if even[x, m]:
                        p = U[xm, m] if even[x, m] == 1 else U[b[x, m], m]
                        s0 += g * p[0]; s1 += g * p[1]; s2 += g * p[2]; s3 += g * p[3]
                    k = np.sqrt(s0 * s0 + s1 * s1 + s2 * s2 + s3 * s3); v0, v1, v2, v3 = s0 / k, -s1 / k, -s2 / k, -s3 / k
                    if kind > 0:
                        u = U[x, m]; t = mul(v0, v1, v2, v3, u[0], -u[1], -u[2], -u[3]); t = mul(t[0], t[1], t[2], t[3], v0, v1, v2, v3)
                    else:
                        a = beta * k; e = np.exp(-2 * a)
                        while True:
                            w = 1 + np.log(e + (1 - e) * (1 - np.random.random())) / a
                            if np.random.random() ** 2 <= 1 - w * w: break
                        h = np.sqrt(max(0., 1 - w * w)); c = 2 * np.random.random() - 1; ph = 2 * np.pi * np.random.random(); z = np.sqrt(1 - c * c)
                        t = mul(w, h * z * np.cos(ph), h * z * np.sin(ph), h * c, v0, v1, v2, v3)
                    r = np.sqrt(t[0] ** 2 + t[1] ** 2 + t[2] ** 2 + t[3] ** 2)
                    for i in range(4): U[x, m, i] = t[i] / r
        if it >= therm:
            S = 0.
            for x in range(V):
                for m in range(4):
                    if even[x, m] == 1:
                        p = U[x, m]; q = U[f[x, m], m]; S += g * (1 - (p[0] * q[0] - p[1] * q[1] - p[2] * q[2] - p[3] * q[3]))
                    for k in range(m + 1, 4):
                        p = U[x, m]; q = U[f[x, m], k]; r = U[f[x, k], m]; s = U[x, k]
                        t = mul(p[0], p[1], p[2], p[3], q[0], q[1], q[2], q[3]); t = mul(t[0], t[1], t[2], t[3], r[0], -r[1], -r[2], -r[3])
                        S += 1 - (t[0] * s[0] + t[1] * s[1] + t[2] * s[2] + t[3] * s[3])
            out[it - therm] = S / V
    return out


def job(a):
    g, beta, n, sec, sd = a
    frozen(n, beta, g, 1, 1, 0); t = time.time(); frozen(n, beta, g, 3, 3, 1); k = max(200, int(sec * 6 / (time.time() - t)))
    o = frozen(n, beta, g, max(k // 6, 60), k, sd); m = o[:k // 20 * 20].reshape(20, -1).mean(1)
    return (g, beta, n), (m.mean(), m.std(ddof=1) / 20 ** .5)


if __name__ == '__main__':
    sec, P = float(sys.argv[1]), int(sys.argv[2]); G, B, N = (0., 1., 4.), (1., 2.2, 4., 10., 40.), (8, 4, 2)
    with Pool(P) as p:
        R = dict(p.imap_unordered(job, [(g, b, n, sec * {2: .4, 4: 1, 8: 2}[n], int(b * 10) + n) for n in N for g in G for b in B]))
    print('times beta (the natural scale at weak coupling)\n    g   beta     E(2)-E(4)            E(4)-E(8)')
    for g in G:
        for b in B:
            d = [(b * (R[g, b, n][0] - R[g, b, 2 * n][0]), b * np.hypot(R[g, b, n][1], R[g, b, 2 * n][1])) for n in (2, 4)]
            print(f'{g:5.1f} {b:6.1f}' + ''.join(f'  {x:9.5f} +-{y:8.5f}' for x, y in d))
