"""The box test and the test with two cubes, for a free scalar field in four dimensions. Exact sums over modes.

  A = 2 log Z(L, 2L, 2L, 2L) - log Z(2L, 2L, 2L, 2L)
  N = 16 log Z(L, L, L, L) - log Z(2L, 2L, 2L, 2L)
  R = 16 (log Z(L, L, L, L) - log Z(M, M, M, M) (L / M)^4),  M = 4 L
N is the sum of A and three other cuts, none of them negative, and N is at most R (Square-Up Theorem).
"""
import numpy as np


def log_z(s, m):
    """transfer matrix in the first direction; m is the mass times the mesh"""
    k = [(2 * np.sin(np.pi * np.arange(x) / x)) ** 2 for x in s[1:]]
    w = np.arccosh(1 + (k[0][:, None, None] + k[1][None, :, None] + k[2][None, None, :] + m * m) / 2)
    return (-w * s[0] / 2 - np.log1p(-np.exp(-w * s[0]))).sum()


def cube(L, m):
    return log_z((L,) * 4, m)


if __name__ == "__main__":
    print(f"{'mass':>5}{'1/mesh':>7}{'size':>5}{'A':>12}{'N':>12}{'R':>12}{'N/A':>8}")
    for m in (2.0, 1.0, 0.01):
        for n in (4, 8):
            for y in (1, 2, 3, 4):
                L = y * n
                big = cube(2 * L, m / n)
                A = 2 * log_z((L, 2 * L, 2 * L, 2 * L), m / n) - big
                N = 16 * cube(L, m / n) - big
                R = 16 * (cube(L, m / n) - cube(4 * L, m / n) / 256)
                assert 0 <= A <= N <= R + 1e-9
                print(f"{m:5}{n:7d}{y:5d}{A:12.5f}{N:12.5f}{R:12.5f}{N / A:8.2f}", flush=True)
