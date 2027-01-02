"""The change of the action in one refinement, for SU(2) in two dimensions, without simulation.

In two dimensions a block step can be done exactly. One plaquette of side 1 made of n x n plaquettes
of side a = 1/n has the weight  w_n(x) = sum_j d_j c_j(beta)^(n^2) chi_j(x)  with c_j = I_{2j+1}/I_1.
The coupling beta(a) is set by one condition, c_{1/2}^(n^2) = exp(-sigma).

For n and 2n this gives two weights on the same lattice of side 1. The script prints
  c    the mean change of log w per cell in the full torus,
  eta  the smallest eta for which the hypothesis of the Averages Theorem holds,
  dA   the true change of the box number, and the bound 4 eta v of the theorem.
eta = 0 means that the two means already have the good order. In larger boxes the two means are close to
plus and minus a relative entropy, so eta is of second order in the change of log w.
Box: full torus 2y x 2y, half torus y x 2y, v = 2 y^2 cells.
"""
import numpy as np
from scipy.optimize import brentq
from scipy.special import ive

J = np.arange(0, 60)                    # J = 2j
D = J + 1.0
TH, WT = np.polynomial.legendre.leggauss(4000)
TH = (TH + 1) * np.pi / 2
MU = WT * np.pi / 2 * (2 / np.pi) * np.sin(TH) ** 2
CHI = np.array([np.sin(d * TH) / np.sin(TH) for d in D])


def coef(b):
    return ive(D, b) / ive(1, b)


def weight(n, sigma):
    f = lambda b: n * n * np.log(ive(2, b) / ive(1, b)) + sigma
    b = brentq(f, 1e-3, 1e6)
    c = coef(b) ** (n * n)              # eigenvalues; the largest is 1
    return b, c, (D * c) @ CHI


def mean(c, w, h, P):
    """mean of h of one plaquette on a torus with P plaquettes of weight w"""
    hh = (CHI * (h * w * MU)).sum(1) / D
    return (c ** (P - 1) * hh).sum() / (c ** P).sum()


def number(c, y):
    L = lambda P: np.log((c ** P).sum())
    return 2 * L(2 * y * y) - L(4 * y * y)


if __name__ == "__main__":
    sigma = 0.3
    for y in (1, 2, 3, 4):
        print(f"\nsigma = {sigma}, y = {y}\n   n     beta         c        eta     ratio         dA      bound")
        last = None
        for n in (2, 4, 8, 16):
            b, c, w = weight(n, sigma)
            _, c2, w2 = weight(2 * n, sigma)
            ok = (w > 1e-250) & (w2 > 1e-250)
            assert ok.all(), "a weight is not positive"
            h = np.log(w2) - np.log(w)
            half, full = mean(c2, w2, h, 2 * y * y), mean(c, w, h, 4 * y * y)
            eta = max((half - full) / 2, 0)
            dA, bd = number(c2, y) - number(c, y), 4 * eta * 2 * y * y
            assert dA <= bd + 1e-12
            r = f"{last / eta:8.1f}" if last and eta > 1e-13 else ""
            print(f"{n:4d} {b:8.2f} {full:10.2e} {eta:10.2e} {r:>8} {dA:11.2e} {bd:10.2e}")
            last = eta
