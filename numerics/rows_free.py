"""The row inequality Var F <= K sum_t E|F - E_t F|^2 in two models that can be solved exactly. E_t averages over the times within one block of block t.

1. A free mode of frequency w (per block) with s time steps per block: a Gaussian chain. Here linear F are the worst (the operator sum_t (1 - E_t) is
   the second quantization of its one-particle part, or larger), so K is an eigenvalue problem of size p*s. Many independent modes have the largest of their constants.
2. Two states with a barrier between them (the Ising chain): all 2^(p*s) paths, all functions F. m is the gap per block."""
import numpy as np

def free(w, p, s, R=1):
    n = p*s; h = 1.0/s
    A = np.diag(np.full(n, 2/h + w*w*h)) - (np.eye(n, k=1) + np.eye(n, k=-1))/h; A[0, -1] -= 1/h; A[-1, 0] -= 1/h
    L = np.linalg.cholesky(A); S = np.zeros((n, n))
    for t in range(p):
        I = [(t*s + j) % n for j in range(-R*s, R*s+1)]
        S += L[I].T @ np.linalg.inv(A[np.ix_(I, I)]) @ L[I]
    return 1/np.linalg.eigvalsh(S)[0]

def barrier(m, p, s):
    n = p*s; J = np.arctanh(np.exp(-m/s)); N = 1 << n
    x = 1 - 2*((np.arange(N)[:, None] >> np.arange(n)) & 1); pi = np.exp(J*(x*np.roll(x, 1, 1)).sum(1)); pi /= pi.sum(); r = np.sqrt(pi)
    H = np.zeros((N, N))
    for t in range(p):
        mask = sum(1 << ((t*s + j) % n) for j in range(-s, s+1)); key = np.arange(N) & ~mask
        H += np.eye(N); o = np.argsort(key, kind='stable'); k = key[o]; c = np.flatnonzero(np.r_[True, k[1:] != k[:-1], True])
        for a, b in zip(c[:-1], c[1:]):
            g = o[a:b]; v = r[g]; H[np.ix_(g, g)] -= np.outer(v, v)/(v @ v)
    return 1/np.linalg.eigvalsh(H)[1]

if __name__ == '__main__':
    print('free mode, 6 blocks: K for s steps per block'); print('  w per block ' + ''.join(f's={s:<8d}' for s in (4, 16, 64, 128)))
    for w in (.1, .5, 1, 2, 5, 20, 100): print(f'  {w:10.2f}  ' + ''.join(f'{free(w, 6, s):<10.3f}' for s in (4, 16, 64, 128)))
    print('length of the circle, w = 0.5, s = 4: ' + '  '.join(f'p={p}: {free(.5, p, 4):.3f}' for p in (8, 32, 64)))
    print('barrier, all functions: K for p blocks with s steps'); print('  m per block ' + ''.join(f'p={p},s={s}   ' for p, s in ((4, 1), (4, 2), (5, 2), (4, 3))))
    for m in (.1, .5, 1, 2): print(f'  {m:10.2f}  ' + ''.join(f'{barrier(m, p, s):<10.3f}' for p, s in ((4, 1), (4, 2), (5, 2), (4, 3))) + (f'  K*m = {m*barrier(m, 5, 2):.2f}'))
