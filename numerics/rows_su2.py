"""The row inequality Var F <= K sum_t E|F - E_t F|^2 in two small SU(2) gauge models with continuous time (Kogut-Susskind Hamiltonian),
H = (g2/2) sum_links C + (4/g2) sum_plaquettes (1 - tr P / 2), for functions of the gauge-invariant states of the slices.

square: one open plaquette; the state is the angle of its holonomy.
torus:  one site with two periodic directions, links U, V; the state is (angle of U, angle of V, angle between their axes). It has flat directions.

A block has length D = L / gap. E_t averages over the times within one block of block t. K is computed
  sums: for all F that are sums over times of functions of one slice, on an infinite line (a lower bound for K);
  all:  for all F of the slices, one time per block, on a short circle, with the states on a grid.
free is K of a free mode with the same gap. These are boxes of one site or one plaquette in 2 + 1 dimensions: no continuum limit, no large box."""
import numpy as np
from scipy.sparse.linalg import LinearOperator, eigsh

def square(g2, M=48):
    """Energies and eigenfunctions (columns, orthonormal on a quadrature grid)."""
    a = np.pi*np.arange(1, M+1)/(M+1)
    B = np.sqrt(2/(M+1))*np.sin(np.outer(a, np.arange(1, M+1)))         # characters times sqrt(weight)
    j = np.arange(M)/2
    return np.linalg.eigh(B @ np.diag(g2/2*4*j*(j+1)) @ B.T + np.diag(4/g2*(1-np.cos(a))))

def torus(g2, M=14, Q=10):
    from scipy.special import eval_gegenbauer, eval_legendre
    a = np.pi*np.arange(1, M+1)/(M+1); c, w = np.polynomial.legendre.leggauss(Q); cols = []; en = []
    for l in range(Q):
        r = []
        for n in range(l, M):                                            # spin n/2, sin^l C^(l+1)_(n-l)
            v = np.sin(a)**(l+1)*eval_gegenbauer(n-l, l+1, np.cos(a)); r.append((n, v/np.linalg.norm(v)))
        p = eval_legendre(l, c)*np.sqrt(w); p /= np.linalg.norm(p)
        for n1, v1 in r:
            for n2, v2 in r: cols.append(np.einsum('i,j,k->ijk', v1, v2, p).ravel()); en.append(g2/2*(n1*(n1+2)+n2*(n2+2))/4)
    B = np.array(cols).T
    s = np.sin(a)**2; V = 4/g2*2*np.einsum('i,j,k->ijk', s, s, 1-c*c).ravel()   # 1 - tr(U V U^-1 V^-1)/2
    # work in the span of the basis
    h, u = np.linalg.eigh(np.diag(en) + B.T @ (V[:, None]*B)); return h, B @ u

def sums(E, psi, D, s, A=8, ks=(0, .3, 1, 2, np.pi)):
    """Largest Var/form over sum_i f_i(x_i), f_i in the span of the first A excited eigenfunctions."""
    E = E - E[0]; psi = psi*np.sign(psi[np.abs(psi[:, 0]).argmax(), 0]); psi = psi[psi[:, 0] > 1e-8]; g = psi[:, 0]; f = psi[:, 1:A+1]/g[:, None]; tau = D/s; N = 2*s+2
    keep = E*tau < 40; E, P = E[keep], psi[:, keep]; pos = range(1, N)
    TN = (P*np.exp(-E*tau*N)) @ P.T; ok = TN > 1e-11*np.outer(g, g)
    W = np.where(ok, np.outer(g, g)/np.where(ok, TN, 1), 0)**.5
    X = []
    for i in pos:
        l = P*np.exp(-E*tau*i); r = P*np.exp(-E*tau*(N-i))
        for b in range(A): X.append(((l @ (P.T @ (f[:, b:b+1]*P)) @ r.T)*W)[ok])
    X = np.array(X); ea = E[1:A+1]
    n = len(pos); cov = np.zeros((n*A, n*A))
    for i in range(n):
        for j in range(n): cov[i*A:(i+1)*A, j*A:(j+1)*A] = np.diag(np.exp(-ea*tau*abs(i-j)))
    M = cov - X @ X.T; best = 0
    for k in ks:
        S = np.zeros((n*A, s*A), complex)                                # coefficient at place i - s - 1 + 1 of the row
        for i in range(n):
            q, o = divmod(i - s, s); S[i*A:(i+1)*A, o*A:(o+1)*A] = np.eye(A)*np.exp(1j*k*q)
        G = np.zeros((s*A, s*A), complex)
        for o in range(s):
            for o2 in range(s):
                for q in range(-int(40/(ea[0]*D))-2, int(40/(ea[0]*D))+3): G[o*A:(o+1)*A, o2*A:(o2+1)*A] += np.diag(np.exp(-ea*tau*abs(q*s+o2-o)))*np.exp(1j*k*q)
        F = S.conj().T @ M @ S; l = np.linalg.cholesky(G); li = np.linalg.inv(l)
        best = max(best, 1/np.linalg.eigvalsh(li @ F @ li.conj().T)[0])
    return best

def every(k, p, s):
    """All functions. k: symmetric positive step kernel on a few states; circle of p blocks with s steps."""
    m = len(k); n = p*s; N = 2*s+1; I = 'abcdefghijkl'
    path = np.ones((m,)*(N+2))
    for i in range(N+1): path = path*k.reshape([m if q in (i, i+1) else 1 for q in range(N+2)])
    v = np.sqrt(path/path.sum(axis=tuple(range(1, N+1)), keepdims=True))
    full = np.ones((m,)*n)
    for i in range(n): a = [1]*n; a[i] = m; a[(i+1) % n] = m; full = full*(k if (i+1) % n > i else k.T).reshape(a)
    r = np.sqrt(full/full.sum()).ravel(); r /= np.linalg.norm(r)
    close = n == N+1                                                     # both boundary slices are the same slice
    if close: v = np.sqrt(np.einsum(path, list(range(N+1))+[0], list(range(N+1)))); v = v/np.sqrt((v**2).sum(axis=tuple(range(1, N+1)), keepdims=True))
    def mv(x):
        x = x.reshape((m,)*n); y = np.zeros_like(x)
        for t in range(p):
            ax = [(t*s - s - 1 + i) % n for i in range(n)]; z = x.transpose(ax); K = N+1 if close else N+2
            z = z.reshape((m,)*K + (-1,)); z = v[..., None]*(v[..., None]*z).sum(axis=tuple(range(1, N+1)), keepdims=True)
            y += z.reshape((m,)*n).transpose(np.argsort(ax))
        y = y.ravel(); return y - p*r*(r @ x.ravel())
    return 1/(p - eigsh(LinearOperator((m**n,)*2, matvec=mv, dtype=float), k=1, which='LA', tol=1e-5)[0][0])

def positive(g2, M):
    """Finite differences for the square where the ground state lives. The step kernel is positive at every time."""
    E, p = square(g2); a = np.pi*np.arange(1, 49)/49; top = min(np.pi, a[np.searchsorted(np.cumsum(p[:, 0]**2), .999)]*1.12); h = top/(M+1); x = h*np.arange(1, M+1)
    return np.linalg.eigh(g2/2*(np.diag(np.full(M, 2/h**2)) - (np.eye(M, k=1)+np.eye(M, k=-1))/h**2) + np.diag(4/g2*(1-np.cos(x))))

def free(L, p):
    t = np.arange(p); d = np.abs(t[:, None]-t); A = np.linalg.inv(np.exp(-L*d)+np.exp(-L*(p-d))); l = np.linalg.cholesky(A); S = 0
    for b in range(p): I = [(b+j) % p for j in (-1, 0, 1)]; S = S + l[I].T @ np.linalg.inv(A[np.ix_(I, I)]) @ l[I]
    return 1/np.linalg.eigvalsh(S)[0]

def everything(E, p, L, n):
    m = E[1]-E[0]; p = p*np.sign(p[np.abs(p[:, 0]).argmax(), 0]) if p[:, 0].min()*p[:, 0].max() > 0 else p*np.sign(p[:, :1]); k = (p*np.exp(-(E-E[0])*L/m)) @ p.T
    assert k.min() > 0; return every(k, n, 1)

if __name__ == '__main__':
    print('gap of the torus: ' + '  '.join(f'g2={g}: {np.diff(torus(g, 12, 8)[0][:2])[0]:.4f}' for g in (8, 4, 2, 1, .7)))
    for L in (.5, 1):
        print(f'block = {L}/gap, free {free(L, 24):.4f}')
        for name, f, gs in (('square', square, (8, 2, 1, .5, .1)), ('torus ', lambda g: torus(g, 10, 7), (8, 4, 2, 1))):
            o = []
            for g in gs:
                E, p = f(g); m = E[1]-E[0]; n = int((E-E[0] < 39*m/L).sum())-1; o.append(f'{g}: {sums(E, p, L/m, 1, A=min(6, n)):.4f}')
            print(f'  {name} sums  ' + '  '.join(o), flush=True)
        print('  square all   ' + '  '.join(f'{g}: {everything(*positive(g, 10), L, 5):.4f}' for g in (8, 2, 1, .5, .1)), flush=True)
    print('  torus  all   ' + '  '.join(f'{g}: {everything(*torus(g, 4, 2), 1, 4):.4f}' for g in (8, 4, 2)))
