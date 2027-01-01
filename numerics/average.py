# Does averaging over overlapping patches remove the trapping caused by frozen surroundings? Exact diagonalization on a ring of L sites.
# Blocks are single sites, P_b = 1 - E_b, H_s = P_s + ... + P_(s+n-1).
#   global  : smallest nonzero eigenvalue of H = sum of all P_b
#   single  : smallest nonzero eigenvalue of H_s (the worst frozen surroundings)
#   averaged: largest e with sum_s H_s^2 >= e sum_s H_s. The patch argument needs averaged > 2/n.
# model A: spins +-1, coupling 1 and field 1 (times beta). A large minus domain is metastable, so the global gap also closes.
# model B: states +,-,b. Coupling 1 and field 3, so minus domains decay. State b is rare, and cancels the field on its neighbours.
import numpy as np, sys
from scipy.linalg import eigh
def model(name,beta):
    if name=='A':
        x=np.array([1.,-1.]); return -beta*np.outer(x,x),-beta*x
    x=np.array([1.,-1.,0.]); J=-beta*np.outer(x,x); J[2,:2]+=3*beta*x[:2]; J[:2,2]+=3*beta*x[:2]
    return J,np.array([-3*beta,3*beta,6*beta])
def run(name,L,beta,ns):
    J,h=model(name,beta); q=len(h); N=q**L; S=(np.arange(N)[:,None]//q**np.arange(L))%q
    E=J[S,np.roll(S,-1,1)].sum(1)+h[S].sum(1); E-=E.min(); I=np.arange(N); P=[]
    for b in range(L):
        M=np.zeros((N,N)); alt=I[:,None]+(np.arange(q)-S[:,b:b+1])*q**b; e=E[alt]; m=e.min(1,keepdims=True); Z=np.exp(-(e-m)).sum(1)
        for k in range(q): M[I,alt[:,k]]=np.exp(-(E/2+e[:,k]/2-m[:,0]))/Z
        P.append(np.eye(N)-M)
    H=sum(P); w,V=eigh(H); assert w[0]<1e-9<1e-7<w[1],w[:3]; B=V[:,1:]/np.sqrt(w[1:])
    for n in ns:
        ev=np.linalg.eigvalsh(sum(P[:n])); T=sum((lambda h:h@h)(sum(P[(s+k)%L] for k in range(n))) for s in range(L))
        print(f'model {name} L {L} beta {beta} global {w[1]:.4f} | n {n} single {ev[ev>1e-8][0]:.4f} averaged {np.linalg.eigvalsh(B.T@T@B)[0]/n:.4f} needed {2/n:.3f}',flush=True)
name,L=sys.argv[1],int(sys.argv[2])
for beta in map(float,sys.argv[3].split(',')): run(name,L,beta,[n for n in (2,3,4,5,6) if n<L])
