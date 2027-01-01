# Ising ring (no field), single-site blocks, exact. Sharp against sine weights: averaged constant e and loss d/a = 2(1 - W(1)/W(0)).
import numpy as np
from scipy.linalg import eigh
L=10
S=1-2*((np.arange(2**L)[:,None]>>np.arange(L))&1); I=np.arange(2**L)
for beta in (.1,.2,.3,.4,.5):
    E=-beta*(S*np.roll(S,1,1)).sum(1); P=[]
    for b in range(L):
        j=I^(1<<b); p=1/(1+np.exp(E-E[j])); M=np.zeros((2**L,)*2); M[I,I]=1-p; M[I,j]=-np.sqrt(p*(1-p)); P.append(M)
    w,V=eigh(sum(P)); B=V[:,1:]/np.sqrt(w[1:]); out=[]
    for name,f in (('sharp',lambda n:np.ones(n)),('sine',lambda n:np.sin(np.pi*np.arange(1,n+1)/(n+1)))):
        for n in (3,5,7,9):
            g=f(n); a=(g*g).sum(); T=0
            for s in range(L):
                H=sum(g[k]*P[(s+k)%L] for k in range(n)); X=H@B; T=T+X.T@X
            e=np.linalg.eigvalsh(T)[0]/a; d=2*(1-(g[1:]*g[:-1]).sum()/a); out.append(f'{name} n{n} {e:.3f}-{d:.3f}={e-d:+.3f}')
    print('beta',beta,'gap %.3f'%w[1],' | '.join(out),flush=True)
