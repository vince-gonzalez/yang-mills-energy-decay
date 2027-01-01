# calculation for free fields (not a proof), on linear functions of the field: couplings between scales when the mesh goes to zero.
# Massive free field on a periodic lattice of fixed physical size, blocks (rows) of fixed physical length in time, averages over windows of 3 blocks.
# Scales: 'points' = values on sublattices of spacing 2^k; 'means' = averages over cells of side 2^k. f_i is the part of f new at scale i.
# eps_ij is the best relative coupling of two scales; rho = largest row sum (the sum over all other scales); a = smallest constant of one scale.
import numpy as np, itertools, sys
def run(d,n,blocks,kind,m=1.0,size=4.0):
    h=size/n; N=n**d; X=np.array(list(itertools.product(range(n),repeat=d)))
    k=2*np.pi*np.fft.fftfreq(n); w=sum((2-2*np.cos(g)) for g in np.meshgrid(*[k]*d,indexing='ij'))*h**(d-2)+m*m*h**d
    c=np.real(np.fft.ifftn(1/w)); D=(X[:,None]-X[None])%n; C=c[tuple(np.moveaxis(D,-1,0))]      # covariance
    R=np.linalg.cholesky(C)                                                                     # function v.phi -> vector R^T v
    def proj(V):                                                                                # projection on span of functions V
        Q,s,_=np.linalg.svd(R.T@V,full_matrices=False); return Q[:,s>1e-10*s[0]]
    I=np.eye(N); q=n//blocks; t=X[:,0]//q
    L=np.zeros((N,N))
    for b in range(blocks):
        out=~np.isin(t,[(b-1)%blocks,b,(b+1)%blocks]); Q=proj(I[:,out]); L+=np.eye(N)-Q@Q.T
    K=int(np.log2(n)); parts=[]; old=np.zeros((N,0))
    for j in range(K+1):
        s=n>>j
        if kind=='points': V=I[:,(X%s==0).all(1)]
        else:
            _,c2=np.unique(X//s,axis=0,return_inverse=True); V=np.eye(c2.max()+1)[c2.ravel()]
        Y=R.T@V; Y=Y-old@(old.T@Y); Q,sg,_=np.linalg.svd(Y,full_matrices=False); Q=Q[:,sg>1e-9]
        parts.append(Q); old=np.hstack([old,Q])
    isq=lambda M:(lambda w,v:v/np.sqrt(w)@v.T)(*np.linalg.eigh(M))
    A=[p.T@L@p for p in parts]; S=[isq(a) for a in A]; a=min(np.linalg.eigvalsh(x)[0] for x in A)
    e=np.array([[0 if i==j else np.linalg.norm(S[i]@parts[i].T@L@parts[j]@S[j],2) for j in range(K+1)] for i in range(K+1)])
    return a,e,np.linalg.eigvalsh(L)[0]
if __name__=='__main__':
    for d,ns in((1,(8,16,32,64,128)),(2,(8,16,32))):
        for kind in('points','means'):
            for n in ns:
                a,e,t=run(d,n,8,kind); rho=e.sum(1).max()
                print('d',d,kind,'n',n,'a %.3f rho %.3f true %.3f bound %.3f'%(a,rho,t,a*(1-rho)),' finest row:',np.round(e[-1][:-1][::-1],4))
