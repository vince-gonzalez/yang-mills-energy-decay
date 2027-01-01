# calculation in a model (not a proof): the coupling of two scales in Ladder.Scales.
# A circle of N places, each with a slow spin s and a fast spin t. Slow spins are coupled by J, fast spins by j, and g couples the two:
#   g * s_i s_{i+1} t_i t_{i+1} ('even') or g * s_i t_i ('odd').  One row is one place; E_w averages over s_w and t_w.
# a, b: lower bounds of the energy on slow functions and on the rest; eps: relative coupling; true: the constant of the whole.
import numpy as np, itertools, sys
def model(N,J,j,g,kind):
    st=np.array(list(itertools.product([1,-1],repeat=2*N))); s,t=st[:,:N],st[:,N:]
    sn,tn=np.roll(s,-1,1),np.roll(t,-1,1)
    h=J*(s*sn).sum(1)+j*(t*tn).sum(1)+g*((s*sn*t*tn).sum(1) if kind=='even' else (s*t).sum(1))
    m=np.exp(h); m/=m.sum(); n=len(m); r=np.sqrt(m)
    def proj(keys):                                  # conditional expectation given keys, in the symmetric form
        _,c=np.unique(keys,axis=0,return_inverse=True); c=c.ravel(); M=np.zeros((c.max()+1,n)); M[c,np.arange(n)]=r
        M/=np.sqrt((M**2).sum(1))[:,None]; return M.T@M
    L=sum(np.eye(n)-proj(np.delete(st,[w,N+w],1)) for w in range(N)); P=proj(s)
    w,v=np.linalg.eigh(P-np.outer(r,r)); U=v[:,w>.5]; w,v=np.linalg.eigh(np.eye(n)-P); F=v[:,w>.5]
    A,B,C=U.T@L@U,F.T@L@F,U.T@L@F
    isq=lambda M:(lambda w,v:v/np.sqrt(w)@v.T)(*np.linalg.eigh(M))
    return np.linalg.eigvalsh(A)[0],np.linalg.eigvalsh(B)[0],np.linalg.norm(isq(A)@C@isq(B),2),np.linalg.eigvalsh(L)[1]
for kind in('even','odd'):
    for N in(3,4,5):
        for g in(.05,.1,.2,.4):
            a,b,e,t=model(N,.6,.1,g,kind); bound=a*(1-b/(b-a)*e*e) if b>a else float('nan')
            print(kind,'N',N,'g',g,'a %.4f b %.4f eps %.4f eps/g %.3f eps/g^2 %.2f true %.4f bound %.4f'%(a,b,e,e/g,e/g**2,t,bound))
