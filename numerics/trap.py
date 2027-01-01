# Can frozen surroundings trap a whole patch? Toy: a line of SU(2) links (unit 4-vectors) next to frozen links.
# fields alternate +-e1,+-e2,+-e3 so the energy is symmetric under e4 -> -e4. Energy/beta = -sum u.u' - h sum u.f
import numpy as np
rng=np.random.default_rng(1)
def relax(u,F,h,fix=(),n=6000):
    L=len(u)
    for _ in range(n):
        for par in (0,1):
            i=np.arange(par,L,2); i=np.array([k for k in i if k not in fix])
            s=np.roll(u,1,0)[i]+np.roll(u,-1,0)[i]+h*F[i]
            u[i]=s/np.linalg.norm(s,axis=1,keepdims=True)
    return u,-(u*np.roll(u,-1,0)).sum()-h*(u*F).sum()
base=[(0,1),(0,-1),(1,1),(1,-1),(2,1),(2,-1)]
for h in (1.,2.,3.):
  for L in (48,96):
    F=np.zeros((L,4))
    for k in range(L): a,s=base[k%6]; F[k,a]=s
    up=rng.normal(size=(L,4))*.2; up[:,3]+=1; up/=np.linalg.norm(up,axis=1,keepdims=True)
    u,E0=relax(up.copy(),F,h)
    w=u.copy(); w[:L//2,3]*=-1
    w,E1=relax(w,F,h)
    print('h',h,'L',L,'mean u4',round(u[:,3].mean(),4),'E0',round(E0,5),'two walls cost',round(E1-E0,5),'still two domains',(w[:,3]>0).sum())
