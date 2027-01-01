# Edge loss against the averaged constant, for patches with weights. Independent links (beta=0), functions of one link, boxes of half-side 1:
# in each direction a link lies in m consecutive boxes (m = 2 or 3), neighbours are at distance at most 2. Weight of a box: product over 4 directions of g.
#   W(j) = sum_i g(i) g(i+j), loss = sum over neighbours of 1 - W(v)/W(0), averaged constant = (sum_i (g_i+...+g_(i+m-1))^2 / (m W(0)))^4
import numpy as np
def both(g,ms=(2,3)):
    W=lambda j: (g[:len(g)-j]*g[j:]).sum()
    t=(W(0)+2*W(1)+2*W(2))/W(0); loss=5**4-t**4
    eps=min((np.convolve(g,np.ones(m))**2).sum()/(m*W(0)) for m in ms)**4
    return loss,eps
shapes={'flat':lambda n:np.ones(n),'sine':lambda n:np.sin(np.pi*np.arange(1,n+1)/(n+1))}
for name,f in shapes.items():
    for n in (10,20,40,80,160,320): l,e=both(f(n)); print(name,'n',n,'loss %.3f averaged %.3f'%(l,e),'passes' if e>l else 'fails')
    print(name,'smallest n that passes:',next(n for n in range(3,2000) if (lambda x:x[1]>x[0])(both(f(n)))))
