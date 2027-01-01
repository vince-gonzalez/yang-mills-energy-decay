"""The rate r that the length inequality needs:  dA/dbeta (t) <= r t (A(t-1) - A(t)),  A(t) = 2 log Z(t,V) - log Z(2t,V).
Printed: the largest value of (dA/dbeta) / (t (A(t-1)-A(t))) over lengths t with 4 <= t <= V/2.
SU(2) in two dimensions and the Ising model in two dimensions, both from exact formulas."""
import numpy as np
from scipy.special import ive

def su2(b,t,V):                       # log Z / (trivial representation)^area
    n=np.arange(1,400); q=ive(n,b)/ive(1,b); q=q[q>1e-300]
    return np.log(np.sum(np.exp(t*V*np.log(q))))

def ising(K,m,n):                     # Kaufman's formula for the m x n torus
    c=np.cosh(2*K)*np.cosh(2*K)/np.sinh(2*K)
    k=np.arange(2*n); g=np.arccosh(np.maximum(c-np.cos(np.pi*k/n),1)); g[0]=2*K+np.log(np.tanh(K)); g[0]=0 if abs(g[0])<1e-14 else g[0]
    o,e=g[1::2],g[0::2]; C=lambda x: np.sum(np.abs(x)+np.log1p(np.exp(-2*np.abs(x)))); S=lambda x: np.sum(np.abs(x)+np.log(-np.expm1(-2*np.abs(x))))
    a,b,d=C(m*o/2),S(m*o/2),C(m*e/2); s=S(m*e/2) if g[0]!=0 else -np.inf; top=max(a,b,d)
    return m*n/2*np.log(2*np.sinh(2*K))-np.log(2)+top+np.log(np.exp(a-top)+np.exp(b-top)+np.exp(d-top)+np.sign(g[0])*np.exp(s-top))

def need(Z,b,V,h):
    A=lambda b,t: 2*Z(b,t,V)-Z(b,2*t,V); best=(-9,0)
    for t in sorted({int(x) for x in np.geomspace(4,V/2,24)}):
        a=A(b,t); D=A(b,t-1)-a
        if a<1e-6 or D<1e-9: continue
        best=max(best,((A(b+h,t)-A(b-h,t))/(2*h)/(t*D),t))
    return best

if __name__=='__main__':
    print('SU(2), two dimensions: beta, then (r needed, t) for V=8,16,64;  last column 1/beta')
    for b in (4,8,16,32,64,128,256): print('  %5.1f '%b,*('(%.4f,%3d)'%need(su2,b,V,1e-4*b) for V in (8,16,64)),'  %.4f'%(1/b))
    Kc=np.log(1+2**.5)/2; print('Ising, two dimensions, Kc=%.5f: Kc-K, then (r needed, t) for V=16,64,256,1024;  last column 1/(Kc-K)'%Kc)
    for x in (.2,.1,.05,.02,.01,.005,.002,0): print('  %6.3f '%x,*('(%.2f,%3d)'%need(ising,Kc-x,V,1e-6) for V in (16,64,256,1024)),'  %s'%('inf' if x==0 else '%.1f'%(1/x)))
    # Free field of mass m on a t x V^3 lattice: A(t) = sum_k f(t w_k), f(x) = -log tanh(x/2), cosh w = 1 + (m^2 + k^2)/2.  With dm/dbeta = -r m the inequality holds: the ratio to r is at most 1.
    print('Free massive field, four dimensions: m, then largest ratio (rate needed)/|d log m/d beta| for V=8,16,32')
    for m in (1,.3,.1,.03,.01):
        out=[]
        for V in (8,16,32):
            s=4*np.sin(np.pi*np.arange(V)/V)**2; k=(s[:,None,None]+s[None,:,None]+s[None,None,:]).ravel()
            k,c=np.unique(np.round(k,12),return_counts=True); w=np.arccosh(1+(m*m+k)/2); f=lambda x: -np.log(np.tanh(x/2))
            out.append(max(np.sum(c*t*m*m/np.sinh(w)/np.sinh(t*w))/(t*np.sum(c*(f((t-1)*w)-f(t*w)))) for t in range(2,V//2+1)))
        print('  %5.2f '%m,*('%.4f'%x for x in out))
