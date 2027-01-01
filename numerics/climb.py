# The slope in the coupling of the box test number A = 2 log Z(half box) - log Z(box), at the coupling where A = 0.058.
# Parts 1 and 2 are exact (two dimensions). Part 3 is an ESTIMATE for SU(2) in four dimensions, not a proof.
import numpy as np
# 1. SU(2) in two dimensions, exact: Z(area) = sum_j (I_{2j+1}(b)/I_1(b))^area  (torus), free confinement
from scipy.special import ive
def A2(b,L):
    r=np.array([ive(n,b)/ive(1,b) for n in range(1,400)]); z=lambda V:np.log(np.sum(r**V))
    return 2*z(2*L*L)-z(4*L*L)
print('2D SU(2): L, beta at A=.058, slope there')
for L in (2,4,8,16,32,64):
    lo,hi=1e-3,1e5
    for _ in range(80):
        m=(lo*hi)**.5
        if A2(m,L)<.058: lo=m
        else: hi=m
    h=1e-4*lo; print(L,round(lo,4),round((A2(lo+h,L)-A2(lo-h,L))/2/h,5))
# 2. Ising in two dimensions, exact (Kaufman): has a transition at K=0.440687
def lz(K,m,n):   # n rows transfer over circumference m ; returns log Z
    c=np.cosh(2*K)/np.tanh(2*K); k=np.arange(2*n)
    g=np.arccosh(np.maximum(c-np.cos(np.pi*k/n),1)); g[0]=2*K+np.log(np.tanh(K))
    def lc(x): x=abs(x); return x+np.log1p(np.exp(-2*x))
    def ls(x): s=np.sign(x);x=abs(x); return s,(x+np.log(-np.expm1(-2*x)) if x>0 else -np.inf)
    o,e=g[1::2],g[0::2]
    a=sum(lc(m*x/2) for x in o); b=sum(ls(m*x/2)[1] for x in o); c_=sum(lc(m*x/2) for x in e)
    s=1;d=0
    for x in e: q,l=ls(m*x/2); s*=q; d+=l
    M=max(a,b,c_,d); return -np.log(2)+.5*m*n*np.log(2*np.sinh(2*K))+M+np.log(np.exp(a-M)+np.exp(b-M)+np.exp(c_-M)+s*np.exp(d-M)) 
# check against brute force 2x3 torus with double bonds in the 2 direction
def brute(K,m,n):
    import itertools; z=0
    for s in itertools.product((1,-1),repeat=m*n):
        s=np.array(s).reshape(m,n); z+=np.exp(K*np.sum(s*np.roll(s,1,0)+s*np.roll(s,1,1)))
    return np.log(z)
print('Kaufman check',lz(.3,3,4),brute(.3,3,4),lz(.5,4,3),brute(.5,4,3))
def AI(K,L): return 2*lz(K,L,2*L)-lz(K,2*L,2*L)
print('2D Ising: L, K at A=.058, slope there')
for L in (4,8,16,32,64,128,256):
    lo,hi=.01,.44
    for _ in range(50):
        m=(lo+hi)/2
        if AI(m,L)<.058: lo=m
        else: hi=m
    h=1e-5; print(L,round(lo,5),round((AI(lo+h,L)-AI(lo-h,L))/2/h,3))
# 3. four dimensions, SU(2): A depends on x = L a sqrt(sigma) only, so slope = -x dA/dx * d log(1/a)/d beta.
# A(x): dilute gas of passing_size.py. a sqrt(sigma): Fingberg, Heller, Karsch, hep-lat/9208012, table of the string tension.
import io,contextlib,os
with contextlib.redirect_stdout(io.StringIO()): ns={}; exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'passing_size.py')).read(),ns)
phi=lambda x:ns['phi'](x,ns['S2'],1)
lo,hi=1.2,4
for _ in range(40):
    m=(lo+hi)/2
    if phi(m)>.058: lo=m
    else: hi=m
g=-hi*(phi(hi*1.001)-phi(hi*.999))/(.002*hi)
print('4D SU(2) estimate: x =',round(hi,3),' -x dA/dx =',round(g,3))
T=[(2.2,.469),(2.3,.369),(2.4,.266),(2.5,.1905),(2.6,.136),(2.7,.1015),(2.85,.063)]
for (b,s),(c,t) in zip(T,T[1:]): r=np.log(s/t)/(c-b); print('  beta %.2f-%.2f  d log(1/a)/d beta = %.2f  slope = %.2f'%(b,c,r,r*g))
r=3*np.pi**2/11; print('  asymptotic freedom, large beta: %.2f  slope = %.2f'%(r,r*g))
# 4. the same estimate, for the sharper inequality J <= r A (l + c sqrt l), l = log(1/A), r = d log(1/a)/d beta: the c that is needed.
print('4D SU(2) estimate: x, A, c needed')
for x in (1.92,2.1,2.4,3,4,6,8,12):
    A=phi(x); q=-(phi(x*1.001)-phi(x*.999))/.002/A; l=-np.log(A); print('  %5.2f  %.1e  %.2f'%(x,A,(q-l)/l**.5))
