"""Simulation (evidence, not proof) of the rate that the length inequality needs for SU(2) in four dimensions, in small boxes.
J(n) = <S>(2n x V^3) - 2 <S>(n x V^3);   A(n-1) - A(n) = integral over beta of J(n-1) - J(n);   rate needed = J(n) / (n (A(n-1) - A(n))).
Run: python length_mc.py V SECONDS_PER_POINT PROCESSES"""
import numpy as np, sys, time
from multiprocessing import Pool
from climb_mc import su2
B=np.round(np.arange(.5,2.81,.1),3); LEN=(2,3,4,6,8)
def job(a):
    V,t,b,sec=a; N=np.array([t,V,V,V]); su2(N,b,1,1,0); t0=time.time(); su2(N,b,20,1,1); n=max(400,int(sec*21/(time.time()-t0)))
    o=su2(N,b,max(n//8,150),n,int(1e4*b)+100*V+t); bl=o[:n//20*20].reshape(20,-1).mean(1); return (t,b),(bl.mean(),bl.std(ddof=1)/20**.5)
if __name__=='__main__':
    V,sec,P=int(sys.argv[1]),float(sys.argv[2]),int(sys.argv[3])
    with Pool(P) as p: R=dict(p.map(job,[(V,t,float(b),sec*t/4) for b in B for t in LEN],chunksize=1))
    S=lambda t: np.array([R[(t,float(b))][0] for b in B]); E=lambda t: np.array([R[(t,float(b))][1] for b in B])
    w=np.array([[ (.1 if 0<j<i else .05) if j<=i and i>0 else 0. for j in range(len(B))] for i in range(len(B))])
    for n in (3,4):
        J={k:S(2*k)-2*S(k) for k in (n-1,n)}; e={k:(E(2*k)**2+4*E(k)**2)**.5 for k in (n-1,n)}
        D=w@(J[n-1]-J[n]); eD=(w**2@(e[n-1]**2+e[n]**2+(0 if n==3 else 0)))**.5; A=w@J[n]
        print('V =',V,' n =',n,'  (integration starts at beta = 0.5)')
        for i,b in enumerate(B):
            r='%7.2f +- %.2f'%(J[n][i]/n/D[i],abs(J[n][i]/n/D[i])*((e[n][i]/J[n][i])**2+(eD[i]/D[i])**2)**.5) if D[i]>3*eD[i] else '   (difference too small to measure)'
            print('  beta %.1f  J(n) %7.2f +- %.2f  A(n) %6.2f  A(n-1)-A(n) %6.2f +- %.2f   rate needed %s'%(b,J[n][i],e[n][i],A[i],D[i],eD[i],r),flush=True)
