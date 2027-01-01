# Slope in beta of A = 2 log Z(L,2L,2L,2L) - log Z(2L,2L,2L,2L) in four dimensions, by simulation (evidence, not proof).
# Run: python climb_mc.py SECONDS SU22,U12  (group and L). The noise grows with the volume: at L = 3 it is as large as the slope at A = 0.058.
# dA/dbeta = <S>(2L box) - 2 <S>(L box), S = sum over plaquettes of 1 - Re tr U / d. A is the integral of the slope from a small beta on.
import numpy as np, sys, time
from numba import njit
from multiprocessing import Pool
@njit
def seed(s): np.random.seed(s)
@njit
def qm(a,b): return np.array([a[0]*b[0]-a[1]*b[1]-a[2]*b[2]-a[3]*b[3],a[0]*b[1]+a[1]*b[0]+a[2]*b[3]-a[3]*b[2],a[0]*b[2]-a[1]*b[3]+a[2]*b[0]+a[3]*b[1],a[0]*b[3]+a[1]*b[2]-a[2]*b[1]+a[3]*b[0]])
@njit
def mul(a0,a1,a2,a3,b0,b1,b2,b3): return (a0*b0-a1*b1-a2*b2-a3*b3,a0*b1+a1*b0+a2*b3-a3*b2,a0*b2-a1*b3+a2*b0+a3*b1,a0*b3+a1*b2-a2*b1+a3*b0)
@njit
def tables(N):
    V=N[0]*N[1]*N[2]*N[3]; f=np.zeros((V,4),np.int64); b=np.zeros((V,4),np.int64); st=np.array([1,N[0],N[0]*N[1],N[0]*N[1]*N[2]])
    for x in range(V):
        for m in range(4):
            c=(x//st[m])%N[m]; f[x,m]=x+st[m]*(((c+1)%N[m])-c); b[x,m]=x+st[m]*(((c-1)%N[m])-c)
    return V,f,b
@njit
def su2(N,beta,therm,meas,sd):
    np.random.seed(sd); V,f,b=tables(N); U=np.zeros((V,4,4)); U[:,:,0]=1.; out=np.zeros(meas)
    for it in range(therm+meas):
        for kind in range(3):
            for x in range(V):
                for m in range(4):
                    s0=s1=s2=s3=0.
                    xm=f[x,m]
                    for n in range(4):
                        if n==m: continue
                        # staple A with Re tr(U A): U_n(x+m) U_m(x+n)^+ U_n(x)^+
                        p=U[xm,n]; q=U[f[x,n],m]; r=U[x,n]
                        t=mul(p[0],p[1],p[2],p[3],q[0],-q[1],-q[2],-q[3]); t=mul(t[0],t[1],t[2],t[3],r[0],-r[1],-r[2],-r[3])
                        s0+=t[0];s1+=t[1];s2+=t[2];s3+=t[3]
                        y=b[x,n]; p=U[f[y,m],n]; q=U[y,m]; r=U[y,n]
                        t=mul(p[0],-p[1],-p[2],-p[3],q[0],-q[1],-q[2],-q[3]); t=mul(t[0],t[1],t[2],t[3],r[0],r[1],r[2],r[3])
                        s0+=t[0];s1+=t[1];s2+=t[2];s3+=t[3]
                    k=np.sqrt(s0*s0+s1*s1+s2*s2+s3*s3)
                    if k<1e-12: s0=1.;k=1e-12
                    v0,v1,v2,v3=s0/k,-s1/k,-s2/k,-s3/k   # inverse direction
                    if kind>0:  # overrelaxation U -> V U^+ V
                        u=U[x,m]; t=mul(v0,v1,v2,v3,u[0],-u[1],-u[2],-u[3]); t=mul(t[0],t[1],t[2],t[3],v0,v1,v2,v3)
                    else:
                        a=beta*k     # weight exp(a x0) sqrt(1-x0^2)
                        while True:
                            e=np.exp(-2*a); w=1+np.log(e+(1-e)*(1-np.random.random()))/a if a>1e-9 else 2*np.random.random()-1
                            if np.random.random()**2<=1-w*w: break
                        h=np.sqrt(max(0.,1-w*w)); c=2*np.random.random()-1; ph=2*np.pi*np.random.random(); q_=np.sqrt(1-c*c)
                        t=mul(w,h*q_*np.cos(ph),h*q_*np.sin(ph),h*c,v0,v1,v2,v3)
                    nrm=np.sqrt(t[0]**2+t[1]**2+t[2]**2+t[3]**2)
                    U[x,m,0]=t[0]/nrm;U[x,m,1]=t[1]/nrm;U[x,m,2]=t[2]/nrm;U[x,m,3]=t[3]/nrm
        if it>=therm:
            S=0.
            for x in range(V):
                for m in range(4):
                    for n in range(m+1,4):
                        p=U[x,m];q=U[f[x,m],n];r=U[f[x,n],m];s=U[x,n]
                        t=mul(p[0],p[1],p[2],p[3],q[0],q[1],q[2],q[3]);t=mul(t[0],t[1],t[2],t[3],r[0],-r[1],-r[2],-r[3])
                        S+=1-(t[0]*s[0]+t[1]*s[1]+t[2]*s[2]+t[3]*s[3])
            out[it-therm]=S
    return out
@njit
def u1(N,beta,therm,meas,sd):
    np.random.seed(sd); V,f,b=tables(N); U=np.zeros((V,4)); out=np.zeros(meas)
    for it in range(therm+meas):
        for kind in range(4):
            for x in range(V):
                for m in range(4):
                    cr=ci=0.
                    for n in range(4):
                        if n==m: continue
                        t=U[f[x,m],n]-U[f[x,n],m]-U[x,n]; cr+=np.cos(t);ci+=np.sin(t)
                        y=b[x,n]; t=-U[f[y,m],n]-U[y,m]+U[y,n]; cr+=np.cos(t);ci+=np.sin(t)
                    k=np.sqrt(cr*cr+ci*ci); g=np.arctan2(ci,cr)
                    if kind>1: U[x,m]=-2*g-U[x,m]
                    else:
                        for h in range(2):
                            z=U[x,m]+2.4*(2*np.random.random()-1)
                            if np.random.random()<np.exp(beta*k*(np.cos(z+g)-np.cos(U[x,m]+g))): U[x,m]=z
        if it>=therm:
            S=0.
            for x in range(V):
                for m in range(4):
                    for n in range(m+1,4): S+=1-np.cos(U[x,m]+U[f[x,m],n]-U[f[x,n],m]-U[x,n])
            out[it-therm]=S
    return out
def job(a):
    g,L,t,beta,sec,sd=a; N=np.array([t,2*L,2*L,2*L]); fn=su2 if g=='SU2' else u1
    fn(N,beta,1,1,0); t0=time.time(); fn(N,beta,20,1,sd); n=max(400,int(sec*21/(time.time()-t0)))
    o=fn(N,beta,n//8,n,sd+1); bl=o[:n//20*20].reshape(20,-1).mean(1)
    return (g,L,t,beta),(bl.mean(),bl.std(ddof=1)/20**.5)
if __name__=='__main__':
    sec=float(sys.argv[1]); J=[]
    grid={('SU2',2):np.arange(1.0,1.96,.1),('SU2',3):np.arange(1.5,2.26,.1),('SU2',4):np.arange(1.8,2.41,.1),('U1',2):np.arange(.6,1.05,.05),('U1',3):np.arange(.8,1.03,.025),('U1',4):np.arange(.9,1.03,.0166)}
    want=sys.argv[2].split(',')
    for (g,L),B in grid.items():
        if g+str(L) in want: J+=[(g,L,t,float(b),sec*(1 if t==L else 2),int(1e6*b)+L+t) for b in B for t in (L,2*L)]
    with Pool(6) as p: R=dict(p.map(job,J,chunksize=1))
    for (g,L),B in grid.items():
        if g+str(L) not in want: continue
        A=0;p=None;va=0
        print(g,'L =',L)
        for b in B:
            b=float(b);s1,e1=R[(g,L,L,b)];s2,e2=R[(g,L,2*L,b)];d=s2-2*s1;e=(e2**2+4*e1**2)**.5
            if p: A+=(b-p[0])*(d+p[1])/2; va+=((b-p[0])**2*e*e)
            p=(b,d); print('  beta %.3f  slope %8.3f +- %.3f   A ~ %.3f +- %.3f'%(b,d,e,A,va**.5))
