# physics ESTIMATE (not proof): at what size should SU(2)/SU(3) pass 0.058?
# levels: glueballs (mass/sqrt(sigma)) with momenta, torelons with Arvis energy. box time L, side 2L, x=L*sqrt(sigma)
from math import *
import itertools
def r(x,G,nt,q=1.0):
    w=2*x; t=0
    for m,d in G:
        for n in itertools.product(range(-4,5),repeat=3):
            p2=(2*pi/w)**2*sum(k*k for k in n); t+=d*q**0*exp(-q*x*sqrt(m*m+p2))
    e2=w*w-2*pi/3
    if e2<=0: return None
    for n in itertools.product(range(-4,5),repeat=2):
        t+=3*nt*exp(-q*x*sqrt(e2+(2*pi/w)**2*sum(k*k for k in n)))
    return t
def phi(x,G,nt):
    a,b=r(x,G,nt),r(x,G,nt,2.0); return 2*a-b   # dilute gas: log Z = sum of one-particle weights
S2=[(3.78,1),(5.45,5),(6.0,1)]; S3=[(3.41,1),(4.89,5),(5.3,1),(5.1,1)]
for name,G,nt in(('SU(2)',S2,1),('SU(3)',S3,2)):
    print(name,[(x/100,round(phi(x/100,G,nt),4)) for x in range(130,231,10)])
    lo,hi=1.2,4
    for _ in range(40):
        m=(lo+hi)/2
        if phi(m,G,nt)>.058: lo=m
        else: hi=m
    print('  passes at L*sqrt(sigma) =',round(hi,3),' L =',round(hi*0.1973/0.44,2),'fm, side',round(2*hi*0.1973/0.44,2),'fm')
    for th in(.0594,.0644,.5):
        lo,hi=.9,4
        for _ in range(40):
            m=(lo+hi)/2; v=phi(m,G,nt) if 4*m*m>2.1 else 9
            if v>th: lo=m
            else: hi=m
        print('   level',th,'->',round(hi,3))
