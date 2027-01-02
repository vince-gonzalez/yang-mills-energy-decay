"""ESTIMATE (physics, not proof) for SU(2) in four dimensions: the rate that the length inequality needs, divided by r = d log(1/a)/d beta.
A dilute gas of glueballs and of flux strings that wrap around the box (Arvis energies, as in passing_size.py), box S x (2S)^3, lengths in units of 1/sqrt(sigma).
If A depends on the physical length t and side V only, the ratio is 1 + V dA/dV / (t dA/dt). The energy of a string is sigma V, so it falls twice as fast as a mass."""
import numpy as np
G=[(3.78,1),(5.45,5),(6.0,1)]
def parts(t,V):
    n=np.arange(-12,13); a=(2*np.pi/V)**2; n3=(n[:,None,None]**2+n[None,:,None]**2+n[None,None,:]**2).ravel(); n2=(n[:,None]**2+n[None,:]**2).ravel(); e2=V*V-2*np.pi/3
    f=lambda t: (sum(d*np.sum(np.exp(-t*np.sqrt(m*m+a*n3))) for m,d in G), 3*np.sum(np.exp(-t*np.sqrt(e2+a*n2))))
    x,y=f(t),f(2*t); return 2*x[0]-y[0],2*x[1]-y[1]
A=lambda t,V: sum(parts(t,V)); h=1e-4
print('S, number of the box, share of the strings, largest ratio over lengths t in [S/2,S]')
for S in (1.3,1.5,1.7,1.92,2.2,2.6,3,4,6,8):
    V=2*S; g,s=parts(S,V)
    print('  %.2f  %.1e  %.2f  %.3f'%(S,g+s,s/(g+s),max(1+V*(A(t,V+h)-A(t,V-h))/(t*(A(t+h,V)-A(t-h,V))) for t in np.linspace(S/2,S,11))))
