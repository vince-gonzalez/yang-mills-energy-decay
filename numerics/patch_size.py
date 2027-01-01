# Independent links (beta=0), blocks of radius R=1 (side 2 units, so one link sits in 2^4 half-open cells; counted here as closed boxes: up to 3 per axis
# at grid points, 2 elsewhere). Patch = n^4 blocks. Averaged constant for one-link functions vs relative boundary loss.
# loss/a = prod over axes: 5^4-(5-6/n)^4  (neighbours at distance <=2 per axis)
from itertools import product
for n in (10,20,40,80,160,320):
    loss=5**4-(5-6/n)**4
    # m consecutive blocks per axis contain the link; average over windows of n: sum m_s^2 / sum m_s, per axis
    m=2; c=[min(m,k) for k in range(1,m)]+[m]*(n-m+1)+[min(m,k) for k in range(1,m)]
    eps=(sum(x*x for x in c)/sum(c))**4
    print(n,'blocks per side: loss',round(loss,2),' averaged eps (free links)',round(eps,2),' worst single patch eps',1,' passes:',eps>loss)
