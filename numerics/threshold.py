from math import *
# one excited level y=exp(-E S); P=log(1+y^th)-th log(1+y)
def best(k):
    # largest y with k*g(y)+log y<0
    lo,hi=-60,-0.01
    def g(ly,th):
        y=exp(ly); a=y**th
        return (log(1+a)-th*y*ly/(1+y))/(th*(a/(1+a)-y/(1+y)))
    def f(ly): return min((k*g(ly,i/400)+ly,i/400) for i in range(40,400))
    def fh(ly): return k*g(ly,.5)+ly
    def root(h):
        a,b=-40,-.5
        for _ in range(60):
            m=(a+b)/2
            if h(m)<0:a=m
            else:b=m
        return a
    A=root(lambda l:f(l)[0]);B=root(fh)
    p=lambda ly:2*log(1+exp(ly/2))-log(1+exp(ly))
    return A,f(A)[1],p(A),B,p(B)
for k in (1,2,3): print(k+1,'D: best',best(k))
