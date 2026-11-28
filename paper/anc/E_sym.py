# Symbolic proof of (E): a(n-k)+b k = D_k(P_n), as polynomial identities in h, j.
from sympy import symbols, summation, simplify, expand
h,j,d,m=symbols('h j d m',integer=True)
res={}
# n odd = 2h+1, phi multiset: 0 once, d^2 twice (d=1..h)
n=2*h+1
# k=2j+1
top=2*summation(d**2,(d,h-j+1,h))+(h-j)**2; bot=2*summation(d**2,(d,1,j))
res['odd n, odd k']=expand(top-bot-(j*(j+1)*(n-(2*j+1))+(h-j)**2*(2*j+1)))
# k=2j
top=2*summation(d**2,(d,h-j+1,h)); bot=2*summation(d**2,(d,1,j-1))+j**2
res['odd n, even k']=expand(top-bot-(j**2*(n-2*j)+(h+1-j)*(h-j)*(2*j)))
# n even = 2h, phi multiset: m(m+1) twice, m=0..h-1 ; j=ceil(k/2)-1
n=2*h
a=j*(j+1); b=(h-j)*(h-j-1)
# k=2j+1: top = 2*sum_{m=h-j}^{h-1} m(m+1) + (h-j-1)(h-j) ; bottom = 2*sum_{m=0}^{j-1} m(m+1) + j(j+1)
top=2*summation(m*(m+1),(m,h-j,h-1))+(h-j-1)*(h-j); bot=2*summation(m*(m+1),(m,0,j-1))+j*(j+1)
res['even n, odd k']=expand(top-bot-(a*(n-(2*j+1))+b*(2*j+1)))
# k=2j+2: top = 2*sum_{m=h-j-1}^{h-1} m(m+1); bottom = 2*sum_{m=0}^{j} m(m+1)
top=2*summation(m*(m+1),(m,h-j-1,h-1)); bot=2*summation(m*(m+1),(m,0,j))
res['even n, even k']=expand(top-bot-(a*(n-(2*j+2))+b*(2*j+2)))
for k_,v in res.items(): print(k_,'difference =',simplify(v))
