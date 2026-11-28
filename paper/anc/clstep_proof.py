# Proof script for the CL step (E(T)>0 => E(T+1)>=E(T)), case a>n.
# Checks the closed forms used and proves Q>=0 by a positive-coefficient substitution.
import sympy as sp
c,T,m,k,r,e,mu,j,q,p,i=sp.symbols('c T m k r e mu j q p i',integer=True)
# chains: X1_j=j(c+j) (chain T, c=n-2T-1), Y_i=i(c-2+i) (chain T+1), Phi=c-1
X1=lambda jj: jj*(c+jj); Y=lambda ii: ii*(c-2+ii); Phi=c-1; n=c+2*T+1; l=n-2
assert sp.expand(Y(1)-Phi)==0 and sp.expand(Y(j+1)-X1(j)-Phi)==0
assert sp.expand(X1(j+1)-X1(j)-(c+2*j+1))==0          # gaps c+2j+1 > Phi
S1=sp.summation(X1(j),(j,1,T))-T*l
assert sp.expand(S1-T*(T-1)*(3*c+2*T-7)/6)==0
b0=sp.summation(Y(i),(i,1,T+1))-sp.summation(X1(j),(j,1,T))-l
assert sp.expand(b0-T*(Phi-2))==0
V=lambda qq: qq*(qq+1)*(3*c+6*T-4*qq+1)/6
Vsum=sp.summation(X1(T-q+i)-X1(T-q),(i,1,q))
assert sp.expand(Vsum-V(q))==0
Q6=sp.expand(6*(S1-V(m)-V(k)+m*(2*T-(r-1)*Phi))).subs(r,T-m-k)
Q6=sp.expand(Q6)
A1=Q6.coeff(c,1); A0=Q6.coeff(c,0)
assert sp.expand(A1-3*((T-m)*(T-m-1)+k*(2*m-k-1)))==0
G=sp.expand((r*A0+(r+2*T+e)*A1).subs(T,m+k+r))   # = r*Q6 with c*r=r+2T+e
K,R,E,M=sp.symbols('K R E M',integer=True,nonnegative=True)
for name,expr in [('k>=1',G.subs(m,k+mu).subs({k:1+K,r:1+R,e:1+E})),('k=0',G.subs(k,0).subs({m:1+M,r:1+R,e:1+E}))]:
    P=sp.Poly(sp.expand(expr),*sorted(sp.expand(expr).free_symbols,key=str))
    assert all(co>=0 for co in P.coeffs()), name
    print(name,': all',len(P.coeffs()),'coefficients >= 0 in',P.gens)
print('CL-step algebra verified.')
