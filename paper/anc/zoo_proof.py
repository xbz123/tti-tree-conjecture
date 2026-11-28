# Symbolic checks for the chain inequality, odd n, odd k (Round 9).
import sympy as sp
j,H,s,u,r,m,d,v,p,t,y,rho,x=sp.symbols('j H s u r m delta v p t y rho x')
S=lambda q: q*(q+1)*(2*q+1)/6
a=j*(j+1)
# (1) identity at delta=0: sum_{s=1}^j (2Hs+s^2) = H a + S(j); sum_{i<=j}(a-i^2)= j a - S(j); total = a(H+j)=a h
assert sp.expand(H*a+S(j)+j*a-S(j)-a*(H+j))==0
# (2) with r=j-m2: B=a-m2(m2+1)=r(2j+1-r), R=sum_{i>m2}(a-i^2)= j r^2-(r-1)r(2r-1)/6,  4jR-B^2=r(r-1)E
m2=j-r; B=a-m2*(m2+1); R=(j-m2)*a-S(j)+S(m2)
assert sp.expand(B-r*(2*j+1-r))==0
assert sp.expand(R-(j*r**2-(r-1)*r*(2*r-1)/6))==0
E=sp.Rational(8,3)*j*r+sp.Rational(2,3)*j-r**2+r
assert sp.expand(4*j*R-B**2-r*(r-1)*E)==0     # E>=0 for 0<=r<=j
# (3) endpoint delta=h-m2 (m2>=1): full value = M(h-m2)+S(m2); loss <= sum_t t(2D+t) = D M + S(m2)
D,mm=sp.symbols('D mm')
assert sp.expand(H*a+S(j)+mm*(mm+1)*(H+j-mm)+((j-mm)*a-S(j)+S(mm))-a*(H+j-mm)-(mm*(mm+1)*(H+j-mm)+S(mm)))==0
# (4) vertex, piece s<j, region s<=1.5u (u=j-s): 12u*V1 = W >= 0
jj=s+u; aa=jj*(jj+1); BB=r*(2*jj+1-r); RR=jj*r**2-(r-1)*r*(2*r-1)/6
V1=(jj+1)*s*(s+1)+S(s)+RR-BB**2/(4*u)
W=sp.expand(12*u*V1)
W1=sp.expand(W.subs(r,1+rho))                       # integer r>=1
Wt=sp.expand(sp.cancel(W1.subs(rho,(s+u-1)*t/(1+t))*(1+t)**4))
Wy=sp.expand(sp.cancel(Wt.subs(s,sp.Rational(3,2)*u*y/(1+y))*(1+y)**4))
Wp=sp.Poly(sp.expand(Wy.subs(u,1+p)),p,t,y)
dct=dict(zip(Wp.monoms(),Wp.coeffs()))
neg={k:c for k,c in dct.items() if c<0}
assert neg=={(4,2,1):-18}, neg
assert dct[(4,1,2)]==108 and dct[(4,3,0)]==8 and 18**2<4*108*8   # 108ty^2+8t^3-18t^2y>=0
assert all(c>=0 for c in sp.Poly(sp.expand(W.subs(r,0)),s,u).coeffs())
# (5) vertex, region s>=1.5u: V2 - lam*g with lam=s(s-j/2)/j has v^2-coefficient -(j-s)^2/j
V2c=sp.Rational(3,2)*s-j; lam=s*(s-j/2)/j
assert sp.simplify(V2c-lam+(j-s)**2/j)==0
print("odd n, odd k: all symbolic checks verified")
