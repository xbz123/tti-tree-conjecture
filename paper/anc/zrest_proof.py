# Symbolic checks for the chain inequality: odd n / even k, and even n (Round 9b).
import sympy as sp
from fractions import Fraction as Fr
exec(open('amgm.py').read())
j,H,r,d,s,u,t,sg,p,m=sp.symbols('j H r delta s u t sigma p m')
S=lambda q: q*(q+1)*(2*q+1)/6
def cert(V2,g,lam,rmax,subs):
    P=sp.expand(sp.cancel((V2-lam*g)*12*u**2*(2*s+1)))
    Pt=sp.expand(sp.cancel(P.subs(r,rmax*t/(1+t))*(1+t)**4))
    Pp=sp.Poly(sp.expand(Pt.subs(subs)),sg,p,t)
    ok,c=cover(Pp); assert ok,c
def finite_j2(V2f,gf,rs):
    for rr in rs:
        gv=gf(rr)
        if gv>=0: assert V2f(rr)>=0
# ---------- odd n, even k: a=j^2, X_s=s(2H+s)-H, T2 over i<=j-1, H>=j, r=j-1-m2 in [0,j-1]
a=j**2
assert sp.expand(H*j**2+S(j)+(j-1)*j**2-S(j-1)-a*(H+j))==0              # C(h)=0 identity
B=(2*r+1)*j-r*(r+1); R=j*r*(r+1)-S(r); m2=j-1-r
assert sp.expand(B-(a-m2*(m2+1)))==0 and sp.expand(R-((j-1-m2)*a-S(j-1)+S(m2)))==0
psi0=j*d**2-B*d+R
assert sp.expand(psi0-(j*(d-r)*(d-r-1)+r*(r+1)*d-S(r)))==0             # integer form of piece 0
assert sp.expand((r+1)**2-4*r*(4*r+5)/6 - (-5*r**2-4*r+3)/3)==0         # disc<0 for r>=1
assert sp.expand(psi0.subs(d,r+1)-r*(r+1)*(4*r+5)/6)==0                 # endpoint fix: >= 2r+1 for r>=1
jj=s+u; Bv=((2*r+1)*jj-r*(r+1)); Rv=jj*r*(r+1)-S(r); v2=Bv**2/(4*u**2)
V2=s**2*(v2-(s+1)**2)/(2*s+1)+S(s)+Rv-u*v2; g=v2-jj*(2*s-1)-s**2
cert(V2,g,s/4,jj-1,{s:2+sg,u:1+p}); cert(V2,g,1,jj-1,{s:1,u:2+p})
finite_j2(lambda rr:V2.subs({s:1,u:1,r:rr}),lambda rr:g.subs({s:1,u:1,r:rr}),[0,1])
mm=sp.symbols('mm'); D=H+j-mm
assert sp.expand(H*j**2+S(j)-(a-mm*(mm+1))*D+((j-1-mm)*a-S(j-1)+S(mm))-(mm*(mm+1)*D+S(mm)))==0  # delta_max, m2>=1
assert sp.expand(H*j**2+S(j)-a*(H+j-1)+((j-1)*a-S(j-1))-j**2)==0                              # delta_max, m2=0
print("odd n, even k: verified")
# ---------- even n: f(u)=u(u-1), a=j(j+1), X_s=s(2H+s-1), T2 over i<=j, H>=j+1, r=j-m2 in [0,j]
a=j*(j+1); Sp=lambda q: S(q)-q*(q+1)/2      # sum_{i<=q} i(i-1)
assert sp.expand(H*j*(j+1)+Sp(j)+(j*a-Sp(j))-a*(H+j))==0
B=r*(2*j+1-r); R=j*r*(r+1)-(r-1)*r*(r+1)/3; m2=j-r
assert sp.expand(B-(a-m2*(m2+1)))==0 and sp.expand(R-((j-m2)*a-Sp(j)+Sp(m2)))==0
psi0=j*d*(d-1)-B*d+R
assert sp.expand(psi0-(j*(d-r)*(d-r-1)+r*(r-1)*(d-(r+1)/3)))==0
assert sp.expand((r+2)**2-4*(2*r**2+3*r+1)/3-(-5*r**2+8)/3)==0          # disc<0 for r>=2
assert sp.expand(psi0.subs(d,r+1)-sp.Rational(2,3)*r*(r-1)*(r+1))==0    # >= 2r for r>=2
Bv=r*(2*jj+1-r); Rv=jj*r*(r+1)-(r-1)*r*(r+1)/3; v=(Bv+u)/(2*u); w=v*(v-1)
V2=s*(w-s*(s+1))/2+Sp(s)+Rv-u*v**2; g=w-s*(2*(jj+1)+s-1)
cert(V2,g,s/4,jj,{s:2+sg,u:1+p}); cert(V2,g,1,jj,{s:1,u:2+p})
finite_j2(lambda rr:V2.subs({s:1,u:1,r:rr}),lambda rr:g.subs({s:1,u:1,r:rr}),[0,1,2])
D=H+j-mm
assert sp.expand(H*a+Sp(j)+mm*(mm+1)*D+((j-mm)*a-Sp(j)+Sp(mm))-a*D-(mm*(mm+1)*(D-sp.Rational(1,2))+S(mm)))==0
assert sp.expand(H*a+Sp(j)+(j*a-Sp(j))-a*(H+j-1)-a)==0
print("even n: verified")
