# Proof script for (W): D2*beta(x) >= b0*U_X2(x) on [n, M2]  (hence (P), the CC case of (F)).
# Setting: X1=chain t1, X2=chain t2, Y=chain t, t=t1+t2, 2<=t2<=t1, t<=h-1 (n>=2t+2); beta=U_Y-U_X1-U_X2;
# b0=beta(0)=t1 t2 (n-2t-2); S2=D2=sum X2 - t2 (n-2) = U_X2(n).
# Pointwise bound used (from U_S(x)=max_q sum_{i>q}(S_i-x)):  beta(x) >= b0 - K(p1,p2) + (Y_{p1+p2}-x)^+,
#   p_i = #{X_i <= x},  K(q1,q2) = sum_{i<=q1+q2} Y_i - sum_{i<=q1} X1_i - sum_{i<=q2} X2_i.
# Also p2 <= p1 <= p2+d (d=t1-t2) because X1_p = X2_p - 2dp and X1_{p+d} = X2_p + d(n-1-t).
import sympy as sp
n,t1,t2,q1,q2,s,j,a,sg,dl,e,p,pi=sp.symbols('n t1 t2 q1 q2 s j a sigma delta e p pi',integer=True,nonnegative=True)
t=t1+t2
F=lambda T,q: (n-2*T-1)*q*(q+1)/2+q*(q+1)*(2*q+1)/6          # sum of the q smallest of chain T
K=sp.expand(F(t,q1+q2)-F(t1,q1)-F(t2,q2))
assert sp.expand(K-(q1*q2*(n+q1+q2-2*t)-t2*q1*(q1+1)-t1*q2*(q2+1)))==0
X=lambda T,i: i*(n-2*T+i-1)
assert sp.expand(X(t1,q2)-(X(t2,q2)-2*(t1-t2)*q2))==0
assert sp.expand(X(t1,q2+t1-t2)-(X(t2,q2)+(t1-t2)*(n-1-t)))==0
c2=n-2*t2-1
S2=t2*(t2-1)*(3*c2+2*t2-7)/6
assert sp.expand(sp.summation(X(t2,j),(j,1,t2))-t2*(n-2)-S2)==0
b0=t1*t2*(n-2*t-2)
assert sp.expand(sp.summation(X(t,j),(j,1,t))-sp.summation(X(t1,j),(j,1,t1))-sp.summation(X(t2,j),(j,1,t2))-b0)==0
W2=(t2-s)*(t2-s+1)*(3*c2+6*t2-4*(t2-s)+1)/6                     # = U_X2(X2_s)
def nonneg(expr,label):
    expr=sp.expand(expr); P=sp.Poly(expr,*sorted(expr.free_symbols,key=str))
    assert all(c>=0 for c in P.coeffs()), label
    print(label,': all',len(P.coeffs()),'coefficients >= 0 in',P.gens)
# Part 1: cells with 2<=p2=s<=t2-1, p1=s+j, 0<=j<=d:  S2*K(s+j,s) <= b0*(S2-W2(s))
G=36*(b0*(S2-W2)-S2*K.subs({q1:s+j,q2:s}))
G=G.subs(t1,t2+j+dl).subs(n,2*(2*t2+j+dl)+2+e).subs(t2,s+1+a).subs(s,2+sg)
nonneg(G,'cells p2>=2')
# Part 2: first cell p2=1, x in [n, X2_2):  K(p,1) - (Y_{p+1}-n) = -t2 (p-1)(p+2) <= 0
Kp1=K.subs({q1:p,q2:1})
assert sp.expand(Kp1-(X(t,p+1)-n)+t2*(p-1)*(p+2))==0
# sigma = b0(t2-1)-S2 = t2(t2-1)[t1 e - (3e+6t1+2t2-4)/6] with e=n-2t-2; sigma<0 forces e in {0,1}
ee=n-2*t-2
assert sp.expand(b0*(t2-1)-S2 - t2*(t2-1)*(t1*ee-(3*ee+6*t1+2*t2-4)/6))==0
# e>=2: 6 t1 e - 3e - 6t1 - 2t2 + 4 >= 0 ; write t1=t2+dl, e=2+E
E_=sp.Symbol('E',nonnegative=True)
nonneg(sp.expand((6*t1*ee-3*ee-6*t1-2*t2+4).subs(n,2*t+4+E_).subs(t1,t2+dl).subs(t2,2+a)),'sigma>=0 when e>=2')
# e=1 (n=2t+3): B = b0(t2-1)(Y_{p+1}-n) - S2 K(p,1) >= 0 for p>=1, t1>=t2+p-1
B=sp.expand(6*(b0*(t2-1)*(X(t,p+1)-n)-S2*Kp1)).subs(n,2*t+3)
B=sp.expand(sp.cancel(B/(t2*(t2-1))))
nonneg(B.subs(t1,t2+p-1+dl).subs({p:1+pi,t2:2+a}),'first cell, e=1')
print('(W) algebra verified.')
