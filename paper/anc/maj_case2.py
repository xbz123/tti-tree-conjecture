import sympy as sp
n,t1,t2,k1,k2,i,j=sp.symbols('n t1 t2 k1 k2 i j',integer=True)
u,r,q,d,w=sp.symbols('u r q d w',nonnegative=True)
t=t1+t2
X1=lambda jj: jj*(n-2*t1+jj-1)
X2=lambda ii: ii*(n-2*t2+ii-1)
Phi=t2*(n-t-t1-1)
R=k1+k2-t1
expr=sp.summation(X1(j),(j,1,t1-k1)) + t1*Phi - 2*t1*sp.summation(i,(i,t2-R+1,t2)) - sp.summation(X2(i),(i,t2-k2+1,t2-R))
# brute check
def chain(nn,T): return [ii*(nn-2*T+ii-1) for ii in range(1,T+1)]
ok=True
for nn in range(6,40):
  h=nn//2
  for T1 in range(1,h):
    for T2 in range(1,T1+1):
      T=T1+T2
      if T>h-1: continue
      Y=sorted(chain(nn,T));A=sorted(chain(nn,T1));B=sorted(chain(nn,T2))
      for K1 in range(0,T1+1):
        for K2 in range(0,T2+1):
          if K1+K2<=T1: continue
          lhs=sum(Y[len(Y)-K1-K2:])-sum(A[len(A)-K1:])-sum(B[len(B)-K2:])
          if lhs!=expr.subs({n:nn,t1:T1,t2:T2,k1:K1,k2:K2}): ok=False
print('formula ok',ok)
# substitute: k1=t1-u, k2=u+r, t2=u+r+q, t1=t2+d, n = 1+t+(t+1+w) i.e. N=n-1-t=t+1+w
sub={k1:t1-u,k2:u+r}
e=expr.subs(sub)
e=e.subs(t1,t2+d).subs(t2,u+r+q)
e=e.subs(n,1+(2*(u+r+q)+d)+(2*(u+r+q)+d)+1+w)
e=sp.expand(e)
P=sp.Poly(e,u,r,q,d,w)
neg=[(m,c) for m,c in P.terms() if c<0]
print('num terms',len(P.terms()),'negative terms',neg)
# with r=1+r'
r1=sp.symbols('r1',nonnegative=True)
P2=sp.Poly(sp.expand(e.subs(r,1+r1)),u,r1,q,d,w)
print('neg after r=1+r1:',[(m,c) for m,c in P2.terms() if c<0])
