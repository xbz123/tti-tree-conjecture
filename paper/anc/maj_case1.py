import sympy as sp
k1,k2,t1,t2,p,q,N=sp.symbols('k1 k2 t1 t2 p q N',nonnegative=True)
t=t1+t2; d=t1-t2
# exact E1 (before using N>=t+1):
Phi=t2*(N-t1)
E1=(k1+k2)*Phi - k1*k2*(2*t2-k2+1) + k2*(d-k1)*(N-k1)
# brute verify E1 equals TopY(k)-TopX1(k1)-TopX2(k2) for k=k1+k2<=t1
def chain(n,T): return [i*(n-2*T+i-1) for i in range(1,T+1)]
ok=True
for n in range(6,40):
  h=n//2
  for T1 in range(1,h):
    for T2 in range(1,T1+1):
      T=T1+T2
      if T>h-1: continue
      Y=sorted(chain(n,T));X1=sorted(chain(n,T1));X2=sorted(chain(n,T2))
      for K1 in range(0,T1+1):
        for K2 in range(0,T2+1):
          if K1+K2>T1: continue
          lhs=sum(Y[len(Y)-K1-K2:]) - sum(X1[len(X1)-K1:]) - sum(X2[len(X2)-K2:])
          val=E1.subs({k1:K1,k2:K2,t1:T1,t2:T2,N:n-1-T})
          if lhs!=val: ok=False;print('mismatch',n,T1,T2,K1,K2,lhs,val);break
print('formula ok',ok)
f=sp.expand(E1.subs(N,t+1))
print('f=',sp.factor(f))
g=sp.expand(f.subs({t1:k1+k2+p, t2:k2+q}))
print(sp.Poly(g,k1,k2,p,q).terms())
# coefficient of N in E1:
print('coefN',sp.factor(sp.expand(E1).coeff(N)))
