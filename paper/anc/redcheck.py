# Cross-check: C(z,0) computed directly equals -Phi(delta) from the reduced formulas (with the cap), all three cases.
def mult(n,k):
    h=n//2
    if n%2==0: j=(k+1)//2-1; return j,j*(j+1),(h-j)*(h-j-1)
    if k%2==1: j=(k-1)//2; return j,j*(j+1),(h-j)**2
    j=k//2; return j,j*j,(h+1-j)*(h-j)
g=lambda x,a,b:max(x-b,0)-min(x,a)
bad=0;tot=0
for n in range(4,260):
  h=n//2
  for k in range(1,h+1):
    j,a,b=mult(n,k);H=h-j
    for z in range(1,h+1):
      c=n-2*z-1;d=h-z
      C=sum(g(i*(c+i),a,b) for i in range(1,z+1))
      if n%2==1:
        w=d*d; X=[s*(2*H+s)-(H if k%2==0 else 0) for s in range(1,j+1)]; y0=lambda i:i*i
      else:
        w=d*(d-1); X=[s*(2*H+s-1) for s in range(1,j+1)]; y0=lambda i:i*(i-1)
      T1=sum(min(w,x) for x in X)
      L=h-d
      T2=sum(min(2*d*i,a-y0(i)) if i<=L else a-y0(i) for i in range(1,h+1) if y0(i)<a)
      Phi=T1+T2-a*d; tot+=1
      if C!=-Phi: bad+=1; 
      if C!=-Phi and bad<4: print(n,k,z,C,-Phi)
print("checked",tot,"mismatches",bad)
