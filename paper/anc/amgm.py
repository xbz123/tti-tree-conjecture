import sympy as sp, itertools
def cover(Pp):
  d={m:sp.nsimplify(c) for m,c in zip(Pp.monoms(),Pp.coeffs())}
  pos={m:c for m,c in d.items() if c>0}; neg={m:-c for m,c in d.items() if c<0}
  used={}
  cert=[]
  for m,c in sorted(neg.items(),key=lambda x:-x[1]):
    ok=False
    # candidate pairs
    cands=[]
    for m1 in pos:
      m2=tuple(2*a-b for a,b in zip(m,m1))
      if m2 in pos and m1<m2: cands.append((m1,m2))
    for m1,m2 in sorted(cands,key=lambda q:-(pos[q[0]]*pos[q[1]])):
      a1=pos[m1]-used.get(m1,0); a2=pos[m2]-used.get(m2,0)
      if a1<=0 or a2<=0: continue
      # need x*y>=(c/2)^2 with x<=a1,y<=a2; take x=a1/2? try proportional
      if a1*a2>=(c/2)**2*4:   # use half of each
        x=a1/2; y=a2/2
        if x*y>=(c/2)**2:
          used[m1]=used.get(m1,0)+x; used[m2]=used.get(m2,0)+y; cert.append((m,c,m1,m2)); ok=True;break
      if a1*a2>=(c/2)**2:
        used[m1]=used.get(m1,0)+a1; used[m2]=used.get(m2,0)+a2; cert.append((m,c,m1,m2)); ok=True;break
    if not ok: return False,(m,c,cands[:5])
  return True,cert
