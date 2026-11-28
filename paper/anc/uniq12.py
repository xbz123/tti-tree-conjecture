exec(open('uniq.py').read().split('n=int(sys.argv[1])')[0])
import sys
for n in range(4,15):
  def Dk(S,k):
    T=sorted(S); return sum(T[-k:])-sum(T[:k])
  P=list(range(n)); pathS=[sum(abs(i-x) for x in P) for i in P]
  d1,d2=Dk(pathS,1),Dk(pathS,2); bad=0;cnt=0
  for L in rooted(n):
    adj=tree(L)
    if max(len(a) for a in adj)<=2: continue
    S=sig(adj); cnt+=1
    if Dk(S,1)==d1 and Dk(S,2)==d2: bad+=1
    assert Dk(S,1)<=d1 and Dk(S,2)<=d2
  print(n,cnt,"non-paths with D1,D2 equal to path:",bad)
