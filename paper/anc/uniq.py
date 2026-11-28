import sys
def mult(n,k):
    h=n//2
    if n%2==0: j=(k+1)//2-1; return j*(j+1),(h-j)*(h-j-1)
    if k%2==1: j=(k-1)//2; return j*(j+1),(h-j)**2
    j=k//2; return j*j,(h+1-j)*(h-j)
def rooted(n):  # Beyer-Hedetniemi level sequences
    L=list(range(n))
    while True:
        yield L[:]
        p=max((i for i in range(n) if L[i]>1),default=None)
        if p is None: return
        q=max(i for i in range(p) if L[i]==L[p]-1)
        for i in range(p,n): L[i]=L[i-(p-q)]
def tree(L):
    n=len(L);adj=[[] for _ in range(n)];st=[]
    for i,l in enumerate(L):
        while len(st)>l: st.pop()
        if st: adj[st[-1]].append(i);adj[i].append(st[-1])
        st.append(i)
    return adj
def sig(adj):
    n=len(adj);S=[]
    for s in range(n):
        d=[-1]*n;d[s]=0;q=[s]
        for x in q:
            for y in adj[x]:
                if d[y]<0:d[y]=d[x]+1;q.append(y)
        S.append(sum(d))
    return S
n=int(sys.argv[1]);h=n//2
strict={k:True for k in range(1,h+1)}; cnt=0
seen=set()
for L in rooted(n):
    adj=tree(L)
    if max(len(a) for a in adj)<=2: continue
    S=sig(adj);key=tuple(sorted(S))
    if key in seen: continue
    seen.add(key);cnt+=1
    m=min(S);phi=[x-m for x in S]
    for k in range(1,h+1):
        a,b=mult(n,k)
        G=sum(max(x-b,0)-min(x,a) for x in phi)
        if G==0: strict[k]=False
print(n,cnt,"k strict for all non-paths:",[k for k in strict if strict[k]])
