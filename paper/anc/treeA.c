// For trees (graph6 from gentreeg): A(T) = sum_{u<v} |sigma(u)-sigma(v)| (transmission irregularity),
// HT(T) = (n-1)W(T) + A(T). Report max of A and max of HT, and the path's values.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MAXN 40
int n, adj[MAXN][MAXN];
int parse(const char*s){n=s[0]-63;memset(adj,0,sizeof adj);int bit=0;const char*p=s+1;
 for(int j=1;j<n;j++)for(int i=0;i<j;i++){int c=p[bit/6]-63;int b=(c>>(5-bit%6))&1;bit++;if(b)adj[i][j]=adj[j][i]=1;}return n;}
int main(){char line[256];long long bestA=-1,bestH=-1;char bA[256]="",bH[256]="";long cnt=0;int cntA=0,cntH=0;
 while(fgets(line,sizeof line,stdin)){line[strcspn(line,"\n")]=0;parse(line);cnt++;
  long long sig[MAXN];long long W=0;
  for(int s=0;s<n;s++){int d[MAXN];for(int i=0;i<n;i++)d[i]=-1;int q[MAXN],h=0,t=0;d[s]=0;q[t++]=s;
   while(h<t){int u=q[h++];for(int v=0;v<n;v++)if(adj[u][v]&&d[v]<0){d[v]=d[u]+1;q[t++]=v;}}
   sig[s]=0;for(int i=0;i<n;i++)sig[s]+=d[i];W+=sig[s];}
  W/=2; long long A=0; for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)A+=llabs(sig[i]-sig[j]);
  long long H=(n-1)*W+A;
  if(A>bestA){bestA=A;strcpy(bA,line);cntA=1;}else if(A==bestA)cntA++;
  if(H>bestH){bestH=H;strcpy(bH,line);cntH=1;}else if(H==bestH)cntH++;}
 printf("trees %ld maxA %lld (%d attain) %s maxHT %lld (%d attain) %s\n",cnt,bestA,cntA,bA,bestH,cntH,bH);}
