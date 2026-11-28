/* For every tree on n vertices (graph6 on stdin), check D_k(T) <= D_k(P_n) for all k<=n/2,
   where D_k = (sum of k largest transmissions) - (sum of k smallest). Also counts trees with
   equality for every k (should be only the path). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MAXN 64
int n, adj[MAXN][MAXN], deg[MAXN];
long sig[MAXN];
static int cmp(const void*a,const void*b){long x=*(long*)a,y=*(long*)b;return (x>y)-(x<y);}
void parse(char*s){ int N=s[0]-63; n=N; memset(deg,0,sizeof deg); int bit=0; char*p=s+1;
  for(int j=1;j<N;j++)for(int i=0;i<j;i++){ int byte=bit/6, off=5-bit%6; if((p[byte]-63)>>off&1){adj[i][deg[i]++]=j;adj[j][deg[j]++]=i;} bit++; } }
void sigma(){ int q[MAXN],d[MAXN]; for(int s=0;s<n;s++){ for(int i=0;i<n;i++)d[i]=-1; d[s]=0; int h=0,t=0; q[t++]=s; long sum=0;
  while(h<t){int u=q[h++]; sum+=d[u]; for(int k=0;k<deg[u];k++){int w=adj[u][k]; if(d[w]<0){d[w]=d[u]+1;q[t++]=w;}}} sig[s]=sum; } }
int main(int argc,char**argv){ int nn=atoi(argv[1]); long P[MAXN]; long Dp[MAXN];
  for(int i=0;i<nn;i++) P[i]=(long)i*(i+1)/2+(long)(nn-1-i)*(nn-i)/2; qsort(P,nn,sizeof(long),cmp);
  for(int k=1;k<=nn/2;k++){Dp[k]=0;for(int i=0;i<k;i++)Dp[k]+=P[nn-1-i]-P[i];}
  char line[4096]; long cnt=0,bad=0,alleq=0; long maxratio_num=0;
  while(fgets(line,sizeof line,stdin)){ line[strcspn(line,"\n")]=0; parse(line); sigma(); qsort(sig,n,sizeof(long),cmp);
    long D=0; int eq=1; cnt++;
    for(int k=1;k<=n/2;k++){ D+=sig[n-k]-sig[k-1]; if(D>Dp[k]){bad++; if(bad<5)printf("VIOLATION %s k=%d\n",line,k); eq=0; break;} if(D!=Dp[k])eq=0; }
    if(eq)alleq++; }
  printf("n=%d trees=%ld violations=%ld equal-for-all-k=%ld\n",nn,cnt,bad,alleq); return 0; }
