/* Exact max over trees of D_k(T) via DP over rooted trees at a centroid.
   D = sum_e (n-2 t_e)(alpha_e - beta_e) for any labelling X,Y (|X|=|Y|=k), t_e = size below e.
   Phi(z,p,q): best value of a branch of size z (incl. its top edge) holding p X- and q Y-labels.
   K(Z,P,Q): best total over a multiset of child branches.  Compare with D_k(P_n). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define NEG (-(1LL<<60))
int n,k,H;
long long *Phi,*K,*Kt;
#define I3(a,b,c,B,C) (((long long)(a)*(B)+(b))*(C)+(c))
int main(int argc,char**argv){
  int n0=atoi(argv[1]), n1=atoi(argv[2]);
  for(n=n0;n<=n1;n++){ H=n/2;
    long long P[200]; for(int i=0;i<n;i++)P[i]=(long long)i*(i+1)/2+(long long)(n-1-i)*(n-i)/2;
    for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(P[j]<P[i]){long long t=P[i];P[i]=P[j];P[j]=t;}
    int okall=1;
    for(k=1;k<=n/2;k++){
      int B=k+1;
      Phi=malloc(sizeof(long long)*(H+1)*B*B); K=malloc(sizeof(long long)*(n)*B*B);
      for(long long i=0;i<(long long)(H+1)*B*B;i++)Phi[i]=NEG;
      for(long long i=0;i<(long long)n*B*B;i++)K[i]=NEG;
      K[I3(0,0,0,B,B)]=0;
      /* sizes z=1..H: Phi(z) needs K(z-1) over children of size <= z-1 (all < z); K built incrementally */
      for(int z=1;z<=H;z++){
        /* K(z-1,.,.) is complete for children sizes <= z-1? build K(Z) for Z=z-1 using child sizes 1..z-1 */
        int Z=z-1;
        if(Z>=1) for(int Pp=0;Pp<=k;Pp++)for(int Q=0;Q<=k;Q++){ long long best=NEG;
          for(int z2=1;z2<=Z;z2++)for(int p2=0;p2<=Pp;p2++)for(int q2=0;q2<=Q;q2++){
            long long a=Phi[I3(z2,p2,q2,B,B)], b=K[I3(Z-z2,Pp-p2,Q-q2,B,B)];
            if(a>NEG&&b>NEG&&a+b>best)best=a+b; }
          K[I3(Z,Pp,Q,B,B)]=best; }
        for(int p=0;p<=k;p++)for(int q=0;q<=k;q++){ if(p+q>z)continue; long long best=NEG;
          for(int l=0;l<3;l++){ int pp=p-(l==1), qq=q-(l==2); if(pp<0||qq<0)continue;
            long long v=K[I3(z-1,pp,qq,B,B)]; if(v>best)best=v; }
          if(best>NEG) Phi[I3(z,p,q,B,B)]=best+(long long)(n-2*z)*(p-q); }
      }
      /* top level: centroid c, children sizes <= H, total n-1 */
      long long *T=malloc(sizeof(long long)*n*B*B); for(long long i=0;i<(long long)n*B*B;i++)T[i]=NEG; T[0]=0;
      for(int Z=1;Z<=n-1;Z++)for(int Pp=0;Pp<=k;Pp++)for(int Q=0;Q<=k;Q++){ long long best=NEG;
        for(int z2=1;z2<=Z&&z2<=H;z2++)for(int p2=0;p2<=Pp;p2++)for(int q2=0;q2<=Q;q2++){
          long long a=Phi[I3(z2,p2,q2,B,B)], b=T[I3(Z-z2,Pp-p2,Q-q2,B,B)];
          if(a>NEG&&b>NEG&&a+b>best)best=a+b; }
        T[I3(Z,Pp,Q,B,B)]=best; }
      long long best=NEG;
      for(int l=0;l<3;l++){ int pp=k-(l==1), qq=k-(l==2); long long v=T[I3(n-1,pp,qq,B,B)]; if(v>best)best=v; }
      long long Dp=0; for(int i=0;i<k;i++)Dp+=P[n-1-i]-P[i];
      if(best!=Dp){ okall=0; printf("n=%d k=%d DPmax=%lld path=%lld\n",n,k,best,Dp); }
      free(Phi);free(K);free(T);
    }
    printf("n=%d %s\n",n,okall?"max_T D_k = D_k(P_n) for all k":"MISMATCH"); fflush(stdout);
  }
  return 0; }
