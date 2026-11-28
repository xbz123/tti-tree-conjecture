// (Z): C(z,0)<=0 and S(z,0)<=0 for 1<=z<=h, all k<=n/2, real multipliers. y_i=i(c+i), c=n-2z-1.
#include <stdio.h>
#include <stdlib.h>
typedef long long ll;
static void mult(int n,int k,ll*a,ll*b){int h=n/2,j; if(n%2==0){j=(k+1)/2-1;*a=(ll)j*(j+1);*b=(ll)(h-j)*(h-j-1);}
 else if(k%2==1){j=(k-1)/2;*a=(ll)j*(j+1);*b=(ll)(h-j)*(h-j);} else {j=k/2;*a=(ll)j*j;*b=(ll)(h+1-j)*(h-j);}}
static ll g(ll x,ll a,ll b){return (x>b?x-b:0)-(x<a?x:a);}
// sum_{i=1}^m y_i with y_i=i(c+i)
static ll Fs(ll c,ll m){return c*m*(m+1)/2+m*(m+1)*(2*m+1)/6;}
int main(int argc,char**v){int N=atoi(v[1]);long fC=0,fS=0,tot=0;
 for(int n=4;n<=N;n++){int h=n/2;
  for(int k=1;2*k<=n;k++){ll a,b;mult(n,k,&a,&b);
   for(int z=1;z<=h;z++){ll c=n-2*z-1; tot++;
     // p=#{y<=a}, q=#{y<=b} via binary search (y increasing since c>=-1 and i>=1: y_1=c+1>=0, increments c+2i+1>0)
     ll lo=0,hi=z; while(lo<hi){ll m=(lo+hi+1)/2; if(m*(c+m)<=a)lo=m; else hi=m-1;} ll p=lo;
     lo=0;hi=z; while(lo<hi){ll m=(lo+hi+1)/2; if(m*(c+m)<=b)lo=m; else hi=m-1;} ll q=lo;
     ll Cv=(Fs(c,z)-Fs(c,q))-b*(z-q) - (Fs(c,p)+a*(z-p));
     if(Cv>0){fC++; if(fC<5)printf("C fail n=%d k=%d z=%d C=%lld\n",n,k,z,Cv);}
     ll m=n-2*z, M=2*n-2*z-2; ll Sv=g(m,a,b)+(ll)(z-1)*g(M,a,b);
     if(Sv>0){fS++; if(fS<5)printf("S fail n=%d k=%d z=%d S=%lld\n",n,k,z,Sv);}
   }}
  if(n%250==0){printf("n<=%d: checks=%ld Cfail=%ld Sfail=%ld\n",n,tot,fC,fS);fflush(stdout);}}
 printf("done n<=%d checks=%ld Cfail=%ld Sfail=%ld\n",N,tot,fC,fS);}
