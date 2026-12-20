// H = Phi_pqr(x^s) Phi_pq(x) / (1-x^pqr), up to N=phi(pqrs)+1. Report max|H|, max|D|, D(t)=H(t)-H(t-qr), A.
#include <stdio.h>
#include <stdlib.h>
typedef long long I;
static void mul1(I*a,long N,long k){for(long i=N-1;i>=k;i--)a[i]-=a[i-k];}
static void div1(I*a,long N,long k){for(long i=k;i<N;i++)a[i]+=a[i-k];}
int main(int c,char**v){long p=atol(v[1]),q=atol(v[2]),r=atol(v[3]),s=atol(v[4]);
 long N=(p-1)*(q-1)*(r-1)*(s-1)+1, m=p*q*r;
 // Phi_pqr coefficients
 long Nm=(p-1)*(q-1)*(r-1)+1; I*t=calloc(m+1,sizeof(I)); t[0]=1;
 mul1(t,Nm,p);mul1(t,Nm,q);mul1(t,Nm,r);div1(t,Nm,1);div1(t,Nm,p*q);div1(t,Nm,p*r);div1(t,Nm,q*r);
 I*h=calloc(N,sizeof(I)); for(long j=0;j<Nm && j*s<N;j++) h[j*s]=t[j];
 // times Phi_pq = (1-x)(1-x^pq)/((1-x^p)(1-x^q))
 mul1(h,N,1);mul1(h,N,p*q);div1(h,N,p);div1(h,N,q); div1(h,N,m);
 I H=0,Dm=0; for(long i=0;i<N;i++){I x=llabs(h[i]); if(x>H)H=x; I d=h[i]-(i>=q*r?h[i-q*r]:0); if(llabs(d)>Dm)Dm=llabs(d);}
 printf("%ld %ld %ld %ld  maxH=%lld  maxD=%lld  pq=%ld\n",p,q,r,s,H,Dm,p*q);
}
