// Walk of notes/coordinated-proof/two-parents.md. Input: a file "m D E", the coefficients of Phi_m, those of psi_m.
// Usage: two_parents_walk FILE 0 (classes of height <= 2) or FILE 1 u (per row: k, c_k, L_u(k), max|a|,|b| on the window).
// FILE can be written from base() in check_two_parents.py.
// scan classes u (1<=u<=m/2, gcd=1): height of walk W_u, early exit when >2.
// mode 0: print classes with height<=2. mode 1 u1: print per-row L and T for class u1
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int m,D,E,*c,*psi,*S,*ps,nS;
int gcd(int a,int b){while(b){int t=a%b;a=b;b=t;}return a;}
int main(int argc,char**argv){
  FILE*f=fopen(argv[1],"r"); int mode=atoi(argv[2]);
  fscanf(f,"%d %d %d",&m,&D,&E); c=malloc((D+1)*sizeof(int)); psi=malloc((E+1)*sizeof(int));
  for(int i=0;i<=D;i++)fscanf(f,"%d",&c[i]); for(int i=0;i<=E;i++)fscanf(f,"%d",&psi[i]);
  S=malloc((E+1)*sizeof(int)); ps=malloc((E+1)*sizeof(int)); nS=0;
  for(int i=0;i<=E;i++) if(psi[i]){S[nS]=i;ps[nS]=psi[i];nS++;}
  int *W=malloc(m*sizeof(int));
  int ulo=1,uhi=m/2;
  if(mode==1){ulo=uhi=atoi(argv[3]);}
  if(mode==0 && argc>4){ulo=atoi(argv[3]);uhi=atoi(argv[4]);}
  for(int u=ulo;u<=uhi;u++){
    if(gcd(u,m)!=1)continue;
    memset(W,0,m*sizeof(int)); int H=0;
    long base=0;
    for(int k=0;k<=D && H<=2;k++){
      int ck=c[k]; int L=0,T=0;
      int b0=(int)(((long)k*u)%m);
      for(int s=0;s<nS;s++){
        int x=b0+S[s]; if(x>=m)x-=m;
        int a=ps[s]*W[x]; int b=a-ck;
        if(ck) W[x]-=ck*ps[s];
        int ab=a+b; if(ab<0)ab=-ab; if(ab>L)L=ab;
        int aa=a<0?-a:a, bb=b<0?-b:b; if(aa>T)T=aa; if(bb>T)T=bb;
        if(bb>H)H=bb;
      }
      if(mode==1) printf("%d %d %d %d\n",k,ck,L,T);
    }
    if(mode==0 && H<=2) {printf("%d %d\n",u,H);fflush(stdout);}
  }
}
