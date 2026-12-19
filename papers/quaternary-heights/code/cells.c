// Two-prime cell scan for sup_{r,s,n} |a_{pqrs}(n)| with p<q fixed.
// a(n) = sum_{e} f_e * T[rr][ss][A_e][B_e][Y_e],  T = sum_{k=0}^{Y} g((A - ss k) mod P) * H_k(B),
// H_k(B) = sum_{t<=k} f_t g((B + rr(k-t)) mod P).
// B_e = B0 - e*sb + rr*w_e (mod P), A_e = rr^{-1}(nn - e - ss*B_e) (mod P), Y_e = Z + v_e - w_e,
// w_e = -floor(x0 - e*sigma), v_e = floor(zeta + e*sigma), sigma in an open Farey cell of order D=deg f,
// x0, zeta in [0,1) half-open cells. Residues rr, ss units mod P; sb, B0, nn arbitrary mod P.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef long long ll;
int P,D,KM; int f[512], g[512];
static int gcdi(int a,int b){while(b){int t=a%b;a=b;b=t;}return a;}
static int md(ll a,int m){a%=m; if(a<0)a+=m; return a;}
typedef struct { signed char w[64]; signed char v[64]; } Pair;
int cmpll(const void*a,const void*b){ll x=*(ll*)a,y=*(ll*)b;return x<y?-1:x>y;}
int main(int argc,char**argv){
  int p=atoi(argv[1]),q=atoi(argv[2]); P=p*q; D=(p-1)*(q-1);
  // f = Phi_pq via series (1-x)(1-x^pq)/((1-x^p)(1-x^q)) up to degree P
  ll a[1024]={0}; a[0]=1; int N=P+1;
  for(int i=N-1;i>=1;i--) a[i]-=a[i-1]; for(int i=N-1;i>=P;i--) a[i]-=a[i-P];
  for(int i=p;i<N;i++) a[i]+=a[i-p]; for(int i=q;i<N;i++) a[i]+=a[i-q];
  for(int i=0;i<P;i++) f[i]=a[i];
  memset(g,0,sizeof g); for(int i=0;i<p;i++){ g[i]+=1; g[i+q]-=1; }
  KM=D+P+4;
  // units
  int U[512],nu=0; for(int i=1;i<P;i++) if(gcdi(i,P)==1) U[nu++]=i;
  // --- enumerate distinct (w,v) sequence pairs (for e=0..D) over Farey cells of order D
  // Farey F_D fractions in [0,1]
  int fn=0; static int fa[200000],fb[200000]; { int a0=0,b0=1,c0=1,d0=D; fa[fn]=0;fb[fn]=1;fn++; while(c0<=D){ int k=(D+b0)/d0; int e0=k*c0-a0, f0=k*d0-b0; a0=c0;b0=d0;c0=e0;d0=f0; fa[fn]=a0;fb[fn]=b0;fn++; if(a0==1&&b0==1)break; } }
  int cap=1<<20; Pair *pairs=malloc(sizeof(Pair)*cap); int np=0;
  for(int c=0;c+1<fn;c++){
    // sigma = (fa/fb + fa'/fb')/2 = num/den
    ll den=2LL*fb[c]*fb[c+1], num=(ll)fa[c]*fb[c+1]+(ll)fa[c+1]*fb[c];
    // fractional parts of e*sigma, scaled by den: m_e = (e*num) mod den
    ll fr[64]; for(int e=0;e<=D;e++) fr[e]=((ll)e*num)%den;
    // x0 cells: boundaries at fr[e] (x0 - e*sigma integer when x0 = frac(e sigma)); points 2*den scale
    ll bx[70]; int nb=0; for(int e=0;e<=D;e++) bx[nb++]=fr[e]; bx[nb++]=den; qsort(bx,nb,sizeof(ll),cmpll);
    // zeta cells: boundaries at (den - fr[e]) mod den
    ll bz[70]; int nz=0; for(int e=0;e<=D;e++) bz[nz++]=(den-fr[e])%den; bz[nz++]=den; qsort(bz,nz,sizeof(ll),cmpll);
    for(int i=0;i+1<nb;i++){ if(bx[i]==bx[i+1]) continue; ll X2=bx[i]+bx[i+1]; // x0 = X2/(2 den)
      for(int j=0;j+1<nz;j++){ if(bz[j]==bz[j+1]) continue; ll Z2=bz[j]+bz[j+1];
        Pair pr; for(int e=0;e<=D;e++){ ll t=X2-2*(ll)e*num; // floor(t/(2den))
            ll fl = t>=0 ? t/(2*den) : -((-t+2*den-1)/(2*den)); pr.w[e]=(signed char)(-fl);
            ll u=Z2+2*(ll)e*num; pr.v[e]=(signed char)(u/(2*den)); }
        // dedupe linear (small counts)
        int dup=0; for(int k=0;k<np;k++) if(!memcmp(&pairs[k],&pr,sizeof(Pair))){dup=1;break;}
        if(!dup){ if(np==cap){cap*=2;pairs=realloc(pairs,sizeof(Pair)*cap);} pairs[np++]=pr; }
      } } }
  fprintf(stderr,"P=%d D=%d farey=%d distinct (w,v) pairs=%d\n",P,D,fn,np);
  // T table: T[ri][si][A][B][Y] for Y in [0,KM)
  int nr=nu; ll *T=malloc(sizeof(ll)*nr*nr*P*P*KM);
  #define TI(ri,si,A,B,Y) T[((((ll)(ri)*nr+(si))*P+(A))*P+(B))*KM+(Y)]
  for(int ri=0;ri<nr;ri++) for(int si=0;si<nr;si++){ int rr=U[ri],ss=U[si];
    for(int A=0;A<P;A++) for(int B=0;B<P;B++){ ll acc=0; for(int k=0;k<KM;k++){ ll H=0; for(int t=0;t<=k&&t<P;t++) H+=f[t]*g[md(B+(ll)rr*(k-t),P)];
        acc+=g[md(A-(ll)ss*k,P)]*H; TI(ri,si,A,B,k)=acc; } } }
  int inv[512]; for(int i=0;i<P;i++){inv[i]=0; for(int j=0;j<P;j++) if(i*j%P==1) inv[i]=j;}
  ll best=0; int bestinfo[8]={0}; ll perR[512]={0};
  #pragma omp parallel
  { ll lbest=0; int linfo[8]; ll lperR[512]={0};
  #pragma omp for schedule(dynamic,1)
  for(int pi=0;pi<np;pi++){ Pair *pr=&pairs[pi];
    for(int ri=0;ri<nr;ri++) for(int si=0;si<nr;si++){ int rr=U[ri],ss=U[si],ir=inv[rr];
      for(int sb=0;sb<P;sb++) for(int B0=0;B0<P;B0++){
        int Be[64]; for(int e=0;e<=D;e++) Be[e]=md(B0-(ll)e*sb+(ll)rr*pr->w[e],P);
        for(int nn=0;nn<P;nn++){ int Ae[64]; for(int e=0;e<=D;e++) Ae[e]=md((ll)ir*(nn-e-(ll)ss*Be[e]),P);
          for(int Z=-D-2; Z< KM; Z++){ ll tot=0; int any=0;
            for(int e=0;e<=D;e++){ if(!f[e]) continue; int Y=Z+pr->v[e]-pr->w[e]; if(Y<0) continue; if(Y>=KM) Y=KM-1; any=1;
              tot+=f[e]*TI(ri,si,Ae[e],Be[e],Y); }
            ll at=tot<0?-tot:tot; if(at>lperR[rr]) lperR[rr]=at; if(at>lbest){ lbest=at; linfo[0]=pi;linfo[1]=rr;linfo[2]=ss;linfo[3]=sb;linfo[4]=B0;linfo[5]=nn;linfo[6]=Z; linfo[7]=(int)tot; }
          } } } } }
  #pragma omp critical
  { if(lbest>best){best=lbest; memcpy(bestinfo,linfo,sizeof linfo);} for(int i=0;i<P;i++) if(lperR[i]>perR[i]) perR[i]=lperR[i]; }
  }
  for(int i=0;i<P;i++) if(perR[i]) printf("r = %d mod %d: sup %lld\n",i,P,perR[i]);
  printf("p=%d q=%d cell-scan sup |a| = %lld  (pair %d r=%d s=%d sbar=%d B0=%d n=%d Z=%d val=%d)\n",p,q,best,bestinfo[0],bestinfo[1],bestinfo[2],bestinfo[3],bestinfo[4],bestinfo[5],bestinfo[6],bestinfo[7]);
}
