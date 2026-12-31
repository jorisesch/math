// Complete exact scan: every Phi_n, n = pqrst (odd primes p<q<r<s<t), XLO < n <= XHI.
// Proved cuts only:
//  (1) coefficients of Phi_{Mt} below t equal those of H = 1/Phi_M (M = pqrs); so t <= g, g = first index with |H_g| >= 2.
//      For s > D = phi(pqr): H(s*k + i) = a_pqr(i) * psi_pqr(k), so g = first big index of Phi_pqr, else s*kappa0.
//  (2) every surviving t is checked exactly by the block formula (elder_search kernels), class u = t mod M when t > M.
#define main es_main
#include "elder_search.cpp"
#undef main
#include <atomic>
static double XLO, XHI;
static vector<uint64_t> comp; static ll LIM;
static inline bool isP(ll n){ if(n<3||!(n&1)) return n==2; if(n<=LIM) return !((comp[n>>7]>>((n>>1)&63))&1); return is_prime(n);}
struct Item { ll p,q,r,s; };
struct Tri { ll p,q,r,m,D,E; ll ga, k0; };
static vector<int> seriesN(ll n, const vector<ll>& num, const vector<ll>& den){ return series(n,num,den); }
// Phi_m (0..D) and H_m (0..E) for m = pqr
static void triData(ll p,ll q,ll r, vector<int>& f, vector<int>& g){
  Base B; B.primes={p,q,r}; build(B); f=B.b; g.assign(B.h.begin(), B.h.begin()+ (B.M-B.d)+1);
}

// first index K with |[x^K] Phi_n| >= 2, searching K < Kmax by doubling; -1 if none below Kmax (n = M t, primes pr[0..3], t)
static ll direct_first_big(const ll* pr, ll t, ll Kmax){
  ll P5[5]={pr[0],pr[1],pr[2],pr[3],t}; ll n=pr[0]*pr[1]*pr[2]*pr[3]*t;
  vector<ll> num,den; for(int mask=0;mask<32;mask++){ ll dv=1;int bits=0; for(int k=0;k<5;k++) if(mask>>k&1){dv*=P5[k];bits++;} ll e=n/dv; ((bits%2==0)?num:den).push_back(e);} // Phi_n = prod (1-x^e)^{mu(n/e)}, mu(dv)=(-1)^bits
  for(ll K=1<<16; ; K*=4){ if(K>Kmax) K=Kmax; vector<int> a=series(K,num,den); for(ll k=0;k<=K;k++) if(a[k]>=2||a[k]<=-2) return k; if(K==Kmax) return -1; }
}
static atomic<ll> tG(0),tPre(0),tDir(0),tKer(0),tBuild(0); static inline ll nowus(){return chrono::duration_cast<chrono::microseconds>(chrono::steady_clock::now().time_since_epoch()).count();}
static atomic<ll> nSwap(0), nDirect(0), nChecks(0), nClasses(0), nBases(0), nSkipBig(0), nFlat(0);
static mutex mu;
static FILE* LOGF;
int main(int argc,char**argv){
  XLO=atof(argv[1]); XHI=atof(argv[2]); int threads=atoi(argv[3]); ll DENSEMAX=argc>4?atoll(argv[4]):40000000LL; ll SPARSEM=argc>5?atoll(argv[5]):40000;
  string tag=string(argv[1])+"_"+argv[2]; LOGF=fopen(("scan_"+tag+".log").c_str(),"a");
  LIM=(ll)(XHI/1155)+1000; comp.assign((LIM>>7)+2,0); comp[0]|=1;
  for(ll i=3;i*i<=LIM;i+=2) if(!((comp[i>>7]>>((i>>1)&63))&1)) for(ll j=i*i;j<=LIM;j+=2*i) comp[j>>7]|=1ULL<<((j>>1)&63);
  // triples
  vector<Tri> tris;
  for(ll p=3; p*(p+2)*(p+4)*(p+6)*(p+8) <= XHI*1.0; p+=2) if(isP(p))
   for(ll q=p+2; (double)p*q*q*q*q < XHI; q+=2) if(isP(q))
    for(ll r=q+2; (double)p*q*r*r*r < XHI; r+=2) if(isP(r)) tris.push_back({p,q,r,p*q*r,(p-1)*(q-1)*(r-1),0,-2,-2});
  fprintf(stderr,"triples %zu\n",tris.size());
  // per triple: ga, k0
  {
    atomic<size_t> ix(0); vector<thread> th;
    for(int T=0;T<threads;T++) th.emplace_back([&]{ for(;;){ size_t i=ix++; if(i>=tris.size()) break; Tri& t=tris[i];
      vector<int> f,g; triData(t.p,t.q,t.r,f,g); t.E=t.m-t.D; t.ga=-1; t.k0=-1;
      for(ll k=0;k<(ll)f.size();k++) if(abs(f[k])>=2){t.ga=k;break;}
      for(ll k=0;k<(ll)g.size();k++) if(abs(g[k])>=2){t.k0=k;break;} }});
    for(auto&x:th) x.join();
  }
  // items: bases with candidate t
  vector<Item> items; ll pairsTotal=0;
  for(auto& t: tris){
    for(ll s=t.r+2; (double)t.m*s*s < XHI; s+=2){ if(!isP(s)) continue; ll M=t.m*s; ll tmax=(ll)(XHI/M); ll tmin=max(s, (ll)(XLO/M));
      if(tmax<=tmin) continue;
      if(s> t.D){ if(t.ga>=0) continue; if(t.k0>=0) tmax=min(tmax, s*t.k0); }
      if(tmax<=tmin) continue;
      items.push_back({t.p,t.q,t.r,s});
    }
  }
  fprintf(stderr,"bases with range %zu\n",items.size());
  // heavy first: sort by M descending? keep order but shuffle for balance
  mt19937_64 rng(7); shuffle(items.begin(),items.end(),rng); if(getenv("SAMPLE")){ size_t k=atoll(getenv("SAMPLE")); vector<Item> it2; for(size_t i=0;i<items.size();i+=k) it2.push_back(items[i]); items.swap(it2);}
  map<ll,const Tri*> tm; for(auto&t:tris) tm[t.m]=&t;
  size_t START=getenv("START")?atoll(getenv("START")):0; vector<char> doneF(items.size(),0); atomic<size_t> ix(START); vector<thread> th; auto t0=chrono::steady_clock::now();
  for(int T=0;T<threads;T++) th.emplace_back([&]{ Work wk; vector<int> w; Triple tr; ll curm=0; vector<ll> tcand; vector<int> vrow;
    size_t prevI=(size_t)-1;
    for(;;){ if(prevI!=(size_t)-1) doneF[prevI]=1; size_t i=ix++; prevI=i; if(i>=items.size()) break; Item it=items[i]; const Tri& t=*tm[it.p*it.q*it.r]; if(getenv("TRACE")){ lock_guard<mutex> lk(mu); fprintf(LOGF,"START %zu %lld %lld %lld %lld\n",i,it.p,it.q,it.r,it.s); fflush(LOGF);}
      ll s=it.s, M=t.m*s; ll tmax=(ll)(XHI/M); ll tmin=max(s,(ll)(XLO/M));
      if(s>t.D && t.k0>=0) tmax=min(tmax,s*t.k0);
      bool useList=false; Base B; B.primes={t.p,t.q,t.r,s}; bool sparse = s>t.D && t.m<=SPARSEM;
      if(!sparse){
        { // compute g by H prefix only; build dense only if some t survives

          ll L=min(tmax, M-1); vector<ll> hNum,hDen; ll pr[4]={t.p,t.q,t.r,s};
          for(int mask=0;mask<16;mask++){ ll dv=1;int bits=0; for(int k=0;k<4;k++) if(mask>>k&1){dv*=pr[k];bits++;} ll e=M/dv; if(e<M) ((bits%2==0)?hDen:hNum).push_back(e);}
          ll T_a=nowus(); ll g=-1; for(ll Lc=min(L,(ll)4096);;Lc=min(L,Lc*4)){ vector<int> hh=series(Lc,hNum,hDen); for(ll k=0;k<=Lc;k++) if(abs(hh[k])>=2){g=k;break;} if(g>=0||Lc==L) break; } tG+=nowus()-T_a;
          ll T2 = g>=0? min(tmax,g):tmax; bool any=false; for(ll x=tmin+1;x<=T2;x++) if(isP(x)){any=true;break;}
          if(!any){ nBases++; continue; }
          // prefix kernel: blocks j <= J directly, c < t
          ll T_b=nowus(); const ll J=48; ll L2=min(M-1,(J+1)*T2+1); vector<int> h2=series(L2,hNum,hDen);
          vector<ll> phN,phD; for(int mask=0;mask<16;mask++){ ll dv=1;int bits=0; for(int k=0;k<4;k++) if(mask>>k&1){dv*=pr[k];bits++;} ll e=M/dv; ((bits%2==0)?phN:phD).push_back(e);}
          vector<int> bp=series(J,phN,phD); vector<pair<ll,int>> bnz; for(ll i=0;i<=J;i++) if(bp[i]) bnz.push_back({i,bp[i]});
          tcand.clear();
          for(ll x=tmin+1;x<=T2;x++){ if(!isP(x)) continue; if(x>M){ tcand.push_back(x); continue; } bool hit=false;
            bool full=(L2==M-1); vrow.resize(x);
            for(ll j=0;j<=J && !hit && (full || (j+1)*x-1<=L2);j++){ std::fill(vrow.begin(),vrow.end(),0);
              for(auto& bi:bnz){ if(bi.first>j) break; const int bv=bi.second; ll st=((j-bi.first)*x)%M; int* V=vrow.data(); const int* H=h2.data();
                ll n1=min(x, M-st); for(ll c=0;c<n1;c++) V[c]+=bv*H[st+c]; for(ll c=n1;c<x;c++) V[c]+=bv*H[c-n1]; }
              int bad=0; for(ll c=0;c<x;c++){ int v=vrow[c]; bad|=(v>=2)|(v<=-2);} if(bad) hit=true; }
            nChecks++; if(!hit) tcand.push_back(x); }
          tPre+=nowus()-T_b;
          if(tcand.empty()){ nBases++; continue; }
          { ll T_c=nowus(); vector<ll> rest; for(ll x:tcand){ if(x>M){ rest.push_back(x); continue; }
              if(x>t.D && t.m<=SPARSEM){ // swap roles: base pqr*t (sparse, t > D), outer prime s, window c < s
                if(curm!=t.m){ tr=Triple(); tr.m=t.m; tr.D=t.D; tr.E=t.E; triData(t.p,t.q,t.r,tr.f,tr.g); curm=t.m; }
                Base B2; B2.primes={t.p,t.q,t.r,x}; build_sparse(B2,tr); if((ll)wk.W.size()<B2.M) wk.W.assign(B2.M,0); if(wk.touch.capacity()<(1u<<22)) wk.touch.reserve(1<<22);
                ll jj = (B2.g>=0 && B2.g < s) ? 0 : first_block_sparse(B2, s % B2.M, s, wk); nSwap++;
                if(jj>=0) continue;
                { lock_guard<mutex> lk(mu); fprintf(LOGF,"SWAPFLAT?? %lld %lld %lld %lld t=%lld\n",t.p,t.q,t.r,s,x); fflush(LOGF); }
              }
              ll T_k=nowus(); ll K=direct_first_big(pr,x,1LL<<27); nDirect++; { ll dt=nowus()-T_k; if(dt>500000){ lock_guard<mutex> lk(mu); fprintf(LOGF,"DIRSLOW %lld %lld %lld %lld t=%lld K=%lld %.1fs\n",t.p,t.q,t.r,s,x,K,dt/1e6); fflush(LOGF);} } if(K<0){ lock_guard<mutex> lk(mu); fprintf(LOGF,"UNRESOLVED %lld %lld %lld %lld t=%lld\n",t.p,t.q,t.r,s,x); fflush(LOGF); nSkipBig++; } }
            tcand.swap(rest); tDir+=nowus()-T_c; }
          if(tcand.empty()){ nBases++; continue; }
          if(M>DENSEMAX){ nSkipBig++; lock_guard<mutex> lk(mu); fprintf(LOGF,"DEEPCLASS %lld %lld %lld %lld M=%lld t:",t.p,t.q,t.r,s,M); for(ll x:tcand) fprintf(LOGF," %lld",x); fprintf(LOGF,"\n"); fflush(LOGF); nBases++; continue;}
          useList=true;
        }
        { ll T_d=nowus(); build(B); w.assign(B.M,0); tBuild+=nowus()-T_d; }
      } else {
        if(curm!=t.m){ tr=Triple(); tr.m=t.m; tr.D=t.D; tr.E=t.E; triData(t.p,t.q,t.r,tr.f,tr.g); curm=t.m; }
        build_sparse(B,tr); if((ll)wk.W.size()<B.M){ wk.W.assign(B.M,0);} if(wk.touch.capacity()<(1u<<22)) wk.touch.reserve(1<<22);
      }
      if(B.g>=0) tmax=min(tmax,B.g);
      set<ll> doneU; ll nc=0; auto tb=chrono::steady_clock::now();
      if(!useList){ tcand.clear(); for(ll x=tmin+1;x<=tmax;x++) if(isP(x)) tcand.push_back(x); }
      ll T_e=nowus();
      for(ll x: tcand){ if(x>tmax) continue; ll size, u=x%M; if(x>M){ if(doneU.count(u)) continue; doneU.insert(u); size=M; nClasses++; } else size=x;
        ll j = sparse? first_block_sparse(B,u,size,wk) : first_block(B,u,size,w); nc++;
        if(j<0){ nFlat++; lock_guard<mutex> lk(mu); fprintf(LOGF,"FLAT?? %lld %lld %lld %lld t=%lld\n",t.p,t.q,t.r,s,x); fflush(LOGF); printf("\n#### CANDIDATE FLAT %lld %lld %lld %lld %lld\n",t.p,t.q,t.r,s,x); fflush(stdout);} }
      tKer+=nowus()-T_e;
      { double bs=chrono::duration<double>(chrono::steady_clock::now()-tb).count(); if(bs>5){ lock_guard<mutex> lk(mu); fprintf(LOGF,"SLOW %lld %lld %lld %lld M=%lld sparse=%d checks=%lld %.1fs\n",t.p,t.q,t.r,s,M,(int)sparse,nc,bs); fflush(LOGF);} }
      nChecks+=nc; ll nb=++nBases;
      if(nb%2000==0){ size_t lo=START; while(lo<items.size() && doneF[lo]) lo++; { lock_guard<mutex> lk(mu); fprintf(LOGF,"CKPT %zu\n",lo); fflush(LOGF);}  double sec=chrono::duration<double>(chrono::steady_clock::now()-t0).count(); fprintf(stderr,"tG=%.0f tPre=%.0f tDir=%.0f tBuild=%.0f tKer=%.0f direct=%lld %lld/%zu bases checks=%lld classes=%lld skipbig=%lld %.0fs\n",tG/1e6,tPre/1e6,tDir/1e6,tBuild/1e6,tKer/1e6,(ll)nDirect,nb,items.size(),(ll)nChecks,(ll)nClasses,(ll)nSkipBig,sec);}
    }});
  atomic<bool> fin(false); thread rep([&]{ while(!fin){ for(int k=0;k<60&&!fin;k++) this_thread::sleep_for(chrono::seconds(1)); size_t lo=START; while(lo<items.size() && doneF[lo]) lo++; double sec=chrono::duration<double>(chrono::steady_clock::now()-t0).count(); lock_guard<mutex> lk(mu); fprintf(LOGF,"CKPT %zu of %zu at %.0fs checks=%lld swap=%lld direct=%lld\n",lo,items.size(),sec,(ll)nChecks,(ll)nSwap,(ll)nDirect); fflush(LOGF);} });
  for(auto&x:th) x.join(); fin=true; rep.join();
  double sec=chrono::duration<double>(chrono::steady_clock::now()-t0).count();
  fprintf(LOGF,"DONE direct=%lld XLO=%g XHI=%g bases=%lld checks=%lld classes=%lld skipbig=%lld flat=%lld sec=%.0f\n",(ll)nDirect,XLO,XHI,(ll)nBases,(ll)nChecks,(ll)nClasses,(ll)nSkipBig,(ll)nFlat,sec);
  fprintf(stderr,"TIMERS swap=%lld tG=%.0f tPre=%.0f tDir=%.0f tBuild=%.0f tKer=%.0f\n",(ll)nSwap,tG/1e6,tPre/1e6,tDir/1e6,tBuild/1e6,tKer/1e6);
  printf("DONE direct=%lld XLO=%g XHI=%g bases=%lld checks=%lld classes=%lld skipbig=%lld flat=%lld sec=%.0f\n",(ll)nDirect,XLO,XHI,(ll)nBases,(ll)nChecks,(ll)nClasses,(ll)nSkipBig,(ll)nFlat,sec);
}
