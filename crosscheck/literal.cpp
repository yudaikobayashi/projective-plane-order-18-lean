// Literal transcription of Plane18/Reduction.lean (Orth0, R1, RInj, R4, IsRow, Compat, Star) for small P.
// usage: literal netsfile outfile   (per net: id cand edges surv ; plus row dumps DUMPDIR/net<id>_<c>)
#include <bits/stdc++.h>
using namespace std;
#ifndef P
#define P 7
#endif
typedef array<int,P> V;
static int md(int v){ v%=P; return v<0?v+P:v; }
V th;
bool R1(const V&g){ for(int d=1;d<P;d++){ int c=0; for(int x=1;x<P;x++) if(md(x-d)!=0 && g[x]==g[md(x-d)]) c++; if(c!=1) return false; } return true; }
// RInj phi g u : returns true and sets u
bool RInj(const V&phi,const V&g,int&u){
  int seen[P]; for(int i=0;i<P;i++) seen[i]=0;
  for(int x=1;x<P;x++){ int z=md(x-phi[g[x]]); if(seen[z]) return false; seen[z]=1; }
  int miss=-1,cnt=0; for(int z=0;z<P;z++) if(!seen[z]){ miss=z; cnt++; }
  if(cnt!=1) return false; u=miss; return true; }
bool R4(const V&g){
  for(int a=0;a<P;a++) for(int b=0;b<P;b++){ if(a==b) continue;
    for(int x=1;x<P;x++) for(int y=1;y<P;y++) if(g[x]==a&&g[y]==b){ if(md(y-x)==md(b-a)||md(y-x)==md(th[b]-th[a])) return false; }
    for(int x=1;x<P;x++) for(int y=1;y<P;y++) if(g[x]==a&&g[y]==b)
     for(int x2=1;x2<P;x2++) for(int y2=1;y2<P;y2++) if(g[x2]==a&&g[y2]==b&&md(y-x)==md(y2-x2)){ if(!(x==x2&&y==y2)) return false; } }
  return true; }
V idv;
bool IsRow(const V&g,int&u1,int&u2){ return g[0]==0&&R1(g)&&RInj(idv,g,u1)&&RInj(th,g,u2)&&R4(g); }
bool Compat(const V&g,const V&h,int u1,int u2,int v1,int v2){
  int d1=md(u1-v1),d2=md(u2-v2);
  if(!(d1!=0&&d2!=0&&d1!=d2)) return false;
  for(int y=1;y<P;y++) for(int y2=1;y2<P;y2++) if(g[y]==h[y2]){ int d=md(y-y2); if(d==0||d==d1||d==d2) return false; }
  for(int X=1;X<P;X++){ if(X==d1||X==d2) continue; int c=0; for(int y=1;y<P;y++) for(int y2=1;y2<P;y2++) if(g[y]==h[y2]&&md(y-y2)==X) c++; if(c!=1) return false; }
  for(int a=0;a<P;a++) for(int b=0;b<P;b++){ if(a==b) continue;
    for(int x=1;x<P;x++) if(g[x]==a) for(int y=1;y<P;y++) if(g[y]==b)
      for(int x2=1;x2<P;x2++) if(h[x2]==a) for(int y2=1;y2<P;y2++) if(h[y2]==b) if(md(y-x)==md(y2-x2)) return false; }
  return true; }
struct Row{ V g; int u1,u2; };
int main(int argc,char**argv){
  for(int i=0;i<P;i++) idv[i]=i;
  ifstream f(argv[1]); ofstream o(argv[2]); string dd=argc>3?argv[3]:"";
  int id=0; V a;
  while(true){ bool ok=true; for(int i=0;i<P;i++) if(!(f>>a[i])) ok=false; if(!ok) break; th=a;
    // Orth0 check
    { int s1[P]={0},s2[P]={0}; bool ok2=th[0]==0; for(int x=0;x<P;x++){ s1[th[x]]=1; s2[md(th[x]-x)]=1; } for(int i=0;i<P;i++) if(!s1[i]||!s2[i]) ok2=false; if(!ok2){ o<<id<<" NOT_ORTH0\n"; id++; continue; } }
    vector<vector<Row>> rows(P);
    V g; g[0]=0; long total=1; for(int i=1;i<P;i++) total*=P;
    for(long code=0;code<total;code++){ long c=code; for(int x=1;x<P;x++){ g[x]=c%P; c/=P; }
      int u1,u2; if(IsRow(g,u1,u2)) rows[g[1]].push_back({g,u1,u2}); }
    long edges=0; set<int> surv_set; long cand=rows[0].size();
    vector<vector<char>> has(rows[0].size(),vector<char>(P,0));
    for(int c=1;c<P;c++) for(size_t i=0;i<rows[0].size();i++) for(auto&s:rows[c]) if(Compat(rows[0][i].g,s.g,rows[0][i].u1,rows[0][i].u2,s.u1,s.u2)){ edges++; has[i][c]=1; }
    long surv=0; for(size_t i=0;i<rows[0].size();i++){ bool all=true; for(int c=1;c<P;c++) if(!has[i][c]) all=false; if(all) surv++; }
    bool star=(surv==0);
    o<<id<<" cand "<<cand<<" edges "<<edges<<" surv "<<surv<<" star "<<star<<"\n";
    if(dd.size()){ for(int c=0;c<P;c++){ vector<string> v; for(auto&r:rows[c]){ string s; for(int t=1;t<P;t++) s+=char('A'+r.g[t]); s+=' '+to_string(r.u1)+' '+to_string(r.u2); v.push_back(s);} sort(v.begin(),v.end()); ofstream d(dd+"/net"+to_string(id)+"_1_"+to_string(c)); for(auto&s:v) d<<s<<"\n"; } }
    id++; }
}
