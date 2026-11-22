// reads fast4 pairdump output, re-checks each PAIR with the literal definitions (P=17)
#define main literal_main
#include "literal.cpp"
#undef main
int main(int argc,char**argv){
  for(int i=0;i<P;i++) idv[i]=i;
  ifstream f(argv[1]); string tag; long nrow=0,badrow=0,np=0,bad=0,cc[2]={0,0},n5=0;
  while(f>>tag){
    if(tag=="NET"){ for(int i=0;i<P;i++) f>>th[i]; }
    else if(tag=="PAIR"){ int stg,c1,c2; f>>stg>>c1>>c2; V g,h; g[0]=h[0]=0; int u1,u2,v1,v2;
      for(int t=1;t<P;t++) f>>g[t]; f>>u1>>u2; for(int t=1;t<P;t++) f>>h[t]; f>>v1>>v2;
      int a,b; bool r1=IsRow(g,a,b)&&a==u1&&b==u2, r2=IsRow(h,a,b)&&a==v1&&b==v2; nrow+=2; if(!r1) badrow++; if(!r2) badrow++;
      bool L=Compat(g,h,u1,u2,v1,v2); np++; if(L!=(bool)c1) bad++; if(c1!=c2) bad+=1000; cc[L]++; if(stg==5) n5++; }
    else { string rest; getline(f,rest); } }
  printf("rows checked %ld (not IsRow: %ld); pairs %ld, literal-compat %ld, mismatches with C++ %ld, stage5 %ld\n",nrow,badrow,np,cc[1],bad,n5); }
