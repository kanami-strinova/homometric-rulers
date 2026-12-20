#include <cstdint>
#include <array>
#include <algorithm>
#include <bit>
#include <cassert>
#include <iostream>
#include <vector>
#include <fstream>
using namespace std;
using U = uint32_t;
using Graph = array<U,25>;
struct Label {uint16_t e, f, s;};
vector<Label> dp;
uint64_t countEdges=0;
U nextMask=0;
void walk(const Graph& g, U mask, int limit){
 assert(mask==nextMask++);
 if(mask){
  U me=65535,mf=65535,ms=65535;
  for(U bits=mask;bits;bits&=bits-1){
   U i=countr_zero(bits);
   U degree=popcount(g[i]&~mask);
   U work=(degree+1)*(degree+1);
   const Label& p=dp[mask^(1u<<i)];
   me=min(me,p.e+degree);
   mf=min(mf,p.f+work);
   ms=min(ms,p.s+17*degree+work);
   countEdges++;
  }
  assert(me<65535 && mf<65535 && ms<65535);
  dp[mask]={uint16_t(me),uint16_t(mf),uint16_t(ms)};
 }
 for(int x=0;x<limit;x++){
  Graph h=g;
  for(U m=g[x];m;m&=m-1) h[countr_zero(m)]|=g[x];
  walk(h,mask|(1u<<x),x);
 }
}
int main(){
 int n;
 while(cin>>n){
  assert(n>0&&n<=25);
  Graph g={};
  for(int i=0;i<n;i++){
   cin>>g[i];assert(g[i]<(1u<<n));
  }
  nextMask=0;countEdges=0;
  dp.assign(1u<<n,{0,0,0});
  walk(g,0,n);
  if(n==25 || n==18){
    int bits=n==25?19:18;
    int blocks=1<<(n-bits);
    ofstream out(n==25?"labels.bin":"short.bin",ios::binary);
    for(int i=0;i<3;i++){
      int top=0;
      for(auto p:dp)top=max(top,int(i==0?p.e:i==1?p.f:p.s));
      int width=bit_width(unsigned(top));cout<<top<<" "<<width<<endl;
      for(int z=0;z<blocks;z++)for(int b=0;b<width;b++){
       for(int j=z<<bits;j<((z+1)<<bits);j+=8){
        unsigned char u=0;
        for(int k=0;k<8;k++){
         auto p=dp[j+k];u|=(((i==0?p.e:i==1?p.f:p.s)>>b)&1)<<k;
        }
        out.put(char(u));
       }
      }
    }
    out.close(); assert(out.good());
  }
  auto c=dp.back();
  assert(countEdges==uint64_t(n)*(1u<<(n-1)));
  assert(nextMask==1u<<n);
  cout<<"n="<<n<<" subsets="<<nextMask<<" transitions="<<countEdges
      <<" edges="<<c.e<<" flops="<<c.f<<" score17="<<c.s<<endl;
 }
}