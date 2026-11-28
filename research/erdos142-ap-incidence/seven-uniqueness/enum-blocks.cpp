// Enumerate all maximum blocks against the supplied exact smaller-window caps.
// The prefix pruning is the method of connoranderson's seven-term enumeration.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
using Mask=__uint128_t;
int k,n,target; array<int,128> cap{},prefix{};
array<vector<int>,128> widths;
array<vector<Mask>,128> endings;
uint64_t visited=0,found=0;
void search(int i,Mask sel){
 ++visited;
 if(i==n){
  if(prefix[i]==target){
   ++found;
   cout<<uint64_t(sel>>64)<<" "<<uint64_t(sel)<<"\n";
  }
  return;
 }
 int pos=i+1;
 bool accepts=prefix[i]<target;
 for(int w:widths[pos]){
  if(prefix[i]+1-prefix[pos-w]>cap[w]){accepts=false;break;}
 }
 if(accepts) for(auto edge:endings[pos])if((sel&edge)==edge){accepts=false;break;}
 if(accepts){
  prefix[pos]=prefix[i]+1;search(pos,sel|(Mask(1)<<i));
 }
 if(prefix[i]+cap[n-pos]>=target){
  prefix[pos]=prefix[i];search(pos,sel);
 }
}
int main(int argc,char**argv){
 k=stoi(argv[1]);n=stoi(argv[2]);target=stoi(argv[3]);
 if(n>125 || n<1)return 1;
 for(int j=1;j<=n;j++)cap[j]=j;
 ifstream in(argv[4]);string line;
 while(getline(in,line)){istringstream s(line);int j,m;if(s>>j>>m&&j<=n&&j>=0)cap[j]=m;}
 for(int j=1;j<=n;j++){
  for(int w=k;w<=j;w++)if(w==j || cap[w+1]>cap[w])widths[j].push_back(w);
  for(int d=1;(k-1)*d<j;d++){
   Mask mask=0;for(int u=1;u<k;u++)mask|=Mask(1)<<(j-1-u*d);
   endings[j].push_back(mask);
  }
 }
 search(0,0);
 cerr<<"n "<<n<<" target "<<target<<" visited "<<visited<<" solutions "<<found<<"\n";
}
