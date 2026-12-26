// g++ -std=c++17 -O3 lines.cpp -o lines
// Everything is computed modulo primes s <= 2000, with 32-bit residues.
#include <algorithm>
#include <cassert>
#include <iostream>
#include <fstream>
#include <sstream>
#include <numeric>
#include <vector>
using namespace std;
using Poly = vector<int>; // low coefficient first
thread_local int s;
bool prime(int n) {
    if(n<2) return false;
    for(int i=2;i*i<=n;++i) if(n%i==0) return false;
    return true;
}
int mod(int a){a%=s;return a<0?a+s:a;}
int pw(int a,int b) {
    int t=1;
    for(a=mod(a);b;b>>=1,a=a*a%s) if(b&1)t=t*a%s;
    return t;
}
void trim(Poly& a){while(!a.empty() && a.back()==0)a.pop_back();}
Poly rempoly(Poly a,const Poly& b){
    assert(!b.empty());
    int inv=pw(b.back(),s-2);
    while(a.size()>=b.size()){
        int k=int(a.size()-b.size()), c=inv*a.back()%s;
        for(int i=0;i<(int)b.size();++i)a[k+i]=mod(a[k+i]-c*b[i]);
        trim(a);
    }
    return a;
}
Poly product(const Poly& a,const Poly& b,const Poly& f){
    if(a.empty()||b.empty())return {};
    Poly h(a.size()+b.size()-1);
    for(int i=0;i<(int)a.size();++i)
        for(int j=0;j<(int)b.size();++j) h[i+j]+=a[i]*b[j];
    for(int&u:h)u%=s;  // before reduction each entry is <= 113 * 2000^2
    trim(h);
    return rempoly(h,f);
}
// Remove a monic factor T^2+T+1, T, or T+1, known to divide over Z.
void divide(Poly& f,const Poly& g) {
    assert(f.size()>=g.size());
    Poly q(f.size()-g.size()+1);
    for(int i=int(q.size())-1;i>=0;--i){
        q[i]=f[i+g.size()-1];
        for(int j=0;j<(int)g.size();++j)f[i+j]=mod(f[i+j]-q[i]*g[j]);
    }
    trim(f);assert(f.empty());
    f=q;
}
bool excludes(int p,int a,int b,int c){
    // Homogeneous line a X+b Y+c Z=0, c positive and |a|<=|b|<=c.
    // F(T)=c^p(T^p+1)-(aT+b)^p.
    if(c==a && b!=a) return false; // never used (we order ties below)
    vector<int> f{1};
    for(int i=0;i<p;++i){
        f.push_back(0);
        for(int j=i+1;j>=0;--j) f[j]=mod(b*f[j]+(j?a*f[j-1]:0));
    }
    for(int& u:f)u=mod(-u);
    int cp=pw(c,p);f[p]=mod(f[p]+cp);f[0]=mod(f[0]+cp);
    if(a==c)f.pop_back(); // simple root at infinity
    if(!f.back())return false;
    if(b==c) divide(f,{0,1});
    if(a==b) divide(f,{1,1});
    if(a==b && b==c){
        divide(f,{1,1,1});
        if(p%3==1)divide(f,{1,1,1});
    }
    Poly h{1},z{0,1};
    for(int n=s*s;n;n>>=1){
        if(n&1)h=product(h,z,f);
        if(n>1) z=product(z,z,f);
    }
    if(h.size()<2)h.resize(2);
    h[1]=mod(h[1]-1);trim(h);
    while(!h.empty()){
        auto r=rempoly(f,h);f=h;h=r;
    }
    return f.size()==1;
}

int bound(int p){
    return p==17?110:p==19?65:p==23?32:p<41?16:p<61?8:p<83?4:2;
}
int main(){
    ofstream cert("witnesses.csv");
    cert<<"p,a,b,c,s\n";
    int total=0,fail=0,largest=0;
    for(int p=17;p<127;++p) if(prime(p)){
        int left=0, count=0, big=0;
        int M=bound(p);
        vector<ostringstream> out(M+1);
        #pragma omp parallel for schedule(dynamic) reduction(+:left,count) reduction(max:big)
        for(int c=1;c<=M;++c) for(int B=1;B<=c;++B)for(int A=1;A<=B;++A){
            if(gcd(gcd(A,B),c)>1) continue;
            for(int a:{-A,A})for(int b:{-B,B}){
                if(a==c && b!=a)continue;
                ++count;
                for(s=2;s<=2000;++s) if(prime(s)&&excludes(p,a,b,c))break;
                if(s>2000){
                    vector<ostringstream> out(M+1);
        #pragma omp critical
                    cout<<"pending "<<p<<" "<<a<<" "<<b<<" "<<c<<endl;
                    ++left;
                } else {
                    big=max(big,s);
                    out[c]<<p<<","<<a<<","<<b<<","<<c<<","<<s<<"\n";
                }
            }
        }
        for(int c=1;c<=M;++c)cert<<out[c].str();
        cout<<"p="<<p<<" M="<<M<<" lines="<<count<<" unresolved="<<left<<" max="<<big<<endl;
        total+=count;fail+=left;largest=max(largest,big);
    }
    cout<<"total="<<total<<" unresolved="<<fail<<" max witness="<<largest<<endl;
    cert.close();
    if(!cert) return 2;
    return fail ? 1 : 0;
}
