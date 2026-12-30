// Mathematical replay of positive-denominator floor(z/d+1/2).
#include <stdint.h>
#include <limits.h>
typedef int64_t I;
typedef __int128 W;
_Static_assert((-3 >> 1)==-2,"requires arithmetic shift");
static inline W prod(I x, I y) { return ((W)x*y+((W)1<<41)) >> 42; }
static inline int store(I *z,W u){if (u>INT64_MAX || u<=INT64_MIN) return 1; *z=(I)u;return 0;}
int dot(int m,int n,int k,const I *x,const I *bt,I *y) {
 if(k<=0 || k>2048)return 1;
 for(int i=0;i<m;i++)for(int j=0;j<n;j++){
   const I *p=x+i*k,*q=bt+j*k; W a=0;
   for(int t=0;t<k;t++) a+=prod(p[t],q[t]);
   if(store(y+i*n+j,a))return 2;
 }
 return 0;
}
int point(int n,const I *x,const I *y,I *z){
 for(int i=0;i<n;i++)if(store(z+i,prod(x[i],y[i])))return 1;
 return 0;
}
int reduceRows(int rows,int k,const I *x,I *y) {
 if(k<=0||k>2048)return 1;
 for(int i=0;i<rows;i++){
  W u=0; for(int j=0;j<k;j++)u+=x[i*k+j];
  if(store(y+i,u))return 1;
 }
 return 0;
}
// Uniform knot heights with tails explicit, or flattened dyadic bands.
// Evaluate the active affine interval exactly (Synth18.segment).
int line(int n,int mode,const I *x,const I *z,int len,I *out){
 const I S=(I)1<<42;
 for(int i=0;i<n;i++){
  I a=x[i],r;int shift,j;
  if(mode<=2){
    I b=(mode==1?16:32)*S;
    if(mode==0 && a>0)return 1;
    if(a< -b){out[i]=0;continue;}
    if(a>= (mode==0 ? 0:b)){out[i]= mode==1?a:S; continue;}
    shift=30; // grid distance 2^-12
    j=(int)((a+b)>>shift);r=(a+b)&(((I)1<<shift)-1);
  }else{
    int first=mode==3?2:42;
    if(a<((I)1<<first) || a>=((I)1<<62))return 2;
    int e=63-__builtin_clzll((unsigned long long)a);
    shift=e>12?e-12:0;
    I v=a-((I)1<<e);
    j=(e-first)*4097+(int)(v>>shift);
    r=v&(((I)1<<shift)-1);
  }
  if(j<0 || j+1>=len)return 3;
  W diff=(W)z[j+1]-z[j];
  W inc=(r*diff+((((W)1)<<shift)/2))>>shift;
  if(store(out+i,z[j]+inc)) return 4;
 }
 return 0;
}
