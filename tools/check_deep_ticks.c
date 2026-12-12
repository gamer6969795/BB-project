// For each counter tick w -> w' (from the machine's B-visit words, step >= 17):
// a tick is DEEP if w' keeps none of w's killing tails (tails s with u++s never dangerous).
// Killing tails of w: every suffix whose reverse automaton run reaches the dead state (state 3).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int W[3][3]={{1,2,1},{2,0,2},{-1,0,2}},M[3][3]={{1,-1,-1},{-1,1,1},{0,-1,1}},N[3][3]={{1,0,0},{0,0,2},{0,2,0}};
int Dt[4][3]={{3,1,2},{3,2,1},{3,0,3},{3,3,3}};
int killdepth(const unsigned char*w,int n){int st=0;for(int q=n-1;q>=0;q--){st=Dt[st][w[q]];if(st==3)return n-q;}return -1;}
int main(int c,char**v){long long lim=atoll(v[1]);int show=atoi(v[2]);long long L=1<<23;unsigned char*t=calloc(L,1);long long o=L/2,p=0,lo=0,hi=0;int s=0;
 long long prevp=0,ticks=0,deep=0; unsigned char prev[4096]; int pn=-1; long long lastDeepStep=0;
 for(long long i=0;i<=lim;i++){
  if(i>=17 && p==1 && prevp==0 && s==1){
    int n=(int)hi; unsigned char cur[4096]; for(int k=0;k<n;k++) cur[k]=t[1+k+o];
    if(pn>0){ ticks++;
      int d=killdepth(prev,pn); // minimal killing tail of the previous word (any longer tail also kills)
      int kept = (d>0 && n>=d && memcmp(prev+pn-d,cur+n-d,d)==0);
      if(!kept){ deep++; if(deep<=show){ printf("deep tick %lld at step %lld: ",deep,i); for(int k=0;k<pn;k++)putchar('0'+prev[k]); printf("  ->  "); for(int k=0;k<n;k++)putchar('0'+cur[k]); printf("   (kill depth before %d, after %d)\n",d,killdepth(cur,n)); } lastDeepStep=i; }
    }
    memcpy(prev,cur,n); pn=n;
  }
  if(i==lim)break;
  int y=t[p+o]; prevp=p; t[p+o]=W[s][y]; p+=M[s][y]; s=N[s][y]; if(p<lo)lo=p; if(p>hi)hi=p;
 }
 printf("ticks %lld, deep ticks %lld (last at step %lld)\n",ticks,deep,lastDeepStep);
}
