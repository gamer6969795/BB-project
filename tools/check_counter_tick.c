// OpenBeaver: checks MachineFollowsTick (WC-111): every B-visit word from step 17 is the tick of the previous one.
// Build: gcc -O3 -o check_counter_tick tools/check_counter_tick.c   Run: ./check_counter_tick 3000000000
// Check: successive B-entry words of the real machine (from step 17) satisfy w' = cStep(bVisit(w)),
// where bVisit runs the machine alone on w (wall on the left, blanks on the right) until it leaves to cell 0.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int W[3][3]={{1,2,1},{2,0,2},{-1,0,2}},M[3][3]={{1,-1,-1},{-1,1,1},{0,-1,1}},N[3][3]={{1,0,0},{0,0,2},{0,2,0}};
// isolated B-visit: w[0..n-1] = cells 1..n; returns new length, writes into out; -1 if it halts, -2 if fuel ends
int bvisit(const unsigned char*w,int n,unsigned char*out){
  unsigned char t[4096]; memset(t,0,sizeof t); memcpy(t+1,w,n); int len=n; int p=1,s=1; long long fuel=100000000;
  while(fuel--){ if(p==0){ memcpy(out,t+1,len); return len; }
    int y=t[p]; if(W[s][y]<0) return -1; t[p]=W[s][y]; p+=M[s][y]; s=N[s][y]; if(p>len) len=p; if(p>4000) return -2; }
  return -2; }
int cstep(unsigned char*w,int n){ if(n<2||w[0]!=2||w[1]==0) return 0; w[0]=1; w[1]=(w[1]==1)?2:1; return 1; }
int main(int c,char**v){long long lim=atoll(v[1]);long long L=1<<23;unsigned char*t=calloc(L,1);long long o=L/2,p=0,lo=0,hi=0;int s=0;
 long long prevp=0, nB=0, checked=0, bad=0; unsigned char prev[4096], pred[4096], cur[4096]; int prevn=-1, predn=-1;
 for(long long i=0;i<=lim;i++){
  if(i>=1 && p==1 && prevp==0 && s==1){ nB++;
    int n=(int)hi; for(int k=0;k<n;k++) cur[k]=t[1+k+o];
    if(i==17){ if(!(n==3&&cur[0]==1&&cur[1]==2&&cur[2]==2)) printf("start word is not 122!\n"); }
    if(i>17 && predn>=0){ checked++; if(predn!=n || memcmp(pred,cur,n)){ bad++; if(bad<5) printf("mismatch at step %lld\n",i);} }
    if(i>=17){ unsigned char tmp[4096]; int m=bvisit(cur,n,tmp); if(m<0){ printf("isolated visit %s at step %lld\n",m==-1?"HALTS":"no exit",i); predn=-1; }
      else { if(!cstep(tmp,m)){ printf("C-step shape fails after step %lld\n",i); } memcpy(pred,tmp,m); predn=m; } }
  }
  if(i==lim)break;
  int y=t[p+o]; prevp=p; t[p+o]=W[s][y]; p+=M[s][y]; s=N[s][y]; if(p<lo)lo=p; if(p>hi)hi=p;
 }
 printf("B-visits %lld; ticks checked %lld; mismatches %lld\n",nB,checked,bad);
}
