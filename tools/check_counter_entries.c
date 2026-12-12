// OpenBeaver: checks for the counter targets (WC-107, WC-108, WC-109).
// Build: gcc -O3 -o check_counter_entries tools/check_counter_entries.c   Run: ./check_counter_entries 3000000000
// Exact tests (Lean model, cell numbers from the start cell) of the WC-095 pieces, every step.
#include <stdio.h>
#include <stdlib.h>
int W[3][3]={{1,2,1},{2,0,2},{-1,0,2}},M[3][3]={{1,-1,-1},{-1,1,1},{0,-1,1}},N[3][3]={{1,0,0},{0,0,2},{0,2,0}};
int Dt[4][3]={{3,1,2},{3,2,1},{3,0,3},{3,3,3}};
int main(int c,char**v){long long lim=atoll(v[1]);long long L=1<<23;unsigned char*t=calloc(L,1);long long o=L/2,p=0,lo=0,hi=0;int s=0;
 long long prevp=0; long long w2bad=0,w3bad=0,w5bad=0,w5lastbad=-1,nBent=0,nCent=0,entA=0,bOutside=0;
 for(long long i=0;i<=lim;i++){
  // At i: state s, head p, previous head prevp (for i>=1)
  if(i>=1 && p==1 && prevp==0){
    if(s==1){ nBent++;
      int st=0, zf=1; for(long long q=1;q<=hi;q++){ int y=t[q+o]; if(y==0) zf=0; st=Dt[st][y]; }
      if(i>=2 && !zf) w2bad++;
      if(st==2) w3bad++;
    } else if(s==2){ nCent++;
      int ok = (t[1+o]==2) && hi>=2 && t[2+o]!=0;
      if(!ok){ w5bad++; w5lastbad=i; }
    } else entA++;
  }
  if(s==1 && p>=1){ /* B inside region: fine */ }
  if(i==lim)break;
  int y=t[p+o]; prevp=p; t[p+o]=W[s][y]; p+=M[s][y]; s=N[s][y]; if(p<lo)lo=p; if(p>hi)hi=p;
 }
 printf("entries: B %lld, C %lld, A %lld\n",nBent,nCent,entA);
 printf("EntryWordsZeroFree violations (n>=2): %lld\nOrbitAvoidsDanger violations: %lld\nC-entry shape violations: %lld (last at step %lld)\n",w2bad,w3bad,w5bad,w5lastbad);
}
