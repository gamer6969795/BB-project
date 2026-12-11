// Checks the Lean targets CRunsShort, NoInteriorZero, HaltOnlyAtRightEnd, BLeftIsOne (now
// the lemma bLeftIsOne),
// OnlyAAtLeftEnd, LeftEndNeverTwo, CReadsOneContext, WidthLowerBound, WidthUpperBound,
// RightEndLogUpper, RightEndLogLower, CNeverAtLeftEnd, BTwoRightNotZero and
// NeverBTwoAtRightEnd at every step, and LeftRegionAlternates at every
// step up to 3*10^6 and every 997th step after (it costs a scan of the tape),
// using the same tape model as lean/WilyCoyote/Machine.lean (lists hold every visited cell).
// Build: gcc -O3 -o check_targets tools/check_targets.c   Run: ./check_targets 3000000000
#include <stdio.h>
#include <stdlib.h>
int W[3][3]={{1,2,1},{2,0,2},{-1,0,2}},M[3][3]={{1,-1,-1},{-1,1,1},{0,-1,1}},N[3][3]={{1,0,0},{0,0,2},{0,2,0}};
int main(int c,char**v){long long lim=atoll(v[1]);long long L=1<<22;unsigned char*t=calloc(L,1);long long o=L/2,p=0,lo=0,hi=0;int s=0;
 long long zc=0; long long zpos=0; // track zeros in visited region excluding... recount cheaply: maintain count of zeros in [lo,hi]
 long long zeros=1; // start: cell 0 is visited and holds 0
 long long bad1=0,bad2=0,bad3=0,maxz=0,dmin=0,dmax=0,far=0,bad4=0,bad5=0,bad6=0,bad7=0,bad8=0,bad9=0,bad10=0,bad11=0,bad12=0,bad13=0,bad14=0,bad15=0; int lg=0;
 for(long long i=0;i<=lim;i++){
  int y=t[p+o];
  int left = (p-1>=lo)? t[p-1+o] : 0;
  // T1 CRunsShort: state C reading 1 -> left neighbour is 2
  if(s==2&&y==1&&left!=2) bad1++;
  // T4 BLeftIsOne: state B -> leftSym = 1
  if(s==1 && left!=1) bad4++;
  // T5 OnlyAAtLeftEnd: left list empty (head on leftmost cell) -> state A
  if(p==lo && s!=0) bad5++;
  // T6 LeftEndNeverTwo: leftmost visited cell (the head's cell if it is leftmost) is never 2
  if(t[lo+o]==2) bad6++;
  // T7 CReadsOneContext: C reading 1 -> the two cells to the left are 2 (nearest) then 1
  if(s==2 && y==1){ int l2=(p-2>=lo)?t[p-2+o]:-1; if(!(p-1>=lo && t[p-1+o]==2 && l2==1)) bad7++; }
  // T8/T9 width bounds: 2n <= 3w^2 and w^2 <= 2n+39
  { long long w=hi-lo+1; if(2*i>3*w*w) bad8++; if(w*w>2*i+39) bad9++; }
  // T10/T11 right end: n>=1 -> hi <= 2 log2 n + 1 ; n>=2 -> log2 n <= hi + 1
  while(i>0 && (1LL<<(lg+1))<=i) lg++;
  if(i>=1 && hi>2*lg+1) bad10++;
  if(i>=2 && lg>hi+1) bad11++;
  // T12 LeftRegionAlternates: cells x in [lo, min(p-1, 0)] read 1,2,1,2,... from lo
  if(i<=3000000 || i%997==0){ for(long long x=lo; x<p && x<=0; x++){ int e=((x-lo)%2==0)?1:2; if(t[x+o]!=e){bad12++;break;} } }
  // T13 CNeverAtLeftEnd: state C -> head is not on the leftmost cell
  if(s==2 && p==lo) bad13++;
  // T14 BTwoRightNotZero: B reading 2 not at the right end -> the cell to its right is not 0
  if(s==1 && y==2 && p<hi && t[p+1+o]==0) bad14++;
  // T15 NeverBTwoAtRightEnd: B never reads 2 on the rightmost cell
  if(s==1 && y==2 && p==hi) bad15++;
  // T2 NoInteriorZero: zeros among visited cells other than the head: at most one, and adjacent to head
  long long zo = zeros - (y==0);
  if(zo>maxz)maxz=zo;
  if(zo>1) bad2++;
  else if(zo==1){ long long d=0; for(long long k=1;k<=6;k++){ if(p-k>=lo&&t[p-k+o]==0){d=-k;break;} if(p+k<=hi&&t[p+k+o]==0){d=k;break;} }
    if(d==0) bad2++; if(d<-2||d>2){ bad2++; } if(d<dmin)dmin=d; if(d>dmax)dmax=d;
    if(d==2||d==-2){ if(far<5){ printf("t=%lld state %c head %lld (hi %lld) reads %d, zero at offset %lld, tape near head:",i,'A'+s,p,hi,y,d); for(long long q=p-3;q<=p+3;q++) printf(" %d",(q>=lo&&q<=hi)?t[q+o]:9); printf("\n");} far++; } }
  if(i==lim)break;
  if(W[s][y]<0){printf("halt\n");return 0;}
  // T3 precondition: if next config is C reading 0 -> must be B,2,right end
  int w=W[s][y]; if(y==0&&w!=0)zeros--; if(y!=0&&w==0)zeros++;
  t[p+o]=w; long long np=p+M[s][y]; int ns=N[s][y];
  int fresh = (np<lo||np>hi);
  if(np<lo)lo=np; if(np>hi)hi=np; if(fresh) zeros++;
  if(ns==2 && t[np+o]==0){ if(!(s==1&&y==2&&fresh)) bad3++; }
  p=np; s=ns;
 }
 printf("zero offsets from head range %lld..%lld; distance-2 cases %lld\n",dmin,dmax,far); printf("steps %lld: CRunsShort %lld, NoInteriorZero %lld (max other zeros %lld), HaltOnlyAtRightEnd %lld, BLeftIsOne %lld, OnlyAAtLeftEnd %lld, LeftEndNeverTwo %lld, CReadsOneContext %lld, WidthLowerBound %lld, WidthUpperBound %lld, RightEndLogUpper %lld, RightEndLogLower %lld, LeftRegionAlternates %lld, CNeverAtLeftEnd %lld, BTwoRightNotZero %lld, NeverBTwoAtRightEnd %lld violations\n",lim,bad1,bad2,maxz,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11,bad12,bad13,bad14,bad15);
}
