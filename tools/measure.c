// Measurements used to seed the OpenBeaver board (Wily Coyote, BB(3,3) holdout #531).
// Plain step-by-step simulation; prints tape extent over time, lo^2/t, C-run lengths,
// what the head reads at the rightmost visited cell, and new right-extent times.
// Build: gcc -O3 -o measure measure.c      Run: ./measure 3000000000 [machine]
#include <stdio.h>
#include <stdlib.h>
int W[3][3], M[3][3], N[3][3];
int main(int argc, char **argv) {
  long long lim = argc > 1 ? atoll(argv[1]) : 1000000000LL;
  const char *m = argc > 2 ? argv[2] : "1RB2LA1LA_2LA0RA2RC_---0LC2RA";
  for (int s = 0; s < 3; s++) for (int k = 0; k < 3; k++) {
    const char *t = m + s * 10 + k * 3;
    if (t[0] == '-') { W[s][k] = -1; continue; }
    W[s][k] = t[0] - '0'; M[s][k] = t[1] == 'R' ? 1 : -1; N[s][k] = t[2] - 'A';
  }
  int L = 1 << 24; unsigned char *tp = calloc(L, 1);
  long long o = L / 2, p = 0, lo = 0, hi = 0, next = 10, crun = 0, hist[4] = {0}, edge[3][3] = {{0}}, Cread[3] = {0};
  int st = 0;
  printf("new right extent at steps:");
  for (long long i = 1; i <= lim; i++) {
    int y = tp[p + o];
    if (p == hi) edge[st][y]++;
    if (st == 2) { crun++; Cread[y]++; } else if (crun) { hist[crun < 3 ? crun : 3]++; crun = 0; }
    if (W[st][y] < 0) { printf("\nHALT at step %lld\n", i); return 0; }
    tp[p + o] = W[st][y]; p += M[st][y]; st = N[st][y];
    if (p < lo) lo = p;
    if (p > hi) { hi = p; printf(" %lld", i); }
    if (p + o < 2 || p + o > L - 2) { printf("\ntape buffer full at step %lld\n", i); break; }
    if (i == next) { fprintf(stderr, "t=%lld lo=%lld hi=%lld lo^2/t=%.4f\n", i, lo, hi, (double)lo * lo / i); next *= 10; }
  }
  printf("\nextent [%lld, %lld]\nC runs: 1 step %lld, 2 steps %lld, longer %lld; C read 0/1/2: %lld/%lld/%lld\n",
         lo, hi, hist[1], hist[2], hist[3], Cread[0], Cread[1], Cread[2]);
  long long z = 0; for (long long q = lo; q <= hi; q++) if (!tp[q + o]) z++;
  printf("zeros inside the tape at the end: %lld\n", z);
  for (int s = 0; s < 3; s++) for (int y = 0; y < 3; y++) if (edge[s][y]) printf("at rightmost cell: state %c reading %d, %lld times\n", 'A' + s, y, edge[s][y]);
}
