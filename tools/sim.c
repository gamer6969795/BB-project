// Reference simulator for OpenBeaver (plain step-by-step, no acceleration).
// Prints a checkpoint line at every t = 10^k (k = 1..K) and at the end:
//   t state head lo hi tape
// where tape is the digits of cells lo..hi (all visited cells), cell positions
// relative to the start cell 0. Feed the output to tools/checkpoints.py to hash it.
// Build: gcc -O3 -o sim tools/sim.c      Run: ./sim 10000000000 [machine]
#include <stdio.h>
#include <stdlib.h>
static int W[3][3], M[3][3], N[3][3];
int main(int argc, char **argv) {
  long long lim = argc > 1 ? atoll(argv[1]) : 1000000000LL;
  const char *m = argc > 2 ? argv[2] : "1RB2LA1LA_2LA0RA2RC_---0LC2RA";
  for (int s = 0; s < 3; s++) for (int k = 0; k < 3; k++) {
    const char *t = m + s * 10 + k * 3;
    if (t[0] == '-') { W[s][k] = -1; continue; }
    W[s][k] = t[0] - '0'; M[s][k] = t[1] == 'R' ? 1 : -1; N[s][k] = t[2] - 'A';
  }
  long long L = 1 << 26; unsigned char *tp = calloc(L, 1);
  long long o = L / 2, p = 0, lo = 0, hi = 0, next = 10; int st = 0;
  for (long long i = 1; i <= lim; i++) {
    int y = tp[p + o];
    if (W[st][y] < 0) { printf("HALT %lld\n", i); return 0; }
    tp[p + o] = W[st][y]; p += M[st][y]; st = N[st][y];
    if (p < lo) lo = p; if (p > hi) hi = p;
    if (p + o < 1 || p + o > L - 2) { fprintf(stderr, "tape buffer full at %lld\n", i); return 2; }
    if (i == next || i == lim) {
      printf("%lld %c %lld %lld %lld ", i, 'A' + st, p, lo, hi);
      for (long long q = lo; q <= hi; q++) putchar('0' + tp[q + o]);
      putchar('\n'); fflush(stdout);
      if (i == next) next *= 10;
    }
  }
  return 0;
}
