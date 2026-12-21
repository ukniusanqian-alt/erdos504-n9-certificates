/* corecheck.c: independent check that every line of a core file is an unlabelable set of words.
   It neither calls nor follows the code that was used in the search.
   Usage:  ./corecheck M F [-b K] < cores.txt      one set of word numbers per line; returns 0 if all lines pass.
   A line may contain only decimal digits and spaces and ends with a newline.
   With -b K every line with at most K words is checked a second time by brute force (choose the directions pair
   by pair, test every triple); the two verdicts must agree.

   Definitions (the same as in verify.py and the README):
   M is odd, P = 2M.  A word is a 0/1 string w on Z_P with w(t+M) = 1 - w(t); cut t (0 <= t < M) is a flip if
   w(t) != w(t+1).  The layer consists of the words with exactly F flips, no two at cyclically adjacent cuts.
   Words are numbered 0,1,2,... by increasing value of the number with binary digits w(M-1)...w(1)w(0).
   plus(w) = { t : w(t) = w(t+1) = 1 },  minus(w) = { t : w(t) = w(t+1) = 0 },  D(u,v) = plus(u) & minus(v).
   A set of words is labelable if one can choose d(x,y) in D(x,y) for every ordered pair, with d(y,x) = d(x,y) + M,
   such that for all distinct x,y,z the point d(x,y) lies on a shortest arc of Z_P from d(x,z) to d(z,y)
   (if these two are antipodal both half circles count).

   The only inference used: keep candidate sets C(x,y), initially D(x,y).  If a labelling d exists then
   d(x,y) is in C(x,y) at all times, because a value a is removed from C(x,y) only if a+M is not in C(y,x), or if
   for some z there are no b in C(x,z), c in C(z,y) with a on a shortest arc from b to c.
   Hence if some C(x,y) becomes empty, there is no labelling. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef uint64_t u64;
#define KMAX 64
static int M, P, F, nw = 0;
static u64 full, *pl, *mi, arc[64][64];
static int wbit(u64 w, int t) { t %= P; if (t < 0) t += P; return (int)(w >> t & 1); }
static int cd(int a, int b) { int d = a > b ? a - b : b - a; return d < P - d ? d : P - d; }
static u64 rotM(u64 m) { return ((m >> M) | (m << M)) & full; }
static void make_words(void) {
    pl = malloc(sizeof(u64) << (M > 20 ? 20 : M)); mi = malloc(sizeof(u64) << (M > 20 ? 20 : M));
    for (u64 a = 0; a < (1ULL << M); a++) {
        u64 w = a | ((~a & ((1ULL << M) - 1)) << M); int flips = 0, ok = 1;
        for (int t = 0; t < M; t++) { int ft = wbit(w, t) != wbit(w, t + 1), fp = wbit(w, t - 1) != wbit(w, t); flips += ft; if (ft && fp) ok = 0; }
        if (!ok || flips != F) continue;
        u64 p = 0, m = 0;
        for (int t = 0; t < P; t++) { if (wbit(w, t) && wbit(w, t + 1)) p |= 1ULL << t; if (!wbit(w, t) && !wbit(w, t + 1)) m |= 1ULL << t; }
        if (nw >= (1 << 20)) { fprintf(stderr, "too many words\n"); exit(2); }
        pl[nw] = p; mi[nw] = m; nw++; } }
/* 1 = some candidate set became empty (unlabelable); 0 = fixed point reached without that (the line does not pass) */
static int filtered_out(int k, const int *c) {
    static u64 C[KMAX][KMAX];
    for (int x = 0; x < k; x++) for (int y = 0; y < k; y++) if (x != y) { C[x][y] = pl[c[x]] & mi[c[y]]; if (!C[x][y]) return 1; }
    for (int changed = 1; changed;) { changed = 0;
        for (int x = 0; x < k; x++) for (int y = 0; y < k; y++) { if (x == y) continue;
            u64 cur = C[x][y] & rotM(C[y][x]);
            for (int z = 0; z < k && cur; z++) { if (z == x || z == y) continue;
                u64 sup = 0;
                for (u64 B = C[x][z]; B; B &= B - 1) { int b = __builtin_ctzll(B); for (u64 G = C[z][y]; G; G &= G - 1) sup |= arc[b][__builtin_ctzll(G)]; }
                cur &= sup; }
            if (cur != C[x][y]) { C[x][y] = cur; changed = 1; if (!cur) return 1; } } }
    return 0; }
/* brute force: 1 = a labelling exists */
static int d_[KMAX][KMAX], K_; static const int *c_;
static int tri_ok(int x, int y, int z) { return (int)(arc[d_[x][z]][d_[z][y]] >> d_[x][y] & 1); }
static int search(int i, int j) {
    if (i == K_ - 1) return 1;
    int ni = i, nj = j + 1; if (nj == K_) { ni = i + 1; nj = ni + 1; }
    for (u64 S = pl[c_[i]] & mi[c_[j]]; S; S &= S - 1) { int t = __builtin_ctzll(S), ok = 1;
        if (!(pl[c_[j]] & mi[c_[i]] & (1ULL << ((t + M) % P)))) continue;
        d_[i][j] = t; d_[j][i] = (t + M) % P;
        for (int z = 0; z < i && ok; z++)                        /* z < i < j: the pairs (z,i), (z,j), (i,j) are chosen; test all six orders */
            ok = tri_ok(i, j, z) && tri_ok(j, i, z) && tri_ok(i, z, j) && tri_ok(z, i, j) && tri_ok(j, z, i) && tri_ok(z, j, i);
        if (ok && search(ni, nj)) return 1; }
    return 0; }
int main(int argc, char **argv) {
    if (argc != 3 && !(argc == 5 && !strcmp(argv[3], "-b"))) { fprintf(stderr, "usage: corecheck M F [-b K] < cores.txt\n"); return 2; }
    M = atoi(argv[1]); F = atoi(argv[2]); int bk = argc == 5 ? atoi(argv[4]) : 0;
    if (M < 3 || M > 31 || !(M & 1)) { fprintf(stderr, "M must be odd, 3 <= M <= 31\n"); return 2; }
    if (F < 1 || F > M || !(F & 1)) { fprintf(stderr, "F must be odd, 1 <= F <= M\n"); return 2; }
    P = 2 * M; full = (1ULL << P) - 1; make_words();
    if (nw == 0) { fprintf(stderr, "this layer has no words\n"); return 2; }
    for (int b = 0; b < P; b++) for (int c = 0; c < P; c++) { arc[b][c] = 0; for (int a = 0; a < P; a++) if (cd(b, a) + cd(a, c) == cd(b, c)) arc[b][c] |= 1ULL << a; }
    char *line = NULL; size_t cap = 0; long ln = 0, npair = 0, nfilt = 0, nbrute = 0; long bysize[KMAX + 1] = {0};
    ssize_t len;
    while ((len = getline(&line, &cap, stdin)) > 0) { ln++;
        for (ssize_t i = 0; i < len; i++) {                      /* only digits and spaces, and the newline at the end */
            char ch = line[i];
            if (!((ch >= '0' && ch <= '9') || ch == ' ' || (ch == '\n' && i == len - 1))) { printf("line %ld: illegal character\nFAILED\n", ln); return 1; } }
        int c[KMAX], k = 0; char *p = line, *e;
        for (;;) { long v = strtol(p, &e, 10); if (e == p) break; if (k == KMAX) { printf("line %ld: too many words\nFAILED\n", ln); return 1; }
            if (v < 0 || v >= nw) { printf("line %ld: word number %ld out of range\nFAILED\n", ln, v); return 1; } c[k++] = (int)v; p = e; }
        while (*p == ' ' || *p == '\n' || *p == '\r' || *p == '\t') p++;
        if (*p) { printf("line %ld: illegal character\nFAILED\n", ln); return 1; }
        if (k < 2) { printf("line %ld: fewer than two words\nFAILED\n", ln); return 1; }
        for (int i = 0; i < k; i++) for (int j = i + 1; j < k; j++) if (c[i] == c[j]) { printf("line %ld: repeated word\nFAILED\n", ln); return 1; }
        int direct = 0; for (int i = 0; i < k && !direct; i++) for (int j = 0; j < k; j++) if (i != j && !(pl[c[i]] & mi[c[j]])) { direct = 1; break; }
        if (!filtered_out(k, c)) { printf("line %ld: no candidate set became empty; this set was not shown to be unlabelable\nFAILED\n", ln); return 1; }
        if (direct) npair++; else nfilt++;
        bysize[k]++;
        if (k <= bk) { K_ = k; c_ = c; nbrute++; if (search(0, 1)) { printf("line %ld: brute force found a labelling, contradicting the filtering!\nFAILED\n", ln); return 1; } } }
    if (ferror(stdin) || !feof(stdin)) { printf("the input was not read to its end\nFAILED\n"); return 1; }
    printf("M=%d F=%d: %d words in the layer; all %ld lines verified (%ld contain an incompatible pair, %ld by filtering; %ld re-checked by brute force)\nby size:", M, F, nw, ln, npair, nfilt, nbrute);
    for (int k = 2; k <= KMAX; k++) if (bysize[k]) printf(" %d:%ld", k, bysize[k]);
    printf("\nALL CORES VERIFIED\n"); return 0; }
