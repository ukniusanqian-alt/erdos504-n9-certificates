/* Kernel for the direction-elimination certificates used by run_324.py (written from the mathematical
   description, independently of the programs that produced the certificates).

   Words 0..407 are the seven-flip words.  R is a 408x408 table of 34-bit masks: R[i*408+j] is the set of
   directions still allowed for the ordered pair (i, j); R[j][i] is R[i][j] rotated by 17.

   k_consistent_m(R, M, ids, n, pin): the n <= 4 words ids[], with d(ids[0], ids[1]) pinned to `pin` (or free if
   pin < 0), survive repeated short-arc filtering:  d(x,y) must lie on the short arc between some d(x,z) in
   dom(x,z) and some d(z,y) in dom(z,y).  Returning 0 means: provably impossible.  M (may be NULL) holds
   "local facts": if word c is present then d(a,b) avoids the directions in M[c][a][b].

   k_no_clique(...): exact search showing that the candidate graph has no clique of the requested size that also
   avoids the forbidden triples and quadruples. */
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#define NW 408
#define P 34
typedef uint64_t u64;
static u64 ARC[P][P];
static int cdist(int a, int b) { int d = a > b ? a - b : b - a; return d < P - d ? d : P - d; }
void k_init(void) {
    for (int a = 0; a < P; a++) for (int b = 0; b < P; b++) { ARC[a][b] = 0;
        for (int c = 0; c < P; c++) if (cdist(a, c) + cdist(c, b) == cdist(a, b)) ARC[a][b] |= ((u64)1) << c; } }
static inline u64 reach(u64 a, u64 b) {            /* union of ARC[x][y], x in a, y in b */
    u64 r = 0;
    for (u64 x = a; x; x &= x - 1) { const u64 *row = ARC[__builtin_ctzll(x)];
        for (u64 y = b; y; y &= y - 1) r |= row[__builtin_ctzll(y)]; }
    return r; }
/* Local facts: M[x][i][j] bit k  means  "if x is present, then d(i,j) != k". */
void k_fact_add(u64 *M, int x, int i, int j, int k) {
    M[((size_t)x * NW + i) * NW + j] |= ((u64)1) << k;
    M[((size_t)x * NW + j) * NW + i] |= ((u64)1) << ((k + 17) % P); }
/* 1 = survives filtering, 0 = impossible.  Every word c among ids[] removes from dom(a, b) the directions
   that the presence of c excludes (M may be NULL). */
int k_consistent_m(const u64 *R, const u64 *M, const int *ids, int n, int pin) {
    u64 d[4][4];
    for (int a = 0; a < n; a++) for (int b = 0; b < n; b++) if (a != b) {
        u64 t = R[(size_t)ids[a] * NW + ids[b]];
        if (M) for (int c = 0; c < n; c++) if (c != a && c != b) t &= ~M[((size_t)ids[c] * NW + ids[a]) * NW + ids[b]];
        if (pin >= 0 && a == 0 && b == 1) t &= ((u64)1) << pin;
        if (pin >= 0 && a == 1 && b == 0) t &= ((u64)1) << ((pin + 17) % P);
        if (!t) return 0;
        d[a][b] = t; }
    for (int changed = 1; changed;) { changed = 0;
        for (int x = 0; x < n; x++) for (int y = 0; y < n; y++) if (x != y)
            for (int z = 0; z < n; z++) if (z != x && z != y) {
                u64 nv = d[x][y] & reach(d[x][z], d[z][y]);
                if (nv != d[x][y]) { if (!nv) return 0; d[x][y] = nv; changed = 1; } } }
    return 1; }
/* Candidate set and candidate graph for the pair (i, j) with direction pin.
   cand: 408 bytes (0/1); adj: 408*408 bytes (0/1), only filled for candidates. */
void k_graph_m(const u64 *R, const u64 *M, int i, int j, int pin, unsigned char *cand, unsigned char *adj) {
    int ids[4] = { i, j, 0, 0 };
    memset(cand, 0, NW); memset(adj, 0, (size_t)NW * NW);
    for (int x = 0; x < NW; x++) { if (x == i || x == j) continue; ids[2] = x; cand[x] = (unsigned char)k_consistent_m(R, M, ids, 3, pin); }
    for (int x = 0; x < NW; x++) if (cand[x]) for (int y = 0; y < x; y++) if (cand[y]) {
        ids[2] = x; ids[3] = y;
        if (k_consistent_m(R, M, ids, 4, pin)) { adj[(size_t)x * NW + y] = 1; adj[(size_t)y * NW + x] = 1; } } }

/* ---------- clique exclusion ---------- */
typedef struct { u64 w[7]; } B;
static inline int b_has(const B *s, int x) { return (int)(s->w[x >> 6] >> (x & 63) & 1); }
static inline void b_set(B *s, int x) { s->w[x >> 6] |= ((u64)1) << (x & 63); }
static inline void b_clr(B *s, int x) { s->w[x >> 6] &= ~(((u64)1) << (x & 63)); }
static inline int b_any(const B *s) { for (int k = 0; k < 7; k++) if (s->w[k]) return 1; return 0; }
static inline int b_first(const B *s) { for (int k = 0; k < 7; k++) if (s->w[k]) return k * 64 + __builtin_ctzll(s->w[k]); return -1; }
static inline int b_count(const B *s) { int c = 0; for (int k = 0; k < 7; k++) c += __builtin_popcountll(s->w[k]); return c; }
static B *TRI;                 /* TRI[x*NW+u]: all z with {x,u,z} a forbidden triple */
static int *QHEAD, *QNEXT, *QA, *QB, QN;     /* quadruples: for a pair (x,z), list of the other two words */
static B ADJ[32][NW];
static int FIX[32], NFIX;
static long long NODES, LIMIT;
void k_load(int ntri, const int *tri, int nquad, const int *quad) {
    free(TRI); TRI = calloc((size_t)NW * NW, sizeof(B));
    for (int t = 0; t < ntri; t++) { const int *a = tri + 3 * t;
        for (int p = 0; p < 3; p++) for (int q = 0; q < 3; q++) if (p != q) b_set(&TRI[(size_t)a[p] * NW + a[q]], a[3 - p - q]); }
    free(QHEAD); free(QNEXT); free(QA); free(QB);
    QHEAD = malloc(sizeof(int) * NW * NW); for (int k = 0; k < NW * NW; k++) QHEAD[k] = -1;
    QNEXT = malloc(sizeof(int) * 12 * (nquad + 1)); QA = malloc(sizeof(int) * 12 * (nquad + 1)); QB = malloc(sizeof(int) * 12 * (nquad + 1)); QN = 0;
    for (int t = 0; t < nquad; t++) { const int *a = quad + 4 * t;
        for (int p = 0; p < 4; p++) for (int q = 0; q < 4; q++) if (p != q) {
            int o[2], m = 0; for (int r = 0; r < 4; r++) if (r != p && r != q) o[m++] = a[r];
            QA[QN] = o[0]; QB[QN] = o[1]; QNEXT[QN] = QHEAD[a[p] * NW + a[q]]; QHEAD[a[p] * NW + a[q]] = QN++; } } }
/* 1 = no clique of size need inside cand (graph ADJ[h]) compatible with the forbidden sets; 0 = one may exist */
static int none(B cand, int need, int h) {
    if (++NODES > LIMIT) return 0;
    if (need <= 0) return 0;
    if (b_count(&cand) < need) return 1;
    B rest = cand;
    for (int c = 1; c < need; c++) {                     /* need-1 independent classes */
        if (!b_any(&rest)) return 1;
        B q = rest;
        for (int v; (v = b_first(&q)) >= 0;) { b_clr(&rest, v); b_clr(&q, v);
            for (int k = 0; k < 7; k++) q.w[k] &= ~ADJ[h][v].w[k]; } }
    for (int v; (v = b_first(&rest)) >= 0;) {            /* every clique of size need meets `rest` */
        b_clr(&rest, v); b_clr(&cand, v);
        B sub; for (int k = 0; k < 7; k++) sub.w[k] = cand.w[k] & ADJ[h][v].w[k];
        if (b_count(&sub) < need - 1) continue;
        B it = sub;
        for (int u; (u = b_first(&it)) >= 0;) { b_clr(&it, u);
            const B *ban = &TRI[(size_t)v * NW + u];
            for (int k = 0; k < 7; k++) ADJ[h + 1][u].w[k] = ADJ[h][u].w[k] & ~ban->w[k]; }
        for (int f = 0; f < NFIX; f++)
            for (int e = QHEAD[v * NW + FIX[f]]; e >= 0; e = QNEXT[e]) { int a = QA[e], b = QB[e];
                if (b_has(&sub, a) && b_has(&sub, b)) { b_clr(&ADJ[h + 1][a], b); b_clr(&ADJ[h + 1][b], a); } }
        FIX[NFIX++] = v;
        int r = none(sub, need - 1, h + 1);
        NFIX--;
        if (!r) return 0; }
    return 1; }
/* cand/adj as produced by k_graph_m (possibly thinned by the caller); returns nodes > 0 if excluded, else -nodes */
long long k_no_clique(const unsigned char *cand, const unsigned char *adj, int need, int i, int j, long long limit) {
    B c; memset(&c, 0, sizeof c); memset(ADJ[0], 0, sizeof ADJ[0]);
    for (int x = 0; x < NW; x++) if (cand[x]) { b_set(&c, x);
        for (int y = 0; y < NW; y++) if (cand[y] && adj[(size_t)x * NW + y]) b_set(&ADJ[0][x], y); }
    NODES = 0; LIMIT = limit; NFIX = 0; FIX[NFIX++] = i; FIX[NFIX++] = j;
    int r = none(c, need, 0);
    return (r && NODES <= LIMIT) ? NODES : -NODES; }
/* all triples i<j<k, pairwise non-empty in R, that fail 3-word filtering; out receives up to cap triples */
static int k_consistent(const u64 *R, const int *ids, int n, int pin) { return k_consistent_m(R, 0, ids, n, pin); }
int k_triples(const u64 *R, int *out, int cap) {
    int n = 0, ids[3];
    for (int i = 0; i < NW; i++) for (int j = i + 1; j < NW; j++) { if (!R[(size_t)i * NW + j]) continue;
        for (int k = j + 1; k < NW; k++) { if (!R[(size_t)i * NW + k] || !R[(size_t)j * NW + k]) continue;
            ids[0] = i; ids[1] = j; ids[2] = k;
            if (!k_consistent(R, ids, 3, -1)) { if (n < cap) { out[3 * n] = i; out[3 * n + 1] = j; out[3 * n + 2] = k; } n++; } } }
    return n; }
/* Same search with a third word x fixed in addition to i, j: exactly the step "choose x" of the search above.
   Returns nodes > 0 if no completion to `need` further words exists (also when x is not a candidate). */
long long k_fix_third(const unsigned char *cand, const unsigned char *adj, int need, int i, int j, int x, long long limit) {
    if (!cand[x]) return 1;
    B c; memset(&c, 0, sizeof c); memset(ADJ[0], 0, sizeof ADJ[0]);
    for (int a = 0; a < NW; a++) if (cand[a]) { b_set(&c, a);
        for (int b = 0; b < NW; b++) if (cand[b] && adj[(size_t)a * NW + b]) b_set(&ADJ[0][a], b); }
    NODES = 0; LIMIT = limit; NFIX = 0; FIX[NFIX++] = i; FIX[NFIX++] = j;
    B sub; b_clr(&c, x);
    for (int k = 0; k < 7; k++) sub.w[k] = c.w[k] & ADJ[0][x].w[k];
    B it = sub;
    for (int u; (u = b_first(&it)) >= 0;) { b_clr(&it, u);
        const B *ban = &TRI[(size_t)x * NW + u];
        for (int k = 0; k < 7; k++) ADJ[1][u].w[k] = ADJ[0][u].w[k] & ~ban->w[k]; }
    for (int f = 0; f < NFIX; f++)
        for (int e = QHEAD[x * NW + FIX[f]]; e >= 0; e = QNEXT[e]) { int a = QA[e], b = QB[e];
            if (b_has(&sub, a) && b_has(&sub, b)) { b_clr(&ADJ[1][a], b); b_clr(&ADJ[1][b], a); } }
    FIX[NFIX++] = x;
    NODES = 1;
    int r = none(sub, need, 1);
    return (r && NODES <= LIMIT) ? NODES : -NODES; }
