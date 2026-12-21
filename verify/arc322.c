/* Short-arc filtering for run_322.py (written from the mathematical description in words.py; C99 plus the
   GCC/Clang builtin __builtin_ctzll; the work areas are static, so one process must not run two calls at once).

   A family of n words is given by the masks plus[i], minus[i] (subsets of Z_34 as 34-bit integers).  The
   candidate set of the ordered pair (i, j) starts as  plus[i] & minus[j]  and is kept equal to the candidate
   set of (j, i) shifted by 17.  A candidate a of (x, y) is deleted when for some third word z there are no
   b in cand(x, z), c in cand(z, y) with a on the closed short arc between b and c (the whole circle when
   b and c are antipodal).  A labelling of the family uses, for every pair, a candidate that is never
   deleted, so an empty candidate set proves that the family is not labelable.  Nothing else is concluded:
   a family that survives may or may not be labelable. */
#include <stdint.h>
#include <string.h>
typedef uint64_t u64;
enum { P = 34, H = 17, NMAX = 160 };
static const u64 FULL = (1ULL << P) - 1;
static u64 ARC[P][P];
static int ready = 0;

static int cdist(int a, int b) { int d = a > b ? a - b : b - a; return d < P - d ? d : P - d; }
void a_init(void) {
    for (int a = 0; a < P; a++) for (int b = 0; b < P; b++) { u64 m = 0;
        for (int c = 0; c < P; c++) if (cdist(a, c) + cdist(c, b) == cdist(a, b)) m |= 1ULL << c;
        ARC[a][b] = m; }
    ready = 1; }
static inline u64 rot17(u64 m) { return ((m >> H) | (m << H)) & FULL; }

/* the part of `target` that lies on no arc between a point of a and a point of b */
static inline u64 unsupported(u64 target, u64 a, u64 b) {
    u64 bad = target;
    for (; a && bad; a &= a - 1) { const u64 *row = ARC[__builtin_ctzll(a)];
        for (u64 h = b; h && bad; h &= h - 1) bad &= ~row[__builtin_ctzll(h)]; }
    return bad; }

static int qbuf[NMAX * NMAX]; static unsigned char inq[NMAX * NMAX];
static int qh, qn;
static void push(int e) { if (!inq[e]) { inq[e] = 1; qbuf[(qh + qn) % (NMAX * NMAX)] = e; qn++; } }
/* target (x, y) through z; 0 = the candidate set became empty */
static int revise(u64 *D, int x, int y, int z) {
    u64 t = D[x * NMAX + y], bad = unsupported(t, D[x * NMAX + z], D[z * NMAX + y]);
    if (!bad) return 1;
    t &= ~bad; if (!t) return 0;
    D[x * NMAX + y] = t; D[y * NMAX + x] = rot17(t);
    push(x * NMAX + y); push(y * NMAX + x); return 1; }
static int run(u64 *D, int n) {
    while (qn) { int e = qbuf[qh]; qh = (qh + 1) % (NMAX * NMAX); qn--; inq[e] = 0;
        int a = e / NMAX, b = e % NMAX;
        for (int y = 0; y < n; y++) if (y != a && y != b) {
            if (!revise(D, a, y, b)) return 0;       /* (a, b) is the first leg of the path a -> b -> y  */
            if (!revise(D, y, b, a)) return 0; } }   /* (a, b) is the second leg of the path y -> a -> b */
    return 1; }
static void reset(void) { memset(inq, 0, sizeof inq); qh = qn = 0; }

/* Filter the n words to the fixed point.  D (NMAX * NMAX entries) receives the candidate sets.
   Returns 1 if every candidate set is still non-empty, 0 if the family is proved not labelable, -1 on bad input. */
int a_filter(const u64 *plus, const u64 *minus, int n, u64 *D) {
    if (!ready || n < 0 || n > NMAX) return -1;
    reset();
    for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) if (i != j) {
        u64 d = plus[i] & minus[j];
        if (d & ~FULL) return -1;
        if (!d) return 0;
        D[i * NMAX + j] = d; }
    for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) if (D[j * NMAX + i] != rot17(D[i * NMAX + j])) return -1;
    for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) if (i != j) push(i * NMAX + j);
    return run(D, n); }

/* D0 = fixed point of the first n words (as left by a_filter).  For each of the cnt further words (pv[k], mv[k]),
   taken one at a time, filter the n words together with that word, starting from D0 (sound: a labelling of the
   n + 1 words restricts to a labelling of the n words, which lies inside D0).
   out[k] = 1 survives, 0 proved impossible.  Returns 0, or -1 on bad input. */
int a_extend(const u64 *plus, const u64 *minus, int n, const u64 *D0, const u64 *pv, const u64 *mv, int cnt, unsigned char *out) {
    static u64 D[NMAX * NMAX];
    if (!ready || n < 1 || n >= NMAX) return -1;
    for (int k = 0; k < cnt; k++) {
        memcpy(D, D0, sizeof D); reset();
        int ok = 1;
        for (int i = 0; i < n && ok; i++) {
            u64 d = plus[i] & mv[k], e = pv[k] & minus[i];
            if ((d | e) & ~FULL) return -1;
            if (!d || !e) { ok = 0; break; }
            if (e != rot17(d)) return -1;
            D[i * NMAX + n] = d; D[n * NMAX + i] = e; }
        if (ok) { for (int i = 0; i < n; i++) { push(i * NMAX + n); push(n * NMAX + i); }
            ok = run(D, n + 1); }
        out[k] = (unsigned char)ok; }
    return 0; }
