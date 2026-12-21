/* drup.c: forward RUP checker for SAT refutations.  It looks at no hints and uses unit propagation only.
   Usage:  ./drup formula.cnf < proof        prints VERIFIED as its last line and returns 0, otherwise REJECTED and 1.
   The proof is text: one lemma "lit ... 0" or one deletion "d lit ... 0" per line.
   For every lemma C: on the current clause set (the formula, plus the lemmas accepted so far, minus deleted clauses)
   assign every literal of C to false and propagate units; this must produce a conflict, otherwise the proof is
   rejected.  Accepted lemmas join the clause set.  The proof counts only if the empty clause is reached.
   Variables are 1..V as announced in the header "p cnf V C" (V at most 10^8, C at most 9 digits); a larger variable
   in the formula or in the proof is an error.  RAT steps are not supported.  Deletions only save time: a deletion of a clause that is not found is ignored, and
   literals fixed at the top level are never unassigned by a deletion (they are consequences of the formula, so
   keeping them can only make later checks use true statements; this does not affect soundness). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef uint32_t u32; typedef uint64_t u64;
static int nvars = 0;
static int32_t *A; static size_t alen = 0, acap = 0;            /* clause pool: [length, deleted flag, literals...] */
typedef struct { u32 *p; u32 n, cap; } Vec;
static Vec *W;                                                  /* W[ix(l)]: clauses watching literal l */
static signed char *val;                                        /* val[ix(l)]: 1 true, -1 false, 0 unassigned */
static int32_t *trail; static long tlen = 0, qhead = 0, rootlen = 0;
static u64 *stampv; static u64 epoch = 0;                       /* 64 bits: the counter cannot wrap around */
static int maxvar = 0;                                          /* number of variables announced in the header */
static int refuted = 0;
static unsigned long long nlemma = 0, ndel = 0, nmiss = 0, ntriv = 0, nprops = 0;
static void die(const char *m) { printf("REJECTED: %s (lemma %llu)\n", m, nlemma); exit(1); }
static inline size_t ix(int l) { return l > 0 ? 2 * (size_t)l : 2 * (size_t)(-l) + 1; }
static void *xr(void *p, size_t n) { p = realloc(p, n); if (!p) { printf("REJECTED: out of memory\n"); exit(1); } return p; }
static void vpush(Vec *v, u32 x) { if (v->n == v->cap) { v->cap = v->cap ? 2 * v->cap : 4; v->p = xr(v->p, sizeof(u32) * v->cap); } v->p[v->n++] = x; }
static void grow_vars(int v) {
    if (v <= nvars) return;
    size_t o = nvars ? 2 * (size_t)nvars + 2 : 0, n = 2 * (size_t)v + 2;
    W = xr(W, n * sizeof(Vec)); val = xr(val, n); stampv = xr(stampv, n * sizeof(u64)); trail = xr(trail, ((size_t)v + 1) * sizeof(int32_t));
    memset(W + o, 0, (n - o) * sizeof(Vec)); memset(val + o, 0, n - o); memset(stampv + o, 0, (n - o) * sizeof(u64));
    nvars = v; }
static inline void assign(int l) { val[ix(l)] = 1; val[ix(-l)] = -1; trail[tlen++] = l; }
static void undo(void) { while (tlen > rootlen) { int l = trail[--tlen]; val[ix(l)] = 0; val[ix(-l)] = 0; } qhead = rootlen; }
/* unit propagation; returns 1 on conflict */
static int propagate(void) {
    while (qhead < tlen) { int fl = -trail[qhead++]; Vec *w = &W[ix(fl)]; u32 i = 0, j = 0;
        while (i < w->n) { u32 c = w->p[i++]; int32_t *cl = A + c;
            if (cl[1]) continue;                                 /* deleted: drop the watch */
            int32_t *L = cl + 2; if (L[0] == fl) { L[0] = L[1]; L[1] = fl; }
            if (val[ix(L[0])] == 1) { w->p[j++] = c; continue; }
            int k, n = cl[0];
            for (k = 2; k < n; k++) if (val[ix(L[k])] != -1) break;
            if (k < n) { L[1] = L[k]; L[k] = fl; vpush(&W[ix(L[1])], c); continue; }
            w->p[j++] = c; nprops++;
            if (val[ix(L[0])] == -1) { while (i < w->n) w->p[j++] = w->p[i++]; w->n = j; return 1; }
            assign(L[0]); }
        w->n = j; }
    return 0; }
/* hash table used for deletions (the key does not depend on the order of the literals) */
static u32 *H; static size_t hcap = 0, hn = 0;
static u64 mix(int l) { u64 x = (u64)(int64_t)l * 0x9E3779B97F4A7C15ULL; x ^= x >> 29; return x * 0xBF58476D1CE4E5B9ULL; }
static u64 hkey(const int32_t *L, int n) { u64 s = (u64)n * 0x94D049BB133111EBULL, x = 0; for (int i = 0; i < n; i++) { u64 m = mix(L[i]); s += m; x ^= m >> 17; } return s ^ (x << 1); }
static void hins(u32 c) {
    if (2 * (hn + 1) > hcap) { size_t oc = hcap; u32 *o = H; hcap = hcap ? 2 * hcap : 1 << 20; H = xr(NULL, hcap * sizeof(u32)); memset(H, 0xff, hcap * sizeof(u32)); hn = 0;
        for (size_t i = 0; i < oc; i++) if (o[i] != 0xffffffffu && !A[o[i] + 1]) { size_t h = hkey(A + o[i] + 2, A[o[i]]) & (hcap - 1); while (H[h] != 0xffffffffu) h = (h + 1) & (hcap - 1); H[h] = o[i]; hn++; }
        free(o); }
    size_t h = hkey(A + c + 2, A[c]) & (hcap - 1); while (H[h] != 0xffffffffu) h = (h + 1) & (hcap - 1); H[h] = c; hn++; }
static int hdel(const int32_t *L, int n) {
    if (!hcap) return 0;
    epoch++; for (int i = 0; i < n; i++) stampv[ix(L[i])] = epoch;
    for (size_t h = hkey(L, n) & (hcap - 1); H[h] != 0xffffffffu; h = (h + 1) & (hcap - 1)) { int32_t *cl = A + H[h];
        if (cl[1] || cl[0] != n) continue;
        int k; for (k = 0; k < n; k++) if (stampv[ix(cl[2 + k])] != epoch) break;
        if (k == n) { cl[1] = 1; return 1; } }
    return 0; }
/* removes repeated literals; returns the new length, -1 for a tautology */
static int clean(int32_t *L, int n) {
    epoch++; int m = 0;
    for (int i = 0; i < n; i++) { if (stampv[ix(-L[i])] == epoch) return -1; if (stampv[ix(L[i])] == epoch) continue; stampv[ix(L[i])] = epoch; L[m++] = L[i]; }
    return m; }
/* adds a clause (of the formula, or an accepted lemma) to the clause set */
static void add_clause(int32_t *L, int n) {
    if (refuted) return;
    if (alen + n + 2 > acap) { acap = acap ? 2 * acap : 1 << 22; while (alen + n + 2 > acap) acap *= 2; A = xr(A, acap * sizeof(int32_t)); }
    if (alen > 0xfffffff0u) die("clause pool exceeds 4G integers");
    int a = 0, sat = 0;                                         /* move the literals that are not false at the top level to the front */
    for (int i = 0; i < n; i++) { signed char v = val[ix(L[i])]; if (v == 1) sat = 1; if (v != -1) { int t = L[a]; L[a] = L[i]; L[i] = t; a++; } }
    u32 c = (u32)alen; A[alen++] = n; A[alen++] = 0; if (n) memcpy(A + alen, L, sizeof(int32_t) * n); alen += n;
    if (n >= 1) hins(c);
    if (sat) return;                                            /* satisfied at the top level: never needed, no watches */
    if (a == 0) { refuted = 1; return; }
    if (a == 1) { assign(L[0]); if (propagate()) refuted = 1; rootlen = tlen; qhead = tlen; return; }
    vpush(&W[ix(L[0])], c); vpush(&W[ix(L[1])], c); }
static int rup(const int32_t *L, int n) {
    if (refuted) return 1;
    for (int i = 0; i < n; i++) { signed char v = val[ix(L[i])];
        if (v == 1) { undo(); ntriv++; return 1; }
        if (v == 0) assign(-L[i]); }
    int r = propagate(); undo(); return r; }
static int32_t *buf; static int bcap = 0;
/* reads one clause into buf; returns its length, -1 at end of file; *isdel = deletion line */
static int read_clause(FILE *f, int *isdel) {
    int n = 0, c; *isdel = 0;
    for (;;) {
        do { c = getc_unlocked(f); } while (c == ' ' || c == '\n' || c == '\r' || c == '\t');
        if (c == EOF) { if (n) die("file ends inside a clause"); return -1; }
        if (c == 'c' && n == 0) { while (c != '\n' && c != EOF) c = getc_unlocked(f); continue; }
        if (c == 'd' && n == 0 && !*isdel) { *isdel = 1; continue; }
        int neg = 0; if (c == '-') { neg = 1; c = getc_unlocked(f); }
        if (c < '0' || c > '9') die("illegal character");
        long a = 0; while (c >= '0' && c <= '9') { a = a * 10 + (c - '0'); if (a > 100000000) die("number too large"); c = getc_unlocked(f); }
        if (!(c == ' ' || c == '\n' || c == '\r' || c == '\t' || c == EOF)) die("illegal character after a number");
        if (a == 0) { if (neg) die("-0"); return n; }
        if (a > maxvar) die("variable beyond the number announced in the header");
        if (n >= 100000000) die("clause too long");
        if (n == bcap) { bcap = bcap ? 2 * bcap : 1024; buf = xr(buf, sizeof(int32_t) * bcap); }
        buf[n++] = neg ? -(int32_t)a : (int32_t)a; } }
/* reads a decimal number of at most 9 digits after optional blanks; -1 if there is none */
static long read_num(FILE *f) {
    int c, nd = 0; long a = 0;
    do { c = getc(f); } while (c == ' ' || c == '\t');
    if (c < '0' || c > '9') return -1;
    while (c >= '0' && c <= '9') { if (++nd > 9) return -1; a = a * 10 + (c - '0'); c = getc(f); }
    ungetc(c, f); return a; }
int main(int argc, char **argv) {
    if (argc != 2) { fprintf(stderr, "usage: drup formula.cnf < proof\n"); return 2; }
    FILE *f = fopen(argv[1], "r"); if (!f) { printf("REJECTED: cannot open the formula\n"); return 1; }
    long nvl, nc, got = 0; int c, nv;
    while ((c = getc(f)) == 'c') while (c != '\n' && c != EOF) c = getc(f);
    ungetc(c, f);
    for (const char *h = "p cnf "; *h; h++) if (getc(f) != *h) { printf("REJECTED: bad header\n"); return 1; }
    nvl = read_num(f); nc = read_num(f);
    if (nvl < 1 || nvl > 100000000 || nc < 0) { printf("REJECTED: bad header\n"); return 1; }
    nv = (int)nvl; maxvar = nv; grow_vars(nv);
    int isdel, n;
    while ((n = read_clause(f, &isdel)) >= 0) { if (isdel) die("deletion line inside the formula"); got++; n = clean(buf, n); if (n >= 0) add_clause(buf, n); }
    fclose(f);
    if (got != nc) { printf("REJECTED: header announces %ld clauses, file has %ld\n", nc, got); return 1; }
    if (nvars != nv) { printf("REJECTED: a variable exceeds the %d announced in the header\n", nv); return 1; }
    int had_empty = refuted;
    while ((n = read_clause(stdin, &isdel)) >= 0) {
        n = clean(buf, n);
        if (isdel) { if (n >= 1 && hdel(buf, n)) ndel++; else nmiss++; continue; }
        nlemma++;
        if (n < 0) continue;                                    /* tautological lemma: harmless, skipped */
        if (!rup(buf, n)) die("unit propagation does not refute the negation of this lemma");
        if (n == 0) had_empty = 1;
        add_clause(buf, n); }
    if (!refuted || !had_empty) { printf("REJECTED: the empty clause was not derived (%llu lemmas passed, but this is no refutation)\n", nlemma); return 1; }
    printf("%ld clauses, %llu lemmas (%llu already satisfied at the top level), %llu deletions (%llu more ignored: clause not found), %llu propagations\nVERIFIED\n", nc, nlemma, ntriv, ndel, nmiss, nprops);
    return 0; }
