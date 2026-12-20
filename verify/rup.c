/* Minimal LRAT checker, RUP steps only.   Usage:  xz -dc proof.lrat.xz | ./rup formula.cnf
   For every added clause: set all its literals false, then process the hinted clauses in order; each hinted
   clause must have all literals false except at most one (which then becomes true); the last one used must be
   completely false (a conflict).  The proof is accepted only if the empty clause is derived.
   Negative hints (RAT steps) are rejected.  Clause ids must increase; deleted clauses cannot be used. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define IDMAX 400000000L
static int32_t *lits; static size_t lits_len = 0, lits_cap = 0;     /* literal pool, clauses end with 0 */
static int64_t *start; static long start_cap = 0;                     /* id -> position in pool; -1 = absent */
static uint32_t *stamp; static int nvars;                             /* stamp[ix(l)]==epoch: literal l is false now */
static uint32_t epoch = 0; static long cur_id = 0; static unsigned long long nlem = 0, ndel = 0, nhint = 0;
static void die(const char *m) { fprintf(stderr, "REJECTED (clause id %ld): %s\n", cur_id, m); exit(1); }
static inline size_t ix(int l) { return l > 0 ? 2 * (size_t)l : 2 * (size_t)(-l) + 1; }
static void need_id(long id) {
    if (id < 1 || id > IDMAX) die("id out of range");
    if (id >= start_cap) { long nc = start_cap ? start_cap : 1 << 20; while (nc <= id) nc *= 2;
        start = realloc(start, nc * sizeof(int64_t)); if (!start) die("out of memory");
        for (long i = start_cap; i < nc; i++) start[i] = -1; start_cap = nc; } }
static void push(int32_t v) { if (lits_len == lits_cap) { lits_cap = lits_cap ? lits_cap * 2 : 1 << 22;
        lits = realloc(lits, lits_cap * sizeof(int32_t)); if (!lits) die("out of memory"); } lits[lits_len++] = v; }
/* read a token: 1 = integer (stored in *v), 2 = the letter d, 0 = end of file */
static int tok(FILE *f, long *v) {
    int c; do { c = getc_unlocked(f); } while (c == ' ' || c == '\n' || c == '\r' || c == '\t');
    if (c == EOF) return 0;
    if (c == 'd') return 2;
    int neg = 0; if (c == '-') { neg = 1; c = getc_unlocked(f); }
    if (c < '0' || c > '9') die("illegal character");
    long a = 0; while (c >= '0' && c <= '9') { a = a * 10 + (c - '0'); if (a > IDMAX) die("number too large"); c = getc_unlocked(f); }
    if (!(c == ' ' || c == '\n' || c == '\r' || c == '\t' || c == EOF)) die("illegal character after number");
    *v = neg ? -a : a; return 1; }
int main(int argc, char **argv) {
    if (argc != 2) { fprintf(stderr, "usage: rup formula.cnf < proof.lrat\n"); return 2; }
    FILE *f = fopen(argv[1], "r"); if (!f) die("cannot open formula");
    long nc; if (fscanf(f, "p cnf %d %ld", &nvars, &nc) != 2 || nvars < 1 || nc < 1) die("bad formula header");
    stamp = calloc(2 * (size_t)nvars + 2, sizeof(uint32_t)); if (!stamp) die("out of memory");
    long v; 
    for (long id = 1; id <= nc; id++) { cur_id = id; need_id(id); start[id] = (int64_t)lits_len;
        for (;;) { int t = tok(f, &v); if (t != 1) die("formula ends early"); if (v == 0) break;
            if (v > nvars || v < -nvars) die("variable out of range"); push((int32_t)v); } push(0); }
    { int t = tok(f, &v); if (t != 0) die("more clauses than declared"); } fclose(f);
    long last = nc; int done = 0;
    for (;;) {
        long id; int t = tok(stdin, &id); if (t == 0) break; if (t != 1) die("line must start with an id");
        if (done) die("content after the empty clause");
        long a; t = tok(stdin, &a);
        if (t == 2) {                                   /* deletion line: id d ids... 0 */
            for (;;) { if (tok(stdin, &v) != 1) die("incomplete deletion line"); if (v == 0) break;
                if (v < 1 || v >= start_cap || start[v] < 0) die("deleting an absent clause"); start[v] = -1; ndel++; }
            continue; }
        if (t != 1) die("incomplete line");
        if (id <= last) die("ids not increasing"); cur_id = id; last = id; need_id(id);
        size_t pos = lits_len; int n = 0;
        while (a != 0) { if (a > nvars || a < -nvars) die("variable out of range"); push((int32_t)a); n++; if (tok(stdin, &a) != 1) die("incomplete clause"); }
        push(0);
        if (++epoch == 0) die("epoch overflow");
        for (size_t p = pos; lits[p]; p++) stamp[ix(lits[p])] = epoch;      /* falsify the new clause */
        int conflict = 0;
        for (;;) { long h; if (tok(stdin, &h) != 1) die("incomplete hints"); if (h == 0) break;
            if (h < 0) die("negative hint (RAT step) not accepted");
            if (h >= id || h >= start_cap || start[h] < 0) die("hint refers to an absent clause");
            nhint++;
            if (conflict) continue;
            int unit = 0, cnt = 0;
            for (size_t p = (size_t)start[h]; lits[p]; p++) { int l = lits[p];
                if (stamp[ix(l)] == epoch) continue;                          /* this literal is false */
                if (cnt && l != unit) die("hinted clause has two non-false literals");
                unit = l; cnt = 1; }
            if (!cnt) conflict = 1; else stamp[ix(-unit)] = epoch; }          /* the remaining literal becomes true */
        if (!conflict) die("no conflict reached");
        start[id] = (int64_t)pos; nlem++;
        if (n == 0) done = 1; }
    if (!done) die("empty clause not derived");
    printf("VERIFIED: empty clause derived by RUP. %llu lemmas, %llu deletions, %llu hints; formula has %d variables, %ld clauses.\n", nlem, ndel, nhint, nvars, nc);
    return 0; }
