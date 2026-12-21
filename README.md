# Erdős Problem 504, the case n = 9: every 322 points in the plane determine an angle of at least 160°

**Result (computer-assisted, not formalised).** A width-17 "TB configuration" has at most **321** points.
Together with the Lean reduction of Christopher Hamilton's
[`erdos504-lean`](https://github.com/hamiltoneyeinc/erdos504-lean), this gives:

> Among any 322 distinct points in the plane there are three, x, z, y, with angle ∠xzy ≥ 160° = (1 − 1/9)·π.

Since Szekeres' construction gives, for every ε > 0, 512 points with all angles below 160° + ε, the minimax angle
of [Erdős Problem 504](https://www.erdosproblems.com/504) (Blumenthal's problem) is exactly 160° for every
322 ≤ N ≤ 512.

This repository contains the certificates, the SAT proofs and a small self-contained program that re-checks
all of it from scratch in about twenty-five minutes.
A separate, self-contained certificate for width 15 (n = 8) is in [`width15/`](width15/README.md).

*History.* Release v1.0 (20 December 2026) proved the bound 326, i.e. the statement for 327 points. Release v1.1
(same day) added five statements that brought it to 323, and release v1.2 (same day) six stronger ones that
brought it to 322. Release v1.3 (21 December 2026) adds one statement of a different kind, about the three-flip
and five-flip layers, that brings it to 321. The earlier parts are unchanged: `verify/run_all.py` checks part I,
`verify/run_324.py` part II, `verify/run_323.py` part III and `verify/run_322.py` part IV.

## Where this sits

Sendov's formula predicts the value (1 − 1/n)·π for 2^(n−1) + 2^(n−3) < N ≤ 2^n. For n = 9 this is the range
321 ≤ N ≤ 512. The general proof of the lower bound has a known gap, and what is publicly established for n = 9,
as far as we know, is:

| source | all angles < 160° forces | so the value 160° is known for |
|---|---|---|
| `uniformStrideCap` in `erdos504-lean` (Lean) | N ≤ 338 | 339 ≤ N ≤ 512 |
| sweep-rigidity bound in the `advancements-202612` archive of the same repository (written proof) | N ≤ 334 | 335 ≤ N ≤ 512 |
| **this repository** (certificates + SAT proofs) | **N ≤ 321** | **322 ≤ N ≤ 512** |
| conjectured | N ≤ 320 | 321 ≤ N ≤ 512 |

So for n = 9 only the case N = 321 remains. This is a finite computation for one value of n. It is **not** a
solution of Erdős Problem 504, it is not a Lean proof, and no claim to any prize is made.

## What exactly is proved, and on what it rests

1. **Geometric reduction (Lean, by C. Hamilton; not re-checked by us).** Theorem `second_band_to_tb` in
   `Erdos504/CrossingPotential.lean` (commit `a0f6c9d`): if every angle of a finite set S ⊂ ℂ is smaller than
   (1 − 1/n)·π, there is a `TBConfig S.card (2n − 1)`. For n = 9 the width is M = 17. We read the statement but
   did not compile that repository.
2. **From a TBConfig to words (elementary, below).** A `TBConfig N 17` yields N distinct binary words of a very
   restricted kind, together with "directions" satisfying a betweenness law. The finite part of this step is
   checked exhaustively by `verify/bridge_check.py`; the rest is a ten-line argument given below.
3. **The finite statement (this repository).** No 322 words can satisfy those conditions. This is what the
   certificates and SAT proofs establish and what `verify/run_all.py`, `verify/run_323.py` and
   `verify/run_322.py` re-check (`verify/run_324.py` re-checks the weaker statements of release v1.1).

## Verifying

Requirements: Python ≥ 3.8 (standard library only), a C compiler, `curl`, about 7 GB of disk. With the default
12 worker processes the checks use up to 12 GB of RAM; with `--jobs 1` they need about 5 GB and take about
three times as long (`run_324.py`: 19 minutes).

```sh
git clone https://github.com/ukniusanqian-alt/erdos504-n9-certificates
cd erdos504-n9-certificates
sh fetch.sh                  # certificates (0.3 GB) and seventeen proofs (2.9 GB) from the four releases; checks SHA-256
python3 verify/bridge_check.py
python3 verify/run_all.py       # layer caps 17, 133, 155, 23 (and the bound 326 of release v1.0)
python3 verify/run_323.py       # the six statements that give 322
python3 verify/run_322.py       # the statement that gives 321
python3 verify/run_324.py       # optional: the five statements of release v1.1 (bound 323)
python3 verify/tamper_test.py   # optional: damaged certificates must be rejected (part I)
python3 verify/tamper_324.py    # optional: the same for part II
python3 verify/tamper_324.py --data data323     # optional: the same for part III
python3 verify/tamper_322.py    # optional: the same for part IV
```

For the bound 321 alone, `sh fetch.sh 327 && sh fetch.sh 323 && sh fetch.sh 322` followed by `run_all.py`,
`run_323.py` and `run_322.py` is enough.

`run_all.py` re-derives every "these words cannot occur together" fact with its own complete search, rebuilds
five CNF formulas, and feeds each LRAT proof to the checker `verify/rup.c` (80 lines, RUP steps only). On a
12-core laptop the certificates and formulas take about 25 seconds and the five proofs about one minute
(`--jobs 1`: two minutes for the certificates). Expected last lines:

```
ALL CHECKS PASSED.
Layers: 17, 133, and (five-flip, seven-flip) in {<=153 & <=23, 154 & <=22, 155 & <=21}: at most 176.
Hence a width-17 configuration has at most 17 + 133 + 176 = 326 points.
```

`run_324.py` re-computes every certificate of part II, replays every recorded search, accounts for every clause
of five further formulas and checks their proofs with the same `rup.c`. On the same laptop it takes about six
minutes: one minute for the pool of certificates, then the five statements side by side, the longest of which
needs under five minutes. Expected last lines:

```
ALL CHECKS PASSED.
With five-flip <= 155 and seven-flip <= 23 (run_all.py):  five-flip + seven-flip <= 173 in every case.
Hence a width-17 configuration has at most 17 + 133 + 173 = 323 points.
```

`run_323.py` is the same program applied to the certificates of part III (`data323/`). It takes about thirteen
minutes on the same laptop (the six statements side by side, the longest needs eleven minutes; 11 GB of RAM
in total, 2.6 GB for the largest process). Expected last lines:

```
ALL CHECKS PASSED.
Checked:  five-flip layer >= g  =>  seven-flip layer <= 172 - g   for g = 150, ..., 155.
With five-flip <= 155 and seven-flip <= 23 (run_all.py):  five-flip + seven-flip <= 172 in every case.
Hence a width-17 configuration has at most 17 + 133 + 172 = 322 points.
```

`run_322.py` re-computes the certificates of part IV with a filtering kernel of its own (`verify/arc322.c`),
accounts for every clause of one further formula and checks its proof with `rup.c`. It takes under a minute
on the same laptop (about a minute and a half with `--jobs 1`) and less than 1 GB of RAM. Expected last lines:

```
ALL CHECKS PASSED.
Checked:  133 three-flip words  =>  at most 147 five-flip words.
With the caps 17, 133, 23 (run_all.py) and five-flip + seven-flip <= 172 (run_323.py), not re-checked here:
133 three-flip words give at most 17 + 133 + 147 + 23 = 320 points, fewer give at most 17 + 132 + 172 = 321.
Hence a width-17 configuration has at most 321 points.
```

The bounds 322 and 321 need from `run_all.py` only the four layer caps (formulas `f3k134`, `f5k156`, `f7k24` and the
direct count for the first layer). Branches A and B of part I and all of part II are implied by part III; they
are kept as they were.

## The word model

Let M = 17 and work in Z₃₄.

* A **word** is a map w : Z₃₄ → {0, 1} with w(t + 17) = 1 − w(t) and no isolated letter (every maximal run has
  length at least 2). The number f of flips in a half period is odd, and no two flips are adjacent, so
  f ∈ {1, 3, 5, 7}. There are 34, 884, 2244 and 408 such words: the four **layers**.
* For words u, v let D(u, v) = { t : u(t) = u(t+1) = 1 and v(t) = v(t+1) = 0 }.
* A family of words is **labelable** if one can choose d(u, v) ∈ D(u, v) for all ordered pairs, with
  d(v, u) = d(u, v) + 17, such that for all distinct x, z, y the element d(x, y) lies on the closed short arc
  between d(x, z) and d(z, y) (no condition if these two are antipodal).

**Claim.** The points of a `TBConfig N 17` can be given distinct words forming a labelable family.
Consequently every subfamily is labelable, and the largest labelable family bounds N.

### From TBConfig to words

A `TBConfig N M` is a table a(i, j) ∈ {0, …, M−1} for i < j with, for i < j < k,
`tb`: min(a(i,j), a(j,k)) ≤ a(i,k) ≤ max(a(i,j), a(j,k)); `nz`: |a(i,j) − a(j,k)| ≥ 2; and `war`/`wal`: two
values a(j,k₁), a(j,k₂) leaving the same point, or two values a(i₁,j), a(i₂,j) entering the same point, are never
{0, M−1}.

Put d(i, j) = a(i, j) and d(j, i) = a(i, j) + M in Z₂M for i < j. Then for all distinct x, z, y:

* (NZ′) d(x, z) and d(z, y) are at circular distance at least 2;
* (TB′) d(x, y) lies on the closed short arc between d(x, z) and d(z, y).

Both statements only involve the three values attached to the three points, so they can be checked over all
admissible value triples and all six roles; `verify/bridge_check.py` does this (1836 triples for M = 17).

Now fix a point v, let Out(v) = { d(v, x) : x ≠ v } and In(v) = { d(x, v) : x ≠ v } = Out(v) + M. Require
w_v(t) = w_v(t+1) = 1 for t ∈ Out(v) and w_v(t) = w_v(t+1) = 0 for t ∈ In(v). By (NZ′) no position is asked to be
both 0 and 1, and the set of prescribed positions is invariant under t ↦ t + M with opposite values. Give every
remaining position the value of the next prescribed position after it. The result is antipodal, and every run
contains a prescribed pair of equal letters, so there is no isolated letter. By construction
d(u, v) ∈ Out(u) ∩ In(v), hence d(u, v) ∈ D(w_u, w_v); in particular D(w_u, w_v) is non-empty, so the words are
distinct. With (TB′) the family is labelable. ∎

(The Boolean projection itself is also in Hamilton's Lean development, `BooleanProjection.lean`:
`bWord_antipodal`, `bWord_no_island`, `bWord_sep`. We give the short argument only to make precise which
necessary conditions the computation uses.)

## Structure of the proof, part I: at most 326 points

Write n₁, n₃, n₅, n₇ for the number of points whose word has 1, 3, 5, 7 flips.

| step | statement | formula | variables / clauses | proof (xz) |
|---|---|---|---|---|
| layer 1 | n₁ ≤ 17 | direct: largest pairwise compatible family of one-flip words | – | – |
| layer 3 | n₃ ≤ 133 | `f3k134.cnf` | 8,444 / 36,342 | 616 MB |
| layer 5 | n₅ ≤ 155 | `f5k156.cnf` | 4,512 / 117,332 | 425 MB |
| layer 7 | n₇ ≤ 23 | `f7k24.cnf` | 5,160 / 61,936 | 251 MB |
| branch A | n₅ ≥ 154 ⇒ n₇ ≤ 22 | `f7k23-154.cnf` | 6,599 / 357,602 | 525 MB |
| branch B | n₅ ≥ 155 ⇒ n₇ ≤ 21 | `half.cnf` | 8,240 / 228,893 | 484 MB |

Hence n₅ + n₇ ≤ max(153 + 23, 154 + 22, 155 + 21) = 176 and N ≤ 17 + 133 + 176 = 326.

**Layer formulas.** "k words of one layer can be chosen": variables are the words; pairs with D(u, v) = ∅ exclude
each other. For each of the 17 cuts t, the words that do not flip at t are distributed into slots by the letters
at t + 1, t + 3, …, t + 17; two words in the same slot are incompatible, every word occupies the same number of
slots, so k chosen words leave a bounded number of empty slots. A rotation of the configuration brings the empty
slots into a position where all prefix counts are below average (cycle lemma), which a sequential counter
enforces. Finally there are **forbidden sets**: for every seed, a small set of words that the verifier itself
proves to be unlabelable, all 68 rotation/reflection images are excluded. For the five-flip layer one first shows
that a labelable family of 156 words avoids 20 of the 38 orbits of words (`verify/orbit5.py`).

**Cross-layer certificates.** A set X of seven-flip words ("anchors") excludes some five-flip words; a weighted
cover of the remaining ones by sets of pairwise incompatible words then bounds, by an integer computation, how
many five-flip words can coexist with X. If this bound is below the assumed size of the five-flip layer, X and
its images become forbidden sets of the seven-flip layer. Branch A uses 571 such certificates (bound below 154),
branch B uses 993 of them together with branching trees (bound below 155).

**Seven-layer trees (branch B).** 242 trees of the same kind inside the seven-flip layer show that certain pairs
of words cannot lie in a family of 22 seven-flip words; tree i may quote only the pairs established by trees
1, …, i − 1. The final formula breaks the half-turn symmetry lexicographically.

Each module in `verify/` starts with a precise description of the certificates it checks and of the argument
that makes them sound.

## Structure of the proof, part II: at most 323 points

Five statements, one per value g = 151, …, 155 of a lower bound for the five-flip layer:

| statement | recorded stages | eliminations replayed | variables / clauses of the formula | proof (xz) |
|---|---|---|---|---|
| n₅ ≥ 151 ⇒ n₇ ≤ 22 | 1 | 3,025 | 6,802 / 605,834 | 7.5 MB |
| n₅ ≥ 152 ⇒ n₇ ≤ 21 | 4 | 2,469 | 8,240 / 2,326,812 | 78 MB |
| n₅ ≥ 153 ⇒ n₇ ≤ 20 | 10 | 2,205 | 9,680 / 1,211,990 | 23 MB |
| n₅ ≥ 154 ⇒ n₇ ≤ 19 | 5 | 2,172 | 11,117 / 2,039,072 | 38 MB |
| n₅ ≥ 155 ⇒ n₇ ≤ 18 | 6 | 2,320 | 12,557 / 1,363,734 | 2.2 MB |

If n₅ ≤ 150 then n₅ + n₇ ≤ 150 + 23; otherwise the statement for g = n₅ applies (n₅ ≤ 155 by part I). In every
case n₅ + n₇ ≤ 173, hence N ≤ 17 + 133 + 173 = 323.

Fix g, put K = 174 − g, and suppose a configuration has n₅ ≥ g and a seven-flip layer L with |L| ≥ K, with its
true directions d. Part I constrained L by forbidden sets only. Part II also keeps, for every ordered pair
(i, j) of seven-flip words, the set R[i][j] ⊆ D(i, j) of directions that are still possible for d(i, j), and
shrinks it step by step. Everything below is a statement about every such L, and all statements are closed under
the 68 rotations and reflections (a direction moves along with the words).

* **Seeds and covers** as in part I give forbidden sets: a cover with anchors X is used when its bound is below
  g. A second kind of cover lets the anchors exclude five-flip words jointly, and lets two five-flip words of a
  row be incompatible only in the presence of the anchors.
* **Fixed-direction covers.** The same computation with two anchors x, y and the direction d(x, y) = k pinned:
  if fewer than g five-flip words fit, k is removed from R[x][y].
* **Eliminations.** Pin d(i, j) = k. A word x can accompany i and j only if {i, j, x} survives short-arc
  filtering on the current table, and two such words can occur together only if {i, j, x, y} does; forbidden
  sets remove further vertices and edges. If an exact search shows that this graph has no clique of K − 2 words
  (still respecting the forbidden triples and quadruples), then d(i, j) ≠ k, and k is removed from R[i][j].
* **Projections and local facts.** If with d(i, j) = k and a third word x fixed there is no room for K − 3
  further words, and this holds for every k left in R[i][j], then {i, j, x} is forbidden. If it holds for some
  k only, one records the *local fact* "if x is present then d(i, j) ≠ k"; later filterings of a family that
  contains x may use it.
* **The formula** says: K seven-flip words can be chosen (the slot encoding and the half-turn symmetry break
  of part I), no forbidden set is chosen, no pair with empty R, and no triple that fails filtering under the
  final table. Its unsatisfiability contradicts |L| ≥ K.

`run_324.py` does not trust the recorded chain. It re-computes every cover (4,280 of them, and 2,207 with a
pinned direction) once and lets the cost decide which statements may use it; it replays every elimination,
every projection and every local fact with its own search (`verify/dirkern.c`), compares the direction table
after each stage with the recorded SHA-256, and finally matches each clause of each formula with the generic
encoding (rebuilt), the symmetry break, or one of the facts it has established itself. Clauses are accepted only
if justified, so the published formulas need not be, and are not, rebuilt byte for byte here. The formulas are
in the certificate archive (`data324/b*/input.cnf.xz`).

## Structure of the proof, part III: at most 322 points

Six statements, for g = 150, …, 155 and with one word less in the seven-flip layer than in part II:

| statement | recorded stages | eliminations replayed | variables / clauses of the formula | proof (xz) |
|---|---|---|---|---|
| n₅ ≥ 150 ⇒ n₇ ≤ 22 | 1 | 2,792 | 6,802 / 823,196 | 5.6 MB |
| n₅ ≥ 151 ⇒ n₇ ≤ 21 | 5 | 2,514 | 8,240 / 909,216 | 9.7 MB |
| n₅ ≥ 152 ⇒ n₇ ≤ 20 | 8 | 2,082 | 9,680 / 1,103,224 | 18 MB |
| n₅ ≥ 153 ⇒ n₇ ≤ 19 | 17 | 1,804 | 11,117 / 1,022,370 | 8.7 MB |
| n₅ ≥ 154 ⇒ n₇ ≤ 18 | 12 | 1,604 | 12,557 / 1,207,776 | 19 MB |
| n₅ ≥ 155 ⇒ n₇ ≤ 17 | 7 | 1,537 | 13,993 / 1,027,980 | 9.5 MB |

If n₅ ≤ 149 then n₅ + n₇ ≤ 149 + 23; otherwise the statement for g = n₅ applies. In every case n₅ + n₇ ≤ 172,
hence N ≤ 17 + 133 + 172 = 322.

The setting is that of part II with K = 173 − g. The chains are longer, and three further kinds of steps occur:

* **Longer forbidden sets inside the searches.** In part II the exact searches respected the forbidden triples
  and quadruples. Where a stage needs it, they now also respect the forbidden sets of 5 to 12 words: once all
  but two words of such a set are chosen, the remaining two cannot both be added.
* **Cross-layer certificates with a pinned direction.** Pin d(i, j) = k. A five-flip word x is excluded if the
  seven-flip words that survive the short-arc filtering together with i, j and x contain no K − 2 words that
  can occur together (the same exact search on the thinned graph; if necessary separately for every possible
  pair of directions from i and from j to x). A weighted cover of the five-flip words that are not excluded
  then bounds the five-flip layer as before; if the bound is below g, k is removed from R[i][j]. There are 981
  such certificates with 609,352 exclusions in total.
* **Sets excluded at a stage.** A set X of four to seven seven-flip words fails the filtering under the
  direction table and the local facts reached at some stage; or X excludes five-flip words in this way and a
  cover of the others gives a bound below g. From that stage on X is a forbidden set (452 certificates, all in
  the statement for g = 153).

The pool of part III has 10,018 seeds, 8,802 covers and 2,052 covers with a pinned direction. As in part II the
verifier re-computes all of them, replays every search, reproduces the recorded direction table after each of
the 50 stages, and accepts a clause of a formula only if it has established the corresponding fact itself.

## Structure of the proof, part IV: at most 321 points

One statement, which involves only the three-flip and the five-flip layer:

> (∗) A labelable family with 133 three-flip words contains at most 147 five-flip words.

If n₃ = 133 this gives N ≤ 17 + 133 + 147 + 23 = 320; if n₃ ≤ 132 then N ≤ 17 + 132 + 172 = 321 by part III.
So N ≤ 321, and a configuration with 321 points, if there is one, has n₁ = 17, n₃ = 132 and n₅ + n₇ = 172.
(The number 147 is what the layer-by-layer conjecture predicts for the five-flip layer; without the hypothesis
on the three-flip layer we only know 155.)

**Symmetries.** Let s be one of the 68 maps w ↦ w(· + r) or w ↦ w(33 − · − r) on words. There is a
distance-preserving bijection g of Z₃₄ that commutes with t ↦ t + 17 and satisfies D(s(u), s(v)) = g(D(u, v))
for all words u, v (g(t) = t − r, respectively g(t) = 32 − t − r; `run_322.py` checks this for every word of
the two layers). If d is a labelling of a family, then d′(s(u), s(v)) = g(d(u, v)) is a labelling of its image.
So the image of a labelable family is labelable, and the image of a set that is not labelable is not labelable.

**Short-arc filtering.** As in the earlier parts: start from the candidate sets D(x, y) and delete a candidate
of (x, y) whenever, for some third word z, it lies on no short arc between a candidate of (x, z) and a
candidate of (z, y). A labelling only uses candidates that are never deleted, so a family in which some
candidate set becomes empty is not labelable. Part IV uses no other test for "not labelable".

The certificate (`data322/`) has three ingredients.

* **Seeds.** 823 sets of 4 to 33 three-flip words that fail the filtering. With their images under the 68
  symmetries these are 55,862 sets; the verifier filters every image itself.
* **Four groups.** Four sets G of three-flip words (113, 114, 95 and 114 words), each with
  a list of five-flip words v such that G ∪ {v} fails the filtering (1,074, 476, 458 and 1,074 words), and a list
  of weighted *rows*, a row being a set of pairwise incompatible five-flip words (2,000 to 2,227 rows). Put
  Q = 10⁸, let c(v) be the total weight of the rows through v, and

      cost = (sum of all weights) + Σ max(0, Q − c(v))   over the five-flip words v that are not on the list.

  If a labelable family contains G, the set S of its five-flip words avoids the list and meets every row at most
  once, so |S|·Q ≤ Σ_{v ∈ S} (c(v) + max(0, Q − c(v))) ≤ cost. The four costs are 14,700,001,185,
  14,700,001,584, 14,700,001,699 and 14,700,001,162, all below 148·Q, so |S| ≤ 147. Hence a labelable family
  with at least 148 five-flip words contains none of the four groups and none of their images (204 distinct
  sets). The verifier re-checks the lists, the rows and the cost for each of the 4 × 68 images directly.
* **A formula.** The 884 three-flip words are partitioned in two ways into 136 classes of pairwise
  incompatible words. A labelable family has at most one word in each class, so if it has 133 three-flip words,
  exactly three classes of each partition are empty. The formula has one variable per three-flip word
  ("the word is in the family") and four per class ("the class is empty", "at least r of the classes up to this
  one are empty" for r = 1, 2, 3), and the following clauses: the 9,112 incompatible pairs; the 55,862 seed
  images and the 204 group images, each as "not all of these words"; 3,932 clauses that hold by the meaning of
  the class variables when each partition has exactly three empty classes; and one clause N saying that one of
  eight named classes of the first partition is empty. It has 1,972 variables and 69,111 clauses and is
  unsatisfiable (LRAT proof with 1,779,537 steps, 1.5 GB, 326 MB compressed).

*Proof of (∗).* Suppose a labelable family F has 133 three-flip words and at least 148 five-flip words. Discard
its words of the other two layers: a subfamily of a labelable family is labelable. The
rotations by an even number of steps permute the classes of the first partition, and every class is moved onto
one of the eight named classes by one of them (checked by the verifier). Take a class of the first partition
that contains no word of F and rotate F so that this class becomes a named one. The rotated family is labelable
and has the same numbers of words in each layer. Its three-flip words, with the class variables set according
to their meaning, satisfy every clause: no incompatible pair and no seed image is contained in a labelable
family, no group image is contained in one with 148 five-flip words, the class clauses hold because exactly
three classes of each partition are empty, and N holds by the choice of the rotation. This contradicts the
unsatisfiability of the formula. ∎

No clause mentions a five-flip word: the five-flip layer enters only through the four groups.

## Formulas and proofs

SHA-256 of the formulas (the first five are rebuilt by `run_all.py`, the others are shipped and audited by
`run_324.py`, `run_323.py` and `run_322.py`) and of the proof files in the releases:

| formula | SHA-256 of the `.cnf` | SHA-256 of the `.lrat.xz` |
|---|---|---|
| `f3k134` | `3531c405a014b8096df20b3e8493ab1eea73388b96e19125be414ff6b1059876` | `3f73f11064c4fd336370e6ce4dcf7f1e42ecd6395cfa8404be09574ea0f4d5e1` |
| `f5k156` | `86a82ce5beaec32b4f5b6474f7d97c5674f05ec65b48ba1026a50afbff8ea916` | `97db2d3830267a04710330d5a963cd569306410c1c78bc83ebb54f3d15356872` |
| `f7k24` | `72cd5071aea3bdd32139ab3ffecc2c5723c29a811c801a18e47faf2745836a84` | `b83366181806fff8cc2d3e5e3b11a1e11f36733a1554a6bea9c1b9fa0c9779f1` |
| `f7k23-154` | `57fecb7a0126d86138d72c69f531f2a8a0584fbb26ee07535e0bc1dedc86674f` | `e7709c2b7be7e9c73744b38d4483fd18357412c2e12ef0c1474258136b89cb29` |
| `half` | `848095a8667c578ce416b348b1997445a4cf9acc0e2de0537a814d45f0d2c580` | `11c8443836e2de8a6b206a4ecd382eac275b7bc670eb3f331baffc73e74c270a` |
| `324-151` (in `data324/b151/input.cnf.xz`) | `ca149cd7612a36c00e529df9d279ba504616d5173396b1c214b4aebe5513b867` | `333deef997e7d86d3cedd8226c35d44430eb7e59347217af200598cd8ebc7ca9` |
| `324-152` (in `data324/b152/input.cnf.xz`) | `f8e93a73e1062b99fa9ab53774709ceefb4634bf075abc6b032c87b59c089dc7` | `126a901110ce18b98b004f8e6542309c6e854ef7c4b31d366b671255e0229f64` |
| `324-153` (in `data324/b153/input.cnf.xz`) | `03ffcdeab5065fe9cbb1c8bb4de256e03b3c0d1eab54ee32a5417f0fcb79f2ae` | `c9f1e9bd31ff3f0182ab457f1e4ae46c946b037ff9c942494f50d8ec51b9816a` |
| `324-154` (in `data324/b154/input.cnf.xz`) | `67a363a22f20c8d6986c64ba473f5245405f7c27057d87fcdd6d49c95c3ed264` | `516fcbac720fef87145ad2b4121f78fb0635011d1fdebea4908fc23bf50ee100` |
| `324-155` (in `data324/b155/input.cnf.xz`) | `bf5837a2fdb3484acb2473932bd21a6f19653d62983bea7eca8c9be9da964187` | `2111b2052e1987ccc6536c7669ae5b1845e0dfe9e999d4acbed051a74b58e10b` |
| `323-150` (in `data323/b150/input.cnf.xz`) | `64856f2525a5ff2f28077c2624ae30457ca4ba2a33b45c9a089d0185cc2562d4` | `f439784c7386d3959acf18a1ebd3967d030f7bb5052b244ded92cc37d7069fd3` |
| `323-151` (in `data323/b151/input.cnf.xz`) | `fa505b8a822016adab941dc5018baf6ed1756094ba6df4761f3232d735261f9e` | `0011bac2041d52665b70bc0844c71a257ef4cd2d9836c7c50579386ed4f0ddf2` |
| `323-152` (in `data323/b152/input.cnf.xz`) | `efd85e580b0cbcf8033977642a783dbdc253353efdd329f2bcd7b0df1d92cc8e` | `d3052c4144f33bc2fbc6d1c5c6e21061e5ff5776159d9bfba33b49a14d5ce74b` |
| `323-153` (in `data323/b153/input.cnf.xz`) | `b2774d3440281138f391854c5f87d804d93b0bedaeeda7da02948a61ea4f2aff` | `b0ba2c7522ec3b11a8f91ac4516357980c0e7e0cfd3031501a08d1f15cef50ec` |
| `323-154` (in `data323/b154/input.cnf.xz`) | `c5a7671bb90ba92f088450b45018f58ca6e50a2a7a1959def3af23a4e9a14c1e` | `bf5f64bb3b310b8a09c0229b9e9a3e207319830caf64a4a058dd4903addd10c9` |
| `323-155` (in `data323/b155/input.cnf.xz`) | `145c8052185839cb023a38a2c3aeddba05cea1099c0895e87ed8092191b5b3a9` | `fcc3a197f8f45591e4b4605af18a7b31000127723dab19134a4a032c5a6440b9` |
| `322-b133` (in `data322/formula.cnf`) | `6ca8d190b0e7f488031a6887961e53f724f288291fd307319669513699edd96d` | `94d128fa419fbf275dc51b8f5a99c88609ed7a7fa59f6f4a8c049e3f0541ebf7` |

The proofs of part I were produced with CaDiCaL 1.9.5 (DRAT) and converted to LRAT with DRAT-trim; those of
parts II, III and IV were written directly in LRAT by CaDiCaL 2.1.2. All of them contain only RUP steps, so the checker needs
nothing beyond unit propagation along the given hints.

## How this was produced, and by whom

* The search for the certificates and the SAT solving were carried out by an AI coding agent (OpenAI Codex)
  working autonomously on the author's computer over several days.
* The verifier in `verify/` was written afterwards by a different AI system (Anthropic's Claude). It treats the
  first agent's output purely as data and does not run any of its code. For part I the encodings were
  re-implemented from a reading of the original generator, so that the formulas come out byte-identical; the test for "these words
  cannot occur together" is a separately written complete search (the original used propagation only), and the
  LRAT checker is separate as well.
* For part II the verifier was written after reading the first agent's own checking programs (which it does not
  run) and follows a different route: all certificates go into one pool and are admitted by their re-computed
  cost, local facts are accumulated over the stages, and the formulas are audited clause by clause instead of
  being regenerated. The recorded direction tables are nevertheless reproduced bit for bit at every stage.
* For part III the same verifier was extended by the three new kinds of steps, again after reading the first
  agent's checking programs for them and without running these. The earlier checks were repeated with the
  extended verifier.
* For part IV the first agent found the seeds, the four groups with their rows and weights, and the proof.
  `run_322.py` and `arc322.c` were written for it by the second system, after reading (not running) the first
  agent's checking programs to learn the file formats and the numbering of the variables. They filter every
  seed image and every group image themselves, with a kernel that is compared with the Python procedure of
  `words.py` in a self-test, and accept a clause of the formula only if they have established the fact behind
  it. As further checks, not part of this repository, the formula was solved again with another solver
  (CaDiCaL 1.5.3) and that proof was checked with a separately written forward RUP checker; and a third
  instance of the second system was asked to break `run_322.py`. It found no way to make it accept damaged
  data (38 attempts) and no gap in the argument, and re-derived the seeds, all group images, the costs, the
  partitions, the clause set and the proof check with programs of its own; its remarks on input handling were
  adopted.
* The author set up and ran both agents and provided the computing time. No human has checked the mathematics
  line by line. This README was written with AI assistance.

## Limitations

* Nothing here is formalised. The result depends on the Lean reduction cited above, on the short argument in
  "From TBConfig to words", and on the correctness of about 3,100 lines of Python and 420 lines of C in `verify/`.
* The two implementations agree on every formula, but they share the mathematical design. An independent
  re-derivation of the encodings from the definitions would be a valuable further check.
* The case N = 321 is not covered. By part IV it would need n₁ = 17, n₃ = 132 and n₅ + n₇ = 172. Work on it
  continues; results will be added here once they have passed the same re-verification.

## Files

```
verify/run_all.py      entry point of part I (layer caps, branches A and B)
verify/words.py        words, the labelability test, the layer encoding
verify/orbit5.py       five-flip layer: the 20 excluded orbits
verify/cross.py        certificates between the seven-flip and five-flip layers
verify/branch_a.py     formula of branch A
verify/branch_b.py     trees and formula of branch B
verify/rup.c           LRAT checker (RUP steps only)
verify/bridge_check.py exhaustive check used in "From TBConfig to words"
verify/tamper_test.py  negative tests for part I
verify/run_324.py      the verifier of parts II and III; run directly it checks part II (the five statements)
verify/run_323.py      entry point of part III (the six statements): run_324.py applied to data323/
verify/dirkern.c       short-arc filtering and exact clique search used by run_324.py
verify/tamper_324.py   negative tests for parts II and III
verify/run_322.py      the verifier of part IV (133 three-flip words allow at most 147 five-flip words)
verify/arc322.c        short-arc filtering used by run_322.py
verify/tamper_322.py   negative tests for part IV
width15/               separate: the layer caps 15, 85, 57, 3 for width 15, with its own README and verifier
fetch.sh, SHA256SUMS   download and integrity check of the release files
```

## Licence and contact

MIT, see `LICENSE`. Corrections are very welcome: please open an issue.

Lucky Niu, December 2026
