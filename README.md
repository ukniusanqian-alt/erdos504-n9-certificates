# Erdős Problem 504, the case n = 9: every 327 points in the plane determine an angle of at least 160°

**Result (computer-assisted, not formalised).** A width-17 "TB configuration" has at most **326** points.
Together with the Lean reduction of Christopher Hamilton's
[`erdos504-lean`](https://github.com/hamiltoneyeinc/erdos504-lean), this gives:

> Among any 327 distinct points in the plane there are three, x, z, y, with angle ∠xzy ≥ 160° = (1 − 1/9)·π.

Since Szekeres' construction gives, for every ε > 0, 512 points with all angles below 160° + ε, the minimax angle
of [Erdős Problem 504](https://www.erdosproblems.com/504) (Blumenthal's problem) is exactly 160° for every
327 ≤ N ≤ 512.

This repository contains the certificates, the SAT proofs and a small self-contained program that re-checks
all of it from scratch in about two minutes.

## Where this sits

Sendov's formula predicts the value (1 − 1/n)·π for 2^(n−1) + 2^(n−3) < N ≤ 2^n. For n = 9 this is the range
321 ≤ N ≤ 512. The general proof of the lower bound has a known gap, and what is publicly established for n = 9,
as far as we know, is:

| source | all angles < 160° forces | so the value 160° is known for |
|---|---|---|
| `uniformStrideCap` in `erdos504-lean` (Lean) | N ≤ 338 | 339 ≤ N ≤ 512 |
| sweep-rigidity bound in the `advancements-202612` archive of the same repository (written proof) | N ≤ 334 | 335 ≤ N ≤ 512 |
| **this repository** (certificates + SAT proofs) | **N ≤ 326** | **327 ≤ N ≤ 512** |
| conjectured | N ≤ 320 | 321 ≤ N ≤ 512 |

So for n = 9 the cases N = 321, …, 326 remain. This is a finite computation for one value of n. It is **not** a
solution of Erdős Problem 504, it is not a Lean proof, and no claim to any prize is made.

## What exactly is proved, and on what it rests

1. **Geometric reduction (Lean, by C. Hamilton; not re-checked by us).** Theorem `second_band_to_tb` in
   `Erdos504/CrossingPotential.lean` (commit `a0f6c9d`): if every angle of a finite set S ⊂ ℂ is smaller than
   (1 − 1/n)·π, there is a `TBConfig S.card (2n − 1)`. For n = 9 the width is M = 17. We read the statement but
   did not compile that repository.
2. **From a TBConfig to words (elementary, below).** A `TBConfig N 17` yields N distinct binary words of a very
   restricted kind, together with "directions" satisfying a betweenness law. The finite part of this step is
   checked exhaustively by `verify/bridge_check.py`; the rest is a ten-line argument given below.
3. **The finite statement (this repository).** No 327 words can satisfy those conditions. This is what the
   certificates and SAT proofs establish and what `verify/run_all.py` re-checks.

## Verifying

Requirements: Python ≥ 3.8 (standard library only), a C compiler, `curl`, about 3 GB of disk. With the default
12 worker processes the certificate check uses up to 8 GB of RAM; `--jobs 1` needs 2 GB and takes about two
minutes instead of 25 seconds.

```sh
git clone https://github.com/ukniusanqian-alt/erdos504-n9-certificates
cd erdos504-n9-certificates
sh fetch.sh                  # certificates (14 MB) and five proofs (2.4 GB) from the release; checks SHA-256
python3 verify/bridge_check.py
python3 verify/run_all.py
python3 verify/tamper_test.py   # optional: corrupted certificates must be rejected
```

`run_all.py` re-derives every "these words cannot occur together" fact with its own complete search, rebuilds
the five CNF formulas, and feeds each LRAT proof to the checker `verify/rup.c` (80 lines, RUP steps only). On a
12-core laptop the certificates and formulas take about 25 seconds and the five proofs about one minute.
Expected last lines:

```
ALL CHECKS PASSED.
Layers: 17, 133, and (five-flip, seven-flip) in {<=153 & <=23, 154 & <=22, 155 & <=21}: at most 176.
Hence a width-17 configuration has at most 17 + 133 + 176 = 326 points.
```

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

## Structure of the proof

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

## Formulas and proofs

SHA-256 of the formulas (rebuilt by `run_all.py`) and of the proof files in the release:

| formula | SHA-256 of the `.cnf` | SHA-256 of the `.lrat.xz` |
|---|---|---|
| `f3k134` | `3531c405a014b8096df20b3e8493ab1eea73388b96e19125be414ff6b1059876` | `3f73f11064c4fd336370e6ce4dcf7f1e42ecd6395cfa8404be09574ea0f4d5e1` |
| `f5k156` | `86a82ce5beaec32b4f5b6474f7d97c5674f05ec65b48ba1026a50afbff8ea916` | `97db2d3830267a04710330d5a963cd569306410c1c78bc83ebb54f3d15356872` |
| `f7k24` | `72cd5071aea3bdd32139ab3ffecc2c5723c29a811c801a18e47faf2745836a84` | `b83366181806fff8cc2d3e5e3b11a1e11f36733a1554a6bea9c1b9fa0c9779f1` |
| `f7k23-154` | `57fecb7a0126d86138d72c69f531f2a8a0584fbb26ee07535e0bc1dedc86674f` | `e7709c2b7be7e9c73744b38d4483fd18357412c2e12ef0c1474258136b89cb29` |
| `half` | `848095a8667c578ce416b348b1997445a4cf9acc0e2de0537a814d45f0d2c580` | `11c8443836e2de8a6b206a4ecd382eac275b7bc670eb3f331baffc73e74c270a` |

The proofs were produced with CaDiCaL 1.9.5 (DRAT) and converted to LRAT with DRAT-trim. They contain only RUP
steps, so the checker needs nothing beyond unit propagation along the given hints.

## How this was produced, and by whom

* The search for the certificates and the SAT solving were carried out by an AI coding agent (OpenAI Codex)
  working autonomously on the author's computer over several days.
* The verifier in `verify/` was written afterwards by a different AI system (Anthropic's Claude). It treats the
  first agent's output purely as data and does not run any of its code. The encodings were re-implemented from a
  reading of the original generator, so that the formulas come out byte-identical; the test for "these words
  cannot occur together" is a separately written complete search (the original used propagation only), and the
  LRAT checker is separate as well.
* The author set up and ran both agents and provided the computing time. No human has checked the mathematics
  line by line. This README was written with AI assistance.

## Limitations

* Nothing here is formalised. The result depends on the Lean reduction cited above, on the short argument in
  "From TBConfig to words", and on the correctness of about 1,300 lines of Python and 80 lines of C in `verify/`.
* The two implementations agree on every formula, but they share the mathematical design. An independent
  re-derivation of the encodings from the definitions would be a valuable further check.
* The cases N = 321, …, 326 are not covered. Further cases have been computed locally with the same method and
  will be added here once they have passed the same re-verification.

## Files

```
verify/run_all.py      entry point
verify/words.py        words, the labelability test, the layer encoding
verify/orbit5.py       five-flip layer: the 20 excluded orbits
verify/cross.py        certificates between the seven-flip and five-flip layers
verify/branch_a.py     formula of branch A
verify/branch_b.py     trees and formula of branch B
verify/rup.c           LRAT checker (RUP steps only)
verify/bridge_check.py exhaustive check used in "From TBConfig to words"
verify/tamper_test.py  negative tests
fetch.sh, SHA256SUMS   download and integrity check of the release files
```

## Licence and contact

MIT, see `LICENSE`. Corrections are very welcome: please open an issue.

Lucky Niu, December 2026
