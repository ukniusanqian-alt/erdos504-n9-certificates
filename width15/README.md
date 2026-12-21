# Width 15 (n = 8): the per-layer caps 15, 85, 57, 3 (an independent re-derivation)

**Result (computer-assisted, not formalised).** In the word model of the [main README](../README.md), taken
with M = 15 instead of 17, a labelable family of words with f flips has at most

| f | 1 | 3 | 5 | 7 |
|---|---|---|---|---|
| words | 15 | 85 | **57** | 3 |

**None of these values is new** (see "Where this sits"). This directory is an independent re-derivation: other
programs, another kind of certificate, the four caps checked in one place.

*Correction (21 December 2026).* The first version of this file, published earlier the same day, called the value
57 for the five-flip layer new. That was wrong: it had been proved on 10 December 2026 in Metavert's note, and
again on 12 December in a pull request by `jangsa`. We had overlooked both.

**Consequence.** A width-15 TB configuration has at most 15 + 85 + 57 + 3 = 160 points. Via the Lean reduction
cited in the main README (with n = 8): among any 161 points in the plane there are three with an angle of at
least 157.5°. This statement is not new either.

## Where this sits

For width M = 2m + 1 the conjectured per-layer caps are

> (number of points whose word has f flips) ≤ 2·C(m, f) + C(m−1, f−1)  for every odd f.

They add up to 5·2^(m−2), the conjectured maximum size of a configuration; the conjecture and the data for small
widths are in S. Hiseman's preprint and notes
([`erdos504-sendov-substitution`](https://github.com/SeanHiseman/erdos504-sendov-substitution)), where a
"point of grade c" is a point whose word has c flips. For M = 15 the caps are 15, 85, 57, 3, and the public record
we know of was:

| layer | cap | status |
|---|---|---|
| f = 1 | 15 | slot count (holds for every width) |
| f = 3 | 85 | computer certificate by Hiseman (`cert_15_3.txt`, 6 December 2026); Metavert's note (10 December 2026) |
| f = 5 | 57 | Metavert's note, version 2.0.0 of 10 December 2026 (§4.5 of the note: 3,300 SAT instances, every proof accepted by the formally verified checker `cake_lpr`); a second certificate of 1,850 rows in [pull request #1](https://github.com/SeanHiseman/erdos504-sendov-substitution/pull/1) by `jangsa` to Hiseman's repository (12 December 2026). The slot count alone gives 63 |
| f = 7 | 3 | slot count |

So the per-layer caps were already known for every layer of every width M ≤ 15: this is Theorem 6 of Metavert's
[note](https://github.com/metavert-io/erdos-504/blob/main/note/NOTE.md). (As far as we can tell from the
definitions, its "maximal valid sets of class f" are our words with f flips, and a family "with a cyclic
realisation" is a labelable family.) Our search program reproduces the values for M ≤ 13, but we give
certificates only for M = 15.

What this is **not**. It is not a new result: the four caps and the total 160 (the case D(7)) are in Metavert's
[`erdos-504`](https://github.com/metavert-io/erdos-504), with SAT proofs checked by a formally verified checker,
which is a stronger level of checking than ours. What this directory adds is one more derivation of the five-flip
cap that shares no code and no certificate with the earlier ones: 7,950,786 unlabelable sets from our own search,
and 757 refutations that are solved again and replayed by a small forward RUP checker. It is not a proof of
anything for general n, it is not a Lean proof, and no claim to any prize is made.

We could not read the comment thread of erdosproblems.com/504 automatically. If something relevant is
missing here, please open an issue and we will say so.

## Statement

Let M = 15, P = 30. Words, D(u, v) and *labelable* are defined exactly as in the main README (section "The word
model") with 17 and 34 replaced by 15 and 30. For a word w, *cut* t is a *flip* of w if w(t) ≠ w(t+1). Since
w(t+M) = 1 − w(t), a word flips at t if and only if it flips at t + M, so cuts are read modulo M and "w has f
flips" refers to the cuts 0, …, M−1. A word has no isolated letter exactly if no two of its flips are at
cyclically adjacent cuts; f is odd, so f ∈ {1, 3, 5, 7}. The layers with 1, 3, 5, 7 flips have 30, 550, 756, 30
words. Within a layer the words are numbered 0, 1, 2, … by increasing value of the number with binary digits
w(14)…w(1)w(0).

**Theorem.** A labelable family of f-flip words of width 15 has at most 15, 85, 57, 3 words for f = 1, 3, 5, 7.
The families in `layer3/witness.json` and `layer5/witness.json` have 85 and 57 words and are labelable.

**Corollary.** A `TBConfig N 15` has N ≤ 160. (The passage from a TBConfig to words in the main README works for
every odd M; its finite part for M = 15 is `python3 ../verify/bridge_check.py 15`. The words obtained there form
a labelable family, hence so do the words with a given number of flips.)

## Verifying

Requirements: Linux or macOS, Python ≥ 3.8 with [`python-sat`](https://pysathq.github.io/)
(`pip install python-sat`), a C compiler, about 3.5 GB of free disk (the unpacked core table and one temporary
formula of 236 MB per worker). The three-flip layer needs a minute and little memory. The five-flip layer needs
about 5 GB of RAM per worker and about five hours with 10 workers. In `events` the SAT solver only *generates* proofs, which
are then checked (see below); its answers are taken on trust only in `sanity` and `tamper.py`, which are tests
and not part of the proof.

```sh
cd width15
cc -O2 -o drup drup.c
cc -O2 -o corecheck corecheck.c
python3 verify.py count 15 1       # 15
python3 verify.py count 15 7       # 3
python3 verify.py layer3 all       # 85: witness, cores, sanity, one refutation
python3 verify.py layer5 witness   # 57 from below
python3 verify.py layer5 cores     # 7,950,786 unlabelable sets, half a minute
python3 verify.py layer5 sanity    # two minutes
python3 verify.py layer5 events 10 # 57 from above: 757 refutations
python3 tamper.py                  # optional: negative tests
```

Expected output of `count` and last lines of the others (the `UPPER BOUND` lines continue with the number of
events checked in this run and the elapsed time):

```
COUNT: width 15, 1 flips: 30 words, 210 slots (14 per cut), every word in 14 of them, at most one word per slot: at most 15 pairwise compatible words
COUNT: width 15, 7 flips: 30 words, 30 slots (2 per cut), every word in 8 of them, at most one word per slot: at most 3 pairwise compatible words
UPPER BOUND VERIFIED: all 1 refutations checked by drup (1 in this run, 0 in earlier runs); no labelable family of 86 words in this layer, given that this cores.txt has passed `cores`
LOWER BOUND VERIFIED: 57 words of the layer (M=15, 5 flips) with a valid labelling
ALL CORES VERIFIED
SANITY OK: none of the 7950786 cores lies inside any of the 60 images of the witness; 4 of the images satisfy the slot encoding for target 57
UPPER BOUND VERIFIED: all 757 refutations checked by drup (757 in this run, 0 in earlier runs); no labelable family of 58 words in this layer, given that this cores.txt has passed `cores`
TAMPER TESTS PASSED
```

`events` appends one line per event to `results.txt` in the layer directory, so it can be interrupted and
resumed. A line is reused only if it carries the tag of the present formula and order; lines made for other data
are ignored, and the last line of the output says how many events were checked in the present run. The records
of our own runs are shipped under another name, `results.our-run.txt`, and are not read by the program.
`cores` and `events` print the SHA-256 of the `cores.txt` they used; it must be

```
layer3/cores.txt   e0bb4b1f8d67bf284523e4d74eefaca94ae0381ed0b745cec48720076d889419
layer5/cores.txt   50bb216d9aea96af299a2fbc0baaf8015822c4534abfc502fc15917055e739f3
```

## What is checked, and why it proves the theorem

**Cores.** `cores.txt` lists sets of words (1,740 sets for three flips; 7,950,786 sets of 3 to 15 words for five
flips, shipped as `cores.txt.xz`). `corecheck.c` shows for each of them that it is not labelable, by the following
filtering and nothing else. Keep candidate sets C(x, y) ⊆ D(x, y). Remove a value a from C(x, y) if
a + 15 ∉ C(y, x), or if for some third word z there are no b ∈ C(x, z), c ∈ C(z, y) with a on a shortest arc from
b to c. A labelling d would satisfy d(x, y) ∈ C(x, y) throughout, so if some C(x, y) becomes empty there is no
labelling. (With `-b K` the program confirms this by brute force for all sets of at most K words.)

**Formula.** One Boolean variable per word of the layer ("the word is in the family"), and

* (a) *pairs*: not both u and v, whenever D(u, v) = ∅;
* (b) *slots*: the encoding of "at least T words" described below, with T = 86 resp. 58;
* (c) *cores*: not all words of the set, for every line of `cores.txt`.

| | words | pair clauses | slot clauses | auxiliary variables | cores |
|---|---|---|---|---|---|
| f = 3, T = 86 | 550 | 5,410 | 27,984 | 10,710 | 1,740 |
| f = 5, T = 58 | 756 | 24,756 | 41,894 | 17,217 | 7,950,786 |

**Lemma 1.** If two different words u, v agree at the positions t+1, t+3, …, t+M for some t, then D(u, v) = ∅.

*Proof.* By antipodality they also agree at t+M+1, t+M+3, …, t+2M. Since M is odd, these are the positions t+o
with o odd, 1 ≤ o ≤ M, and t+e with e even, M+1 ≤ e ≤ 2M. Of any two cyclically consecutive positions t+o,
t+o+1 (0 ≤ o < 2M) one is of this kind: the odd one if o < M, the even one if o ≥ M (for o = 0 note 0 ≡ 2M). But
s ∈ D(u, v) requires u = 1 and v = 0 at both s and s+1. ∎

*Slots.* For a cut t at which w does not flip, the slot of w at t is the pair (t, letters of w at t+1, t+3, …,
t+M). A word with f flips lies in exactly M − f slots, one for each cut where it does not flip. By Lemma 1 a
family of pairwise compatible words has at most one word per slot, so k such words leave exactly S − k(M − f)
slots empty, where S is the number of slots. This already gives k ≤ S/(M − f): the *slot count*
(`verify.py count`), which is 15, 87, 63, 3 for f = 1, 3, 5, 7 and settles the first and the last layer. Moreover

> the family has at least T words  ⟺  at most B := S − T(M − f) slots are empty

(S = 1050, B = 18 for f = 3, T = 86; S = 630, B = 50 for f = 5, T = 58).

**Lemma 2 (rotation).** Let F be a labelable family with at most B empty slots. Then some rotation of F is a
labelable family with, for every 0 ≤ t < M, at most ⌊(t+1)·B/M⌋ empty slots at the cuts 0, …, t.

*Proof.* Let (ρ_r w)(s) = w(s + r). Rotation permutes the layer, D(ρ_r u, ρ_r v) = D(u, v) − r and shortest arcs
are rotation invariant, so ρ_r F is labelable. Further, ρ_r w flips at t iff w flips at t + r, and two words lie
in a common slot at cut t + r iff their rotations lie in a common slot at cut t; so ρ_r maps the slots at cut
t + r bijectively onto the slots at cut t, and every cut has the same number of slots (the program asserts this,
too). As every occupied slot holds exactly one word, the number of empty slots of ρ_r F at cut t equals the
number h_{t+r} of empty slots of F at cut t + r (indices mod M). Put g_t = h_t − B/M, so g_0 + … + g_{M−1} ≤ 0, and let
p(j) = g_0 + … + g_{j−1}. Choose r ∈ {0, …, M−1} with p(r) maximal. Then every sum g_r + g_{r+1} + … + g_{r+t}
(indices mod M, 0 ≤ t < M) is at most 0: without wrap-around it equals p(r+t+1) − p(r) ≤ 0 (for r+t+1 = M use
p(M) ≤ 0 = p(0) ≤ p(r)); with wrap-around it equals p(M) − p(r) + p(r+t+1−M) ≤ p(M) ≤ 0. Hence
h_r + … + h_{r+t} ≤ (t+1)·B/M, and the left side is an integer. ∎

*The clauses (b).* Sort the slots by cut, then by letters; let slot j belong to cut t_j and put
c_j = min(j+1, ⌊(t_j+1)·B/M⌋). Variables: hole_j and cur_j[1..c_j]. Clauses: (members of slot j ∨ hole_j);
(¬hole_j ∨ ¬x) for every member x; (¬hole_j ∨ cur_j[1]), or (¬hole_j) if c_j = 0; (¬cur_{j−1}[i] ∨ cur_j[i]);
(¬cur_{j−1}[i] ∨ ¬hole_j ∨ cur_j[i+1]), or (¬cur_{j−1}[i] ∨ ¬hole_j) if i = c_j. If a family has at most
⌊(t+1)·B/M⌋ empty slots at the cuts 0, …, t for every t, then hole_j := "slot j is empty" and cur_j[i] := "at
least i of the slots 0, …, j are empty" satisfy all of them. Only this direction is used.

**Consequence.** If a labelable family with at least T words existed, the rotation given by Lemma 2 would
satisfy (a) because its words are pairwise compatible, (b) by the last paragraph, and (c) because every subfamily
of a labelable family is labelable while no core is. So it suffices to show that the formula is unsatisfiable.

**Events.** `order.txt` lists distinct words w_1, …, w_k of the layer (k = 0 for three flips, k = 756, all
words, for five flips). Event i (1 ≤ i ≤ k) is the statement

> formula ∧ ¬w_1 ∧ … ∧ ¬w_{i−1} ∧ w_i  is unsatisfiable,

and the last event is "formula ∧ ¬w_1 ∧ … ∧ ¬w_k is unsatisfiable". By induction the formula implies ¬w_i for
all i, and then the last event makes it unsatisfiable. No symmetry is used at this stage: a word and its
complement have separate events.

For each event `verify.py` writes the CNF file, lets CaDiCaL 1.5.3 (through `python-sat`) solve it with proof
logging, and pipes the proof to `drup.c`. This checker replays the proof forwards: a lemma is accepted only if
assuming its negation leads to a conflict by unit propagation on the clauses present at that moment (the clauses
of the file and the lemmas accepted before); deletions are honoured only to save time. An event passes only if
the checker arrives at the empty clause. So the solver is not trusted; it merely has to find a proof again.
The proofs are not shipped (173 GB of text for the five-flip layer). `results.txt` records for every event
the number of conflicts and lemmas, and the size and SHA-256 of the proof that our run produced.

Our run of the five-flip layer (Apple M-series laptop, 10 workers): 300,880,740 conflicts in total,
4 h 58 min of wall time; the hardest event needed 3,712,577 conflicts and a proof of 1,229 MB. With the same
versions (Python 3.12, python-sat 1.9.dev25) the proofs should come out byte for byte the same, so the SHA-256
column can be compared; another solver version gives different but equally valid proofs.

**Lower bounds.** `witness.json` gives the words (as strings w(0)w(1)…w(29)) and a table `direction[x][y]` =
d(x, y) for every ordered pair; `verify.py LAYER witness` checks that the words are distinct words of the layer,
that d(x, y) ∈ D(x, y) and d(y, x) = d(x, y) + 15, and the arc condition for all ordered triples. (For f = 1 and f = 7 the caps 15 and 3 are attained inside the known 160-point configurations; we do not
re-check that here.)

## Where the cores come from

They were found by a search that is not part of the verification: CaDiCaL 1.9.5 with an external propagator
(IPASIR-UP, through `python-sat`) that keeps the currently selected words consistent in the sense of the
filtering above and, when a candidate set becomes empty, hands a minimal inconsistent subfamily to the solver as
a new clause (for four words together with its 60 rotation and reflection images).

*Five flips.* Ten processes eliminated the words one at a time ("no family of 58 words contains w"), sharing the
eliminated words; this took 68 minutes. `layer5/cores.txt` is the union of the clauses of all ten processes,
closed under complementation, together with all 58,920 unlabelable triples of pairwise compatible words.
`order.txt` is the order in which the words were eliminated, each followed by its complement. Sizes:

| words | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| sets | 58,920 | 2,844,330 | 1,025,440 | 1,462,958 | 1,308,822 | 833,578 | 326,620 | 75,640 | 12,526 | 1,732 | 178 | 34 | 8 |

*Three flips.* Here a plain loop suffices (solve, test the model, forbid a minimal unlabelable subfamily and its
images): five such sets with their images (270 sets of 5 to 11 words) and the 1,470 unlabelable triples.

A remark on why the five-flip cap is not a local fact. With the pair clauses alone the slot count is attained:
there are 63 pairwise compatible five-flip words. There are still 63 after forbidding all 58,920 unlabelable
triples, and, according to the search program (this is not re-checked by the verifier), even after forbidding all
6,003,120 minimal unlabelable sets of four words. So the whole step from 63 to 57 is due to obstructions with five
or more words.

## Tests of the checkers

* `drup.c` was run on 385 random unsatisfiable formulas with proofs from three solvers (all accepted), and on the
  same proofs paired with formulas weakened until satisfiable, on a proof consisting of the empty clause alone,
  and on mutated proofs paired with satisfiable formulas (none accepted).
* `tamper.py`: 300 labelable subfamilies of the witness, offered to `corecheck` as cores, are all rejected. The
  proof of an event is rejected when replayed against the formula without the cores or against the formula for
  T − 1 (both satisfiable for the three-flip layer, so rejection is mandatory there), and when cut in half.
* `verify.py LAYER sanity`: no core is contained in the witness family or in any of its 59 other images under
  rotations and reflections (each of these is labelable), and four of the images satisfy the clauses (a), (b) for
  the target T − 1, so the encoding is not vacuous.
* The formulas built by `verify.py` are identical, clause for clause, to those built by the search program, which
  was written separately and earlier.
* Before the run recorded here, two further instances of the same AI system (not humans) were asked to break the
  package. One re-derived Lemma 1 (exhaustively for M ≤ 15), Lemma 2, the slot
  encoding and the induction over the events with its own programs, and re-tested all cores of the three-flip
  layer and a sample of 3,940 of the five-flip layer with its own SAT encoding of labelability. The other
  compared `drup.c` on random formulas with a brute-force satisfiability test and with a naive reference checker
  written from the header comment (2.1 million cases, and 300,000 more after the changes below, with the
  reference adapted to the new rule on variables: no satisfiable formula accepted, no difference of verdict), and `corecheck.c` with independent implementations on about
  485,000 sets (no labelable set accepted). What they found was fixed before the run: `verify.py` reused lines
  of `results.txt` without binding them to the formula and relied on `assert`; `cores.txt` was not restricted
  to digits, spaces and newlines, so two programs could split it differently; a 32-bit counter in `drup.c`
  would wrap after 2^32 clauses (now 64 bits; our formulas have 8 million); `drup.c` let a proof introduce
  variables beyond the header (now an error); `corecheck.c` did not notice a read error.

## How this was produced, and by whom

The search, the checkers, the verification runs and this text were produced by an AI system (Anthropic's Claude)
working on the author's computer; the author set it up and provided the computing time. `verify.py`,
`corecheck.c` and `drup.c` were written after the search and share no code with it, but they come from the same
AI system and follow the same mathematical design. No human has checked the mathematics line by line.

## Limitations

* Nothing here is formalised. The statement rests on the two lemmas above and on about 375 lines of Python
  and 242 lines of C.
* The Corollary also rests on the passage from a TBConfig to words (main README) and, for points in the plane, on
  the Lean reduction cited there, which we did not compile.
* `corecheck` is one-sided: the filtering can only show that a set is *not* labelable. A set on which the
  filtering empties no candidate set is reported as a failure although it may still be unlabelable (this does not
  happen for any line of the two `cores.txt`).
* The same method does not reach the open layer of width 17 (five flips, conjectured cap 147): it stalls at 155,
  the bound already used in the main part of this repository.

## Files

```
verify.py             stand-alone verifier (words, formulas, events, witnesses, slot count)
corecheck.c           checks that every line of a cores.txt is an unlabelable set of words
drup.c                forward RUP checker for the solver's proofs
tamper.py             negative tests
layer3/, layer5/      params.txt ("M f T"), cores.txt or cores.txt.xz, order.txt, witness.json, results.our-run.txt
                      results.our-run.txt has one line per event of our run: index, word (-1 for the last event),
                      conflicts, lemmas, proof bytes, proof SHA-256, solve seconds, check seconds, PASS, tag
SHA256SUMS            checksums of the data files (and of the uncompressed layer5/cores.txt)
```

Lucky Niu, December 2026
