# Finite paths have packing–broadcast threshold 12

The least positive integer k for which every path on n ≥ k vertices fails to admit a packing k-domatic coloring using at most k colors is **12**. This settles Problem 1 in section 5 of Brešar, Ferme and Hu. Their Theorem 3.5 gives the exclusion for k ≥ 12. The Lean proof below independently derives the k = 12 case required for the minimum. [Problem 1](https://arxiv.org/html/2610.03477v1#S5) · [Theorem 3.5](https://arxiv.org/html/2610.03477v1#S3.Thmtheorem5)

## The two parts of the proof

For each positive k < 12, the certificate specifies a radius and a group at every vertex of one path. Lean checks all pairs of equal-radius vertices for strict separation and checks that each vertex lies in the broadcast of each group. For k = 7, 8, 9, 10, 11 the witnesses have 13, 14, 32, 34 and 35 vertices respectively. A single witness excludes each candidate from being the threshold. [Certificates](witnesses.json) · [Lean witness checks](Witnesses.lean)

For k = 12, number vertices from zero. Fix a prefix of length m and a vertex x in its first twelve positions. Choose one centre covering x from each group. Encode a centre to the left of x by its position, and a centre at or to the right of x by its radius. These two kinds of labels are kept separate. A right-hand centre of radius r belongs to the interval [x, x+r], so packing prevents two such centres from using the same label. The twelve groups therefore require at least twelve possible labels.

The prefix determines which left centres cover x. A right radius r is potentially available if x+r ≥ m or if r occurs in the known interval [x, x+r]. Keeping only prefixes that pass this count and the packing check preserves the prefix of **every** legal path. Paths of length exactly twelve have a zero padding entry in the thirteenth position. Only actual vertices 0 through 11 are tested for coverage.

| Prefix length | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Surviving prefixes | 1 | 12 | 22 | 41 | 78 | 113 | 121 | 118 | 118 | 102 | 14 | 5 | 1 | 0 |

Lean proves preservation for arbitrary n ≥ 12 and checks the empty final frontier by kernel reduction. This excludes all such paths and, with the witnesses, proves the minimum. [Universal exclusion](Obstruction.lean) · [Path definitions](Path.lean) · [Main theorem](../PackingDomatic.lean)

## Reproduce

From the repository root, with the pinned Lean toolchain and mathlib available, run:

```sh
sh PackingDomatic/check.sh
```

The script runs the independent Python certificate checker, builds the Lean target, replays its four modules with `leanchecker`, and reports the axioms of the main theorem. The Python check alone uses only the standard library and can be run with `python3 PackingDomatic/verify.py`.
