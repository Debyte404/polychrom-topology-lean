# polychrom-topology-lean

Lean 4 + Mathlib proofs for the geometric bounds behind the conservative
candidate grids used by polychrom's topology analysis
(`simplifyPolymer`, `mutualSimplify`, `getLinkingNumber`).

The C++ exact intersection tests are unchanged; the grids only produce
candidate sets that include every **intersecting** segment the distances allow.
These lemmas are the mathematical part of that claim.

## Theorems (`PolychromTopology/Bounds.lean`, 11 total)

| theorem | statement |
|---|---|
| `seg_tri_bound` | For `Lj ≥ 0`: a segment of length ≤ L that meets a triangle whose two edges at `t1` have length ≤ Lj has its start point within `Lj + L` of `t1`. |
| `grid_index_close` | If `|x-y| ≤ c` then the integer cell indices `⌊x/c⌋`, `⌊y/c⌋` differ by at most 1. |
| `grid_index_close_q` | General integer radius: `|x-y| ≤ q·c` implies the cell indices differ by at most `q` (the code's `q = ceil(R/c)`, capped at 2). |
| `grid_query_complete` | In 3D, all three cell indices are within the `{-1,0,1}` neighbourhood, i.e. a 3×3×3 query. |
| `grid_query_complete_q` | The same for a general integer radius `q`. |
| `mem_segment_fst_bounds` | A point on a segment has its first coordinate between the endpoints' first coordinates. |
| `mem_segment_snd_bounds` | The same for the second coordinate. |
| `bbox_overlap_of_inter` | Two intersecting projected segments have overlapping x-ranges. |
| `bbox_overlap_of_inter_snd` | The same for the y-ranges (together: the 2D bbox lemma). |
| `midpoint_edges_le` | Replacing a deleted vertex by its neighbours' midpoint keeps both new incident edges ≤ L when the old edges are ≤ L. |
| `cells_queried_bound` | A query at integer radius `q` touches `2q+1` cells per axis. |

## Scope

Exact real arithmetic: the geometric and data-structure argument, and the
one-deletion step of the sweep invariant. **Not** formalized: floating point,
the C++ implementation, the hash map/overflow engineering, or the
knot-theoretic semantics of the simplification algorithm. The end-to-end
correctness claims remain empirical (differential tests against an exact
reference and brute force).

## Build

```bash
lake exe cache get
lake build
```

Mathlib pin: `v4.37.0-rc2` (`lake-manifest.json`, `lean-toolchain`).
No `sorry`.
