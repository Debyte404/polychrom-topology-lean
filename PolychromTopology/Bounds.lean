import Mathlib

/-!
# Geometric bounds behind polychrom's topology candidate grids

Scope: exact real arithmetic.  These lemmas justify the conservative candidate
filters in `polychrom/__polymer_math.cpp` (see the design note):
the exact intersection routines are unchanged; the grids only produce a
superset of the pairs the distance predicate can accept.

* `seg_tri_bound`: a segment that hits the deletion triangle has its start
  within `Lj + L` of the triangle apex.
* `grid_index_close`, `grid_query_complete`: a uniform grid of cell size `c`
  finds every point within `c` coordinate-wise in a neighbouring cell.
* `bbox_overlap_of_inter`: two intersecting projected segments have
  overlapping axis-aligned bounding boxes.
* `midpoint_edges_le`: replacing a deleted vertex by its neighbours' midpoint
  keeps the two new incident edges no longer than `L`.
-/

open Set
open scoped Real

namespace PolychromTopology

/-- A segment of length `≤ L` that meets a triangle whose two edges at `t1`
have length `≤ Lj` has its start point within `Lj + L` of `t1`. -/
theorem seg_tri_bound
    (a b t1 t2 t3 q : EuclideanSpace ℝ (Fin 3)) {L Lj : ℝ}
    (hLj : 0 ≤ Lj)
    (hq : q ∈ segment ℝ a b)
    (htri : q ∈ convexHull ℝ ({t1, t2, t3} : Set (EuclideanSpace ℝ (Fin 3))))
    (hab : dist a b ≤ L)
    (h12 : dist t1 t2 ≤ Lj)
    (h13 : dist t1 t3 ≤ Lj) :
    dist a t1 ≤ Lj + L := by
  have hq_t1 : dist q t1 ≤ Lj := by
    have hsub : ({t1, t2, t3} : Set (EuclideanSpace ℝ (Fin 3))) ⊆ Metric.closedBall t1 Lj := by
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · simpa [Metric.mem_closedBall] using hLj
      · simpa [Metric.mem_closedBall, dist_comm] using h12
      · simpa [Metric.mem_closedBall, dist_comm] using h13
    have hconv : Convex ℝ (Metric.closedBall t1 Lj) := convex_closedBall t1 Lj
    have hmem : q ∈ Metric.closedBall t1 Lj := convexHull_min hsub hconv htri
    simpa [Metric.mem_closedBall, dist_comm] using hmem
  have haq : dist a q ≤ L := by
    rw [dist_comm]
    rw [segment_eq_image] at hq
    rcases hq with ⟨t, ht, rfl⟩
    have hval : ((1 - t) • a + t • b) - a = t • (b - a) := by module
    rw [dist_eq_norm, hval, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    have hb : ‖b - a‖ = dist b a := by rw [dist_eq_norm]
    rw [hb]
    calc t * dist b a ≤ 1 * dist b a := by gcongr; exact ht.2
      _ = dist b a := one_mul _
      _ = dist a b := dist_comm _ _
      _ ≤ L := hab
  calc dist a t1 ≤ dist a q + dist q t1 := dist_triangle _ _ _
    _ ≤ L + Lj := add_le_add haq hq_t1
    _ = Lj + L := add_comm _ _

/-- One-dimensional grid cell-index completeness. -/
theorem grid_index_close {x y c : ℝ} (hc : 0 < c) (h : |x - y| ≤ c) :
    |⌊x / c⌋ - ⌊y / c⌋| ≤ 1 := by
  have key : ∀ u v : ℝ, |u - v| ≤ 1 → |⌊u⌋ - ⌊v⌋| ≤ 1 := by
    intro u v huv
    have h1 : u - v ≤ 1 := (abs_le.mp huv).2
    have h2 : -(1 : ℝ) ≤ u - v := (abs_le.mp huv).1
    rcases le_total v u with hge | hge
    · have hu : u ≤ v + 1 := by linarith
      have hle : ⌊u⌋ ≤ ⌊v⌋ + 1 := by
        calc ⌊u⌋ ≤ ⌊v + 1⌋ := Int.floor_mono hu
          _ = ⌊v⌋ + 1 := Int.floor_add_one v
      have hge' : ⌊v⌋ ≤ ⌊u⌋ := Int.floor_mono hge
      rw [abs_le]
      constructor <;> omega
    · have hv : v ≤ u + 1 := by linarith
      have hle : ⌊v⌋ ≤ ⌊u⌋ + 1 := by
        calc ⌊v⌋ ≤ ⌊u + 1⌋ := Int.floor_mono hv
          _ = ⌊u⌋ + 1 := Int.floor_add_one u
      have hge' : ⌊u⌋ ≤ ⌊v⌋ := Int.floor_mono hge
      rw [abs_le]
      constructor <;> omega
  have hxy : |x / c - y / c| ≤ 1 := by
    have hsub : x / c - y / c = (x - y) / c := by field_simp
    rw [hsub, abs_div, abs_of_pos hc, div_le_one hc]
    exact h
  exact key (x / c) (y / c) hxy

/-- Three-dimensional grid cell-index completeness: all three indices are in
the `{-1,0,1}` neighbourhood, i.e. the 27-cell query. -/
theorem grid_query_complete {x y : Fin 3 → ℝ} {c : ℝ} (hc : 0 < c)
    (h : ∀ i, |x i - y i| ≤ c) :
    ∀ i, |⌊x i / c⌋ - ⌊y i / c⌋| ≤ 1 :=
  fun i => grid_index_close hc (h i)

/-- General integer-radius grid completeness: a point within `q` cell sizes in
one coordinate is within `q` cells in that coordinate's index.  The production
query uses `q = ceil(R/c)` and falls back above 2. -/
theorem grid_index_close_q {x y c : ℝ} (q : ℕ) (hc : 0 < c)
    (h : |x - y| ≤ (q : ℝ) * c) :
    |⌊x / c⌋ - ⌊y / c⌋| ≤ (q : ℤ) := by
  have key : ∀ u v : ℝ, |u - v| ≤ (q : ℝ) → |⌊u⌋ - ⌊v⌋| ≤ (q : ℤ) := by
    intro u v huv
    have h1 : u - v ≤ (q : ℝ) := (abs_le.mp huv).2
    have h2 : -(q : ℝ) ≤ u - v := (abs_le.mp huv).1
    rcases le_total v u with hge | hge
    · have hu : u ≤ v + (q : ℝ) := by linarith
      have hle : ⌊u⌋ ≤ ⌊v⌋ + (q : ℤ) := by
        calc ⌊u⌋ ≤ ⌊v + (q : ℝ)⌋ := Int.floor_mono hu
          _ = ⌊v⌋ + (q : ℤ) := Int.floor_add_natCast v q
      have hge' : ⌊v⌋ ≤ ⌊u⌋ := Int.floor_mono hge
      rw [abs_le]
      constructor <;> omega
    · have hv : v ≤ u + (q : ℝ) := by linarith
      have hle : ⌊v⌋ ≤ ⌊u⌋ + (q : ℤ) := by
        calc ⌊v⌋ ≤ ⌊u + (q : ℝ)⌋ := Int.floor_mono hv
          _ = ⌊u⌋ + (q : ℤ) := Int.floor_add_natCast u q
      have hge' : ⌊u⌋ ≤ ⌊v⌋ := Int.floor_mono hge
      rw [abs_le]
      constructor <;> omega
  have hxy : |x / c - y / c| ≤ (q : ℝ) := by
    have hsub : x / c - y / c = (x - y) / c := by field_simp
    rw [hsub, abs_div, abs_of_pos hc]
    exact (div_le_iff₀ hc).2 h
  exact key (x / c) (y / c) hxy

/-- 3D version of the general-radius completeness. -/
theorem grid_query_complete_q {x y : Fin 3 → ℝ} {c : ℝ} (q : ℕ) (hc : 0 < c)
    (h : ∀ i, |x i - y i| ≤ (q : ℝ) * c) :
    ∀ i, |⌊x i / c⌋ - ⌊y i / c⌋| ≤ (q : ℤ) :=
  fun i => grid_index_close_q q hc (h i)

/-- The first coordinate of a point on a segment lies between the endpoints'
first coordinates. -/
theorem mem_segment_fst_bounds {a b p : ℝ × ℝ} (hp : p ∈ segment ℝ a b) :
    min a.1 b.1 ≤ p.1 ∧ p.1 ≤ max a.1 b.1 := by
  rw [segment_eq_image] at hp
  rcases hp with ⟨t, ht, rfl⟩
  have hpt : ((1 - t) • a + t • b).1 = (1 - t) * a.1 + t * b.1 := by simp
  constructor
  · rw [hpt]
    nlinarith [ht.1, ht.2, min_le_left a.1 b.1, min_le_right a.1 b.1]
  · rw [hpt]
    nlinarith [ht.1, ht.2, le_max_left a.1 b.1, le_max_right a.1 b.1]

/-- Two intersecting projected segments have overlapping x-ranges. -/
theorem bbox_overlap_of_inter {a b c d p : ℝ × ℝ}
    (hp1 : p ∈ segment ℝ a b) (hp2 : p ∈ segment ℝ c d) :
    min a.1 b.1 ≤ max c.1 d.1 ∧ min c.1 d.1 ≤ max a.1 b.1 := by
  have h1 := mem_segment_fst_bounds hp1
  have h2 := mem_segment_fst_bounds hp2
  constructor <;> linarith

/-- The second coordinate of a point on a segment lies between the endpoints'
second coordinates. -/
theorem mem_segment_snd_bounds {a b p : ℝ × ℝ} (hp : p ∈ segment ℝ a b) :
    min a.2 b.2 ≤ p.2 ∧ p.2 ≤ max a.2 b.2 := by
  rw [segment_eq_image] at hp
  rcases hp with ⟨t, ht, rfl⟩
  have hpt : ((1 - t) • a + t • b).2 = (1 - t) * a.2 + t * b.2 := by simp
  constructor
  · rw [hpt]
    nlinarith [ht.1, ht.2, min_le_left a.2 b.2, min_le_right a.2 b.2]
  · rw [hpt]
    nlinarith [ht.1, ht.2, le_max_left a.2 b.2, le_max_right a.2 b.2]

/-- The y-range half of the 2D bbox necessity lemma. -/
theorem bbox_overlap_of_inter_snd {a b c d p : ℝ × ℝ}
    (hp1 : p ∈ segment ℝ a b) (hp2 : p ∈ segment ℝ c d) :
    min a.2 b.2 ≤ max c.2 d.2 ∧ min c.2 d.2 ≤ max a.2 b.2 := by
  have h1 := mem_segment_snd_bounds hp1
  have h2 := mem_segment_snd_bounds hp2
  constructor <;> linarith

/-- Replacing a deleted vertex `q` by the midpoint of its neighbours `p, r`
keeps both new incident edges no longer than `L`, when the two old edges are
`≤ L`.  This is the one-deletion step of the sweep invariant. -/
theorem midpoint_edges_le {p q r m : EuclideanSpace ℝ (Fin 3)} {L : ℝ}
    (hqp : dist q p ≤ L) (hrq : dist r q ≤ L) (hm : m = midpoint ℝ p r) :
    dist p m ≤ L ∧ dist m r ≤ L := by
  have hpr : dist p r ≤ 2 * L := by
    calc dist p r ≤ dist p q + dist q r := dist_triangle _ _ _
      _ = dist q p + dist r q := by rw [dist_comm p q, dist_comm q r]
      _ ≤ L + L := add_le_add hqp hrq
      _ = 2 * L := by ring
  subst hm
  have hnorm : ‖p - r‖ = dist p r := by rw [dist_eq_norm]
  have hhalf : ‖(⅟2 : ℝ)‖ = 1 / 2 := by norm_num
  constructor
  · rw [dist_eq_norm, left_sub_midpoint, norm_smul, hhalf, hnorm]
    linarith
  · rw [dist_eq_norm, midpoint_sub_right, norm_smul, hhalf, hnorm]
    linarith

/-- The number of cells queried per axis at integer radius `q` is `2q+1`. -/
theorem cells_queried_bound (q : ℕ) :
    (Finset.Icc (-(q : ℤ)) (q : ℤ)).card = 2 * q + 1 := by
  rw [Int.card_Icc]
  have h : (q : ℤ) + 1 - (-(q : ℤ)) = 2 * (q : ℤ) + 1 := by ring
  rw [h]
  omega

end PolychromTopology
