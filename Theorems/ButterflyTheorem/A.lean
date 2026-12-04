import Mathlib

/-!
# Butterfly theorem: statement A (Noether)

Source (issue TuriMath/butterfly-theorem#1, Wikipedia "Butterfly theorem", after
R. A. Johnson, *Advanced Euclidean Geometry*, p. 78):

> Let M be the midpoint of a chord PQ of a circle, through which two other chords AB and CD are
> drawn; AD and BC intersect chord PQ at X and Y correspondingly. Then M is the midpoint of XY.
-/

namespace TuriMath.ButterflyTheorem.A

open EuclideanGeometry

/-- The Euclidean plane ℝ². -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- **Butterfly theorem.** Mapping from the source quote, one line each:

* "a circle": `s : EuclideanGeometry.Sphere Plane`, a sphere in the Euclidean plane ℝ²
  (a circle). Its radius is not assumed positive: `P ≠ Q` on `s` forces that.
* "a chord PQ of a circle": `P ∈ s`, `Q ∈ s`, `P ≠ Q`.
* "M the midpoint of PQ": `M = midpoint ℝ P Q`.
* "two other chords AB and CD": `A B C D ∈ s`, `A ≠ B`, `C ≠ D`; "other" = the three lines are
  pairwise different: `line[ℝ, A, B] ≠ line[ℝ, P, Q]`, `line[ℝ, C, D] ≠ line[ℝ, P, Q]`,
  `line[ℝ, A, B] ≠ line[ℝ, C, D]`.
* "through which (M) … are drawn": `M ∈ segment ℝ A B`, `M ∈ segment ℝ C D` (M on the chords
  themselves, i.e. the closed segments).
* "AD … intersect(s) chord PQ at X": `X ∈ line[ℝ, A, D]` and `X ∈ segment ℝ P Q`
  (line AD, chord = closed segment PQ).
* "BC intersect(s) chord PQ at Y": `Y ∈ line[ℝ, B, C]` and `Y ∈ segment ℝ P Q`.
* "Then M is the midpoint of XY": `M = midpoint ℝ X Y`.

Choices: the plane is the concrete `EuclideanSpace ℝ (Fin 2)` (the source is planar geometry);
AD and BC are full lines (the source says only that they meet the chord, not where on AD/BC);
X and Y are any such intersection points (the source names them, so existence is a hypothesis). -/
def Statement : Prop :=
  ∀ (s : Sphere Plane) (P Q M A B C D X Y : Plane),
    P ∈ s → Q ∈ s → P ≠ Q →
    M = midpoint ℝ P Q →
    A ∈ s → B ∈ s → C ∈ s → D ∈ s → A ≠ B → C ≠ D →
    line[ℝ, A, B] ≠ line[ℝ, P, Q] → line[ℝ, C, D] ≠ line[ℝ, P, Q] →
    line[ℝ, A, B] ≠ line[ℝ, C, D] →
    M ∈ segment ℝ A B → M ∈ segment ℝ C D →
    X ∈ line[ℝ, A, D] → X ∈ segment ℝ P Q →
    Y ∈ line[ℝ, B, C] → Y ∈ segment ℝ P Q →
    M = midpoint ℝ X Y

/-! ## Sanity section

All hypotheses of `Statement` hold at once: the unit circle, P = (-1,0), Q = (1,0), M = (0,0),
A = (0,1), B = (0,-1), C = (3/5,4/5), D = (-3/5,-4/5), X = (-1/3,0), Y = (1/3,0). -/

section Sanity

lemma onCircle (x y : ℝ) (h : x ^ 2 + y ^ 2 = 1) :
    (!₂[x, y] : Plane) ∈ (⟨0, 1⟩ : Sphere Plane) := by
  rw [mem_sphere, EuclideanSpace.dist_eq]
  simp [Fin.sum_univ_two, sq_abs, h]

example : ∃ (s : Sphere Plane) (P Q M A B C D X Y : Plane),
    P ∈ s ∧ Q ∈ s ∧ P ≠ Q ∧
    M = midpoint ℝ P Q ∧
    A ∈ s ∧ B ∈ s ∧ C ∈ s ∧ D ∈ s ∧ A ≠ B ∧ C ≠ D ∧
    line[ℝ, A, B] ≠ line[ℝ, P, Q] ∧ line[ℝ, C, D] ≠ line[ℝ, P, Q] ∧
    line[ℝ, A, B] ≠ line[ℝ, C, D] ∧
    M ∈ segment ℝ A B ∧ M ∈ segment ℝ C D ∧
    X ∈ line[ℝ, A, D] ∧ X ∈ segment ℝ P Q ∧
    Y ∈ line[ℝ, B, C] ∧ Y ∈ segment ℝ P Q := by
  refine ⟨⟨0, 1⟩, !₂[-1, 0], !₂[1, 0], !₂[0, 0], !₂[0, 1], !₂[0, -1], !₂[3/5, 4/5],
    !₂[-3/5, -4/5], !₂[-1/3, 0], !₂[1/3, 0], ?_⟩
  refine ⟨onCircle _ _ (by norm_num), onCircle _ _ (by norm_num), ?_, ?_,
    onCircle _ _ (by norm_num), onCircle _ _ (by norm_num), onCircle _ _ (by norm_num),
    onCircle _ _ (by norm_num), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- P ≠ Q, M = midpoint, A ≠ B, C ≠ D
  · intro h; have := congrArg (· 0) h; norm_num at this
  · ext i; fin_cases i <;> simp [midpoint_eq_smul_add]
  · intro h; have := congrArg (· 1) h; norm_num at this
  · intro h; have := congrArg (· 0) h; norm_num at this
  -- the three lines are pairwise different
  · intro h
    have hP := h ▸ left_mem_affineSpan_pair ℝ (!₂[-1, 0] : Plane) !₂[1, 0]
    obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hP
    have h0 := congrArg (· 0) hr
    simp [AffineMap.lineMap_apply_module] at h0
  · intro h
    have hP := h ▸ left_mem_affineSpan_pair ℝ (!₂[-1, 0] : Plane) !₂[1, 0]
    obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hP
    have h0 := congrArg (· 0) hr
    have h1 := congrArg (· 1) hr
    simp [AffineMap.lineMap_apply_module] at h0 h1
    linarith
  · intro h
    have hC := h ▸ left_mem_affineSpan_pair ℝ (!₂[3/5, 4/5] : Plane) !₂[-3/5, -4/5]
    obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hC
    have h0 := congrArg (· 0) hr
    norm_num [AffineMap.lineMap_apply_module] at h0
  -- M on both chords
  · refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext i; fin_cases i <;> simp
  · refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext i; fin_cases i <;> simp <;> ring
  -- X on line AD and on chord PQ
  · refine mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨5/9, ?_⟩
    ext i; fin_cases i <;> simp [AffineMap.lineMap_apply_module] <;> norm_num
  · refine ⟨2/3, 1/3, by norm_num, by norm_num, by norm_num, ?_⟩
    ext i; fin_cases i <;> norm_num
  -- Y on line BC and on chord PQ
  · refine mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨5/9, ?_⟩
    ext i; fin_cases i <;> simp [AffineMap.lineMap_apply_module] <;> norm_num
  · refine ⟨1/3, 2/3, by norm_num, by norm_num, by norm_num, ?_⟩
    ext i; fin_cases i <;> norm_num

end Sanity

end TuriMath.ButterflyTheorem.A
