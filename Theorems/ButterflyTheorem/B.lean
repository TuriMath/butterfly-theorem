import Mathlib

/-!
# Butterfly theorem: statement B (Gauss, Formalizer B)

Source (Wikipedia, "Butterfly theorem", after R. A. Johnson, *Advanced Euclidean Geometry*, p. 78):

> Let M be the midpoint of a chord PQ of a circle, through which two other chords AB and CD
> are drawn; AD and BC intersect chord PQ at X and Y correspondingly. Then M is the midpoint
> of XY.

This version is deliberately elementary: points are coordinate pairs in `ℝ × ℝ`, the circle is
the equation `(x - a)² + (y - b)² = r²`, "Z lies on line UV" is the vanishing of the 2D cross
product `(V - U) × (Z - U)`, "Z lies on chord UV" is `Z = U + t (V - U)` with `0 ≤ t ≤ 1`, and
midpoints are written coordinate by coordinate.

## Mapping, source quote → Lean (one line each)

* "a circle"                         → centre `O : ℝ × ℝ`, radius `r : ℝ`; `OnCircle O r Z`.
* "a chord PQ of a circle"           → `OnCircle O r P`, `OnCircle O r Q`, `P ≠ Q`.
* "M be the midpoint of … PQ"        → `IsMidpoint M P Q` (`M.1 = (P.1+Q.1)/2`, `M.2 = (P.2+Q.2)/2`).
* "chords AB and CD"                 → `A, B, C, D` on the circle, `A ≠ B`, `C ≠ D`.
* "through which … are drawn"        → `OnLine A B M` and `OnLine C D M` (M on both chord lines).
* "two other chords"                 → the three lines AB, CD, PQ are pairwise different. All three
                                       pass through M, so this is "pairwise not parallel":
                                       `cross (B - A) (Q - P) ≠ 0`, `cross (D - C) (Q - P) ≠ 0`,
                                       `cross (B - A) (D - C) ≠ 0`.
* "AD … intersect chord PQ at X"     → `OnLine A D X` and `OnSegment P Q X`.
* "BC intersect chord PQ at Y"       → `OnLine B C Y` and `OnSegment P Q Y`.
* "M is the midpoint of XY"          → `IsMidpoint M X Y`.

Note: `A ≠ D` and `B ≠ C` are not assumed; they follow (M is strictly inside the circle, so
`A = D` would put two different chords through the two points A and M). So the degenerate
reading of `OnLine A D X` never actually arises.
-/

namespace TuriMath.ButterflyTheorem.B

/-- The 2D cross product `u × v = u₁ v₂ - u₂ v₁`. -/
def cross (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

/-- `Z` lies on the circle with centre `O` and radius `r`. -/
def OnCircle (O : ℝ × ℝ) (r : ℝ) (Z : ℝ × ℝ) : Prop :=
  (Z.1 - O.1) ^ 2 + (Z.2 - O.2) ^ 2 = r ^ 2

/-- `Z` lies on the line through `U` and `V` (meant for `U ≠ V`). -/
def OnLine (U V Z : ℝ × ℝ) : Prop :=
  cross (V - U) (Z - U) = 0

/-- `Z` lies on the closed segment (chord) from `U` to `V`. -/
def OnSegment (U V Z : ℝ × ℝ) : Prop :=
  ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ Z.1 = U.1 + t * (V.1 - U.1) ∧ Z.2 = U.2 + t * (V.2 - U.2)

/-- `M` is the midpoint of `U` and `V`, coordinate by coordinate. -/
def IsMidpoint (M U V : ℝ × ℝ) : Prop :=
  M.1 = (U.1 + V.1) / 2 ∧ M.2 = (U.2 + V.2) / 2

/-- **Butterfly theorem**, elementary coordinate form. -/
def Statement : Prop :=
  ∀ (O : ℝ × ℝ) (r : ℝ) (P Q M A B C D X Y : ℝ × ℝ),
    OnCircle O r P → OnCircle O r Q → P ≠ Q →
    IsMidpoint M P Q →
    OnCircle O r A → OnCircle O r B → A ≠ B →
    OnCircle O r C → OnCircle O r D → C ≠ D →
    OnLine A B M → OnLine C D M →
    cross (B - A) (Q - P) ≠ 0 → cross (D - C) (Q - P) ≠ 0 → cross (B - A) (D - C) ≠ 0 →
    OnLine A D X → OnSegment P Q X →
    OnLine B C Y → OnSegment P Q Y →
    IsMidpoint M X Y

/-! ## Sanity section

A concrete configuration on the circle `x² + y² = 25²` with integer points, where M is **not**
the centre:
P = (-20, -15), Q = (20, -15), so M = (0, -15);
chord AB with A = (-24, -7), B = (15, -20) (through M: (39, -13) × (24, -8) = -312 + 312 = 0);
chord CD with C = (0, 25), D = (0, -25) (the vertical diameter, through M);
AD meets PQ at X = (-40/3, -15) (t = 1/6), BC meets PQ at Y = (40/3, -15) (t = 5/6).
-/

section Sanity

/-- All hypotheses of `Statement` hold at once in the configuration above. -/
example :
    let O : ℝ × ℝ := (0, 0); let r : ℝ := 25
    let P : ℝ × ℝ := (-20, -15); let Q : ℝ × ℝ := (20, -15); let M : ℝ × ℝ := (0, -15)
    let A : ℝ × ℝ := (-24, -7); let B : ℝ × ℝ := (15, -20)
    let C : ℝ × ℝ := (0, 25); let D : ℝ × ℝ := (0, -25)
    let X : ℝ × ℝ := (-40/3, -15); let Y : ℝ × ℝ := (40/3, -15)
    OnCircle O r P ∧ OnCircle O r Q ∧ P ≠ Q ∧ IsMidpoint M P Q ∧
    OnCircle O r A ∧ OnCircle O r B ∧ A ≠ B ∧
    OnCircle O r C ∧ OnCircle O r D ∧ C ≠ D ∧
    OnLine A B M ∧ OnLine C D M ∧
    cross (B - A) (Q - P) ≠ 0 ∧ cross (D - C) (Q - P) ≠ 0 ∧ cross (B - A) (D - C) ≠ 0 ∧
    OnLine A D X ∧ OnSegment P Q X ∧ OnLine B C Y ∧ OnSegment P Q Y := by
  intro O r P Q M A B C D X Y
  simp only [O, r, P, Q, M, A, B, C, D, X, Y, OnCircle, OnLine, OnSegment, IsMidpoint, cross,
    Prod.fst_sub, Prod.snd_sub, ne_eq, Prod.mk.injEq]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, ⟨1/6, by norm_num⟩, by norm_num,
    ⟨5/6, by norm_num⟩⟩

/-- Concrete check 1: in that configuration the conclusion holds, (-40/3 + 40/3)/2 = 0 and
(-15 + -15)/2 = -15. -/
example : IsMidpoint ((0 : ℝ), (-15 : ℝ)) (-40/3, -15) (40/3, -15) := by
  simp only [IsMidpoint]; norm_num

/-- Concrete check 2: M = centre, diameters. Circle x² + y² = 25, P = (-5,0), Q = (5,0),
A = (3,4), B = (-3,-4), C = (-4,3), D = (4,-3). AD meets y = 0 at X = (25/7, 0), BC at
Y = (-25/7, 0), and (25/7 - 25/7)/2 = 0. -/
example :
    OnLine ((3 : ℝ), (4 : ℝ)) (4, -3) (25/7, 0) ∧ OnSegment ((-5 : ℝ), (0 : ℝ)) (5, 0) (25/7, 0) ∧
    OnLine ((-3 : ℝ), (-4 : ℝ)) (-4, 3) (-25/7, 0) ∧
    OnSegment ((-5 : ℝ), (0 : ℝ)) (5, 0) (-25/7, 0) ∧
    IsMidpoint ((0 : ℝ), (0 : ℝ)) (25/7, 0) (-25/7, 0) := by
  refine ⟨?_, ⟨6/7, ?_⟩, ?_, ⟨1/7, ?_⟩, ?_⟩ <;>
    simp only [OnLine, IsMidpoint, cross, Prod.mk_sub_mk] <;> norm_num

/-- Concrete check 3: the "two other chords" hypothesis is needed for the setup to make sense:
taking AB to be PQ itself makes `cross (B - A) (Q - P) = 0`, so that case is excluded. -/
example : cross (((20 : ℝ), (-15 : ℝ)) - (-20, -15)) ((20, -15) - (-20, -15)) = 0 := by
  simp only [cross, Prod.fst_sub, Prod.snd_sub]; norm_num

end Sanity

end TuriMath.ButterflyTheorem.B
