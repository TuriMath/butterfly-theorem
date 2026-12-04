import Mathlib
import Theorems.ButterflyTheorem.A
import Theorems.ButterflyTheorem.B
import Theorems.ButterflyTheorem.Equiv

namespace TuriMath.ButterflyTheorem

/-- The algebraic heart. Put `M` at the origin of the chords: `A = M - s v`, `B = M + (1-s) v`,
`C = M - s' u`, `D = M + (1-s') u`, `X = M + lam e`, `Y = M + mu e`, where `e` is the direction
of `PQ`, and `m = M - O` is perpendicular to `e`. -/
lemma butterfly_core {m0 m1 v0 v1 u0 u1 e0 e1 s s' lam mu : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hs'0 : 0 < s') (hs'1 : s' < 1)
    (hv : 2 * (m0 * v0 + m1 * v1) = (2 * s - 1) * (v0 ^ 2 + v1 ^ 2))
    (hu : 2 * (m0 * u0 + m1 * u1) = (2 * s' - 1) * (u0 ^ 2 + u1 ^ 2))
    (hw : s * (1 - s) * (v0 ^ 2 + v1 ^ 2) = s' * (1 - s') * (u0 ^ 2 + u1 ^ 2))
    (hme : m0 * e0 + m1 * e1 = 0)
    (h1 : ((1 - s') * u0 + s * v0) * (lam * e1 + s * v1)
      - ((1 - s') * u1 + s * v1) * (lam * e0 + s * v0) = 0)
    (h2 : (-s' * u0 - (1 - s) * v0) * (mu * e1 - (1 - s) * v1)
      - (-s' * u1 - (1 - s) * v1) * (mu * e0 - (1 - s) * v0) = 0)
    (hc : v0 * u1 - v1 * u0 ≠ 0) : lam + mu = 0 := by
  set a := v0 * e1 - v1 * e0 with ha
  set b := u0 * e1 - u1 * e0 with hb
  set c := v0 * u1 - v1 * u0 with hcdef
  set V := v0 ^ 2 + v1 ^ 2 with hV
  set U := u0 ^ 2 + u1 ^ 2 with hU
  have eq1 : lam * ((1 - s') * b + s * a) = s * (1 - s') * c := by
    rw [ha, hb, hcdef]; linear_combination h1
  have eq2 : mu * (s' * b + (1 - s) * a) = -(s' * (1 - s) * c) := by
    rw [ha, hb, hcdef]; linear_combination -h2
  have hmix : (m0 * v0 + m1 * v1) * b = (m0 * u0 + m1 * u1) * a := by
    rw [ha, hb]; linear_combination (-c) * hme
  have hmix2 : (2 * s - 1) * V * b = (2 * s' - 1) * U * a := by
    linear_combination (-b) * hv + a * hu + 2 * hmix
  have hV0 : V ≠ 0 := by
    intro h
    apply hc
    obtain ⟨h0, h1'⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp h
    have h0 := pow_eq_zero_iff (two_ne_zero) |>.mp h0
    have h1' := pow_eq_zero_iff (two_ne_zero) |>.mp h1'
    rw [hcdef, h0, h1']; ring
  have hU0 : U ≠ 0 := by
    intro h
    apply hc
    obtain ⟨h0, h1'⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp h
    have h0 := pow_eq_zero_iff (two_ne_zero) |>.mp h0
    have h1' := pow_eq_zero_iff (two_ne_zero) |>.mp h1'
    rw [hcdef, h0, h1']; ring
  have hT : s * (1 - s) * (1 - 2 * s') * a - s' * (1 - s') * (1 - 2 * s) * b = 0 := by
    have : (s * (1 - s) * (1 - 2 * s') * a - s' * (1 - s') * (1 - 2 * s) * b) * (U * V) = 0 := by
      linear_combination ((1 - 2 * s') * U * a) * hw + (s' * (1 - s') * U) * hmix2
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h (mul_ne_zero hU0 hV0)
  have hD1 : (1 - s') * b + s * a ≠ 0 := by
    intro h
    rw [h, mul_zero] at eq1
    have : s * (1 - s') * c ≠ 0 :=
      mul_ne_zero (mul_ne_zero hs0.ne' (by linarith)) hc
    exact this eq1.symm
  have hD2 : s' * b + (1 - s) * a ≠ 0 := by
    intro h
    rw [h, mul_zero] at eq2
    have : s' * (1 - s) * c ≠ 0 :=
      mul_ne_zero (mul_ne_zero hs'0.ne' (by linarith)) hc
    exact this (by linarith)
  have : (lam + mu) * (((1 - s') * b + s * a) * (s' * b + (1 - s) * a)) = 0 := by
    linear_combination (s' * b + (1 - s) * a) * eq1 + ((1 - s') * b + s * a) * eq2 + c * hT
  rcases mul_eq_zero.mp this with h | h
  · exact h
  · exact absurd h (mul_ne_zero hD1 hD2)

open EuclideanGeometry in
/-- The butterfly theorem in coordinates (statement B). -/
lemma B_true : B.Statement := by
  intro O r P Q M a b c d X Y hP hQ hPQ hM ha hb hab hc hd hcd hlab hlcd c1 c2 c3
    hXl hXs hYl hYs
  simp only [B.OnCircle] at hP hQ ha hb hc hd
  simp only [B.OnLine, B.cross, Prod.fst_sub, Prod.snd_sub] at hlab hlcd hXl hYl
  simp only [B.cross, Prod.fst_sub, Prod.snd_sub] at c1 c2 c3
  obtain ⟨hM0, hM1⟩ := hM
  have hin : (M.1 - O.1) ^ 2 + (M.2 - O.2) ^ 2 < r ^ 2 := by
    have := mid_inside (P := ofR2 P) (Q := ofR2 Q) (M := ofR2 M) (o0 := O.1) (o1 := O.2)
      (R := r ^ 2) (fun h => hPQ (by simpa using congrArg toR2 h)) (by simpa using hP)
      (by simpa using hQ) (by simpa using hM0) (by simpa using hM1)
    simpa using this
  have hab' : ofR2 a ≠ ofR2 b := fun h => hab (by simpa using congrArg toR2 h)
  have hcd' : ofR2 c ≠ ofR2 d := fun h => hcd (by simpa using congrArg toR2 h)
  obtain ⟨s, hs0, hs1, e10, e11⟩ := between_of_inside (U := ofR2 a) (V := ofR2 b)
    (M := ofR2 M) (o0 := O.1) (o1 := O.2) (R := r ^ 2) hab' (by simpa using ha)
    (by simpa using hb) (by simpa using hlab) (by simpa using hin)
  obtain ⟨s', hs'0, hs'1, e20, e21⟩ := between_of_inside (U := ofR2 c) (V := ofR2 d)
    (M := ofR2 M) (o0 := O.1) (o1 := O.2) (R := r ^ 2) hcd' (by simpa using hc)
    (by simpa using hd) (by simpa using hlcd) (by simpa using hin)
  simp only [ofR2_zero, ofR2_one] at e10 e11 e20 e21
  obtain ⟨tx, -, -, hx0, hx1⟩ := hXs
  obtain ⟨ty, -, -, hy0, hy1⟩ := hYs
  have hw1 : s * (1 - s) * ((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2) = r ^ 2 - ((M.1 - O.1) ^ 2 + (M.2 - O.2) ^ 2) := by
    rw [e10, e11]; linear_combination (1 - s) * ha + s * hb
  have hw2 : s' * (1 - s') * ((d.1 - c.1) ^ 2 + (d.2 - c.2) ^ 2) = r ^ 2 - ((M.1 - O.1) ^ 2 + (M.2 - O.2) ^ 2) := by
    rw [e20, e21]; linear_combination (1 - s') * hc + s' * hd
  have key := butterfly_core (m0 := M.1 - O.1) (m1 := M.2 - O.2) (v0 := b.1 - a.1)
    (v1 := b.2 - a.2) (u0 := d.1 - c.1) (u1 := d.2 - c.2) (e0 := Q.1 - P.1) (e1 := Q.2 - P.2)
    (s := s) (s' := s') (lam := tx - 1 / 2) (mu := ty - 1 / 2) hs0 hs1 hs'0 hs'1
    (by rw [e10, e11]; linear_combination hb - ha)
    (by rw [e20, e21]; linear_combination hd - hc)
    (by linear_combination hw1 - hw2)
    (by rw [hM0, hM1]; linear_combination (hQ - hP) / 2)
    (by
      have f0 : d.1 - a.1 = (1 - s') * (d.1 - c.1) + s * (b.1 - a.1) := by
        linear_combination e10 - e20
      have f1 : d.2 - a.2 = (1 - s') * (d.2 - c.2) + s * (b.2 - a.2) := by
        linear_combination e11 - e21
      have g0 : X.1 - a.1 = (tx - 1 / 2) * (Q.1 - P.1) + s * (b.1 - a.1) := by
        linear_combination hx0 - hM0 + e10
      have g1 : X.2 - a.2 = (tx - 1 / 2) * (Q.2 - P.2) + s * (b.2 - a.2) := by
        linear_combination hx1 - hM1 + e11
      rw [f0, f1, g0, g1] at hXl
      exact hXl)
    (by
      have f0 : c.1 - b.1 = -s' * (d.1 - c.1) - (1 - s) * (b.1 - a.1) := by
        linear_combination e10 - e20
      have f1 : c.2 - b.2 = -s' * (d.2 - c.2) - (1 - s) * (b.2 - a.2) := by
        linear_combination e11 - e21
      have g0 : Y.1 - b.1 = (ty - 1 / 2) * (Q.1 - P.1) - (1 - s) * (b.1 - a.1) := by
        linear_combination hy0 - hM0 + e10
      have g1 : Y.2 - b.2 = (ty - 1 / 2) * (Q.2 - P.2) - (1 - s) * (b.2 - a.2) := by
        linear_combination hy1 - hM1 + e11
      rw [f0, f1, g0, g1] at hYl
      exact hYl)
    c3
  constructor
  · linear_combination hM0 * 1 - hx0 / 2 - hy0 / 2 - (Q.1 - P.1) / 2 * key
  · linear_combination hM1 * 1 - hx1 / 2 - hy1 / 2 - (Q.2 - P.2) / 2 * key

/-- **Butterfly theorem.** -/
theorem main : A.Statement := equiv.mpr B_true

end TuriMath.ButterflyTheorem
