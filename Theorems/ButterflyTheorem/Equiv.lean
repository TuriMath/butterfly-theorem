import Mathlib
import Theorems.ButterflyTheorem.A
import Theorems.ButterflyTheorem.B

namespace TuriMath.ButterflyTheorem

open EuclideanGeometry

/-- Coordinates of a point of `A`'s plane. -/
def toR2 (x : A.Plane) : ℝ × ℝ := (x 0, x 1)

/-- The point of `A`'s plane with given coordinates. -/
def ofR2 (p : ℝ × ℝ) : A.Plane := !₂[p.1, p.2]

@[simp] lemma ofR2_zero (p : ℝ × ℝ) : (ofR2 p) 0 = p.1 := by simp [ofR2]
@[simp] lemma ofR2_one (p : ℝ × ℝ) : (ofR2 p) 1 = p.2 := by simp [ofR2]
@[simp] lemma toR2_fst (x : A.Plane) : (toR2 x).1 = x 0 := rfl
@[simp] lemma toR2_snd (x : A.Plane) : (toR2 x).2 = x 1 := rfl
@[simp] lemma toR2_ofR2 (p : ℝ × ℝ) : toR2 (ofR2 p) = p := by simp [toR2]
@[simp] lemma ofR2_toR2 (x : A.Plane) : ofR2 (toR2 x) = x := by
  ext i; fin_cases i <;> simp

lemma toR2_inj {x y : A.Plane} (h : toR2 x = toR2 y) : x = y := by
  rw [← ofR2_toR2 x, h, ofR2_toR2]

lemma plane_ext {x y : A.Plane} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i; fin_cases i <;> simpa

/-- line membership as a cross product -/
lemma mem_line_iff (p q z : A.Plane) (h : p ≠ q) :
    z ∈ line[ℝ, p, q] ↔
      (q 0 - p 0) * (z 1 - p 1) - (q 1 - p 1) * (z 0 - p 0) = 0 := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    simp [AffineMap.lineMap_apply_module]
    ring
  · intro hc
    by_cases h0 : q 0 - p 0 = 0
    · have h1 : q 1 - p 1 ≠ 0 := by
        intro h1; apply h; exact plane_ext (by linarith) (by linarith)
      refine ⟨(z 1 - p 1) / (q 1 - p 1), ?_⟩
      apply plane_ext
      · simp [AffineMap.lineMap_apply_module]
        rw [h0] at hc
        have : z 0 - p 0 = 0 := by
          have := mul_eq_zero.mp (by linarith : (q 1 - p 1) * (z 0 - p 0) = 0)
          tauto
        have h0' : q 0 = p 0 := by linarith
        rw [h0']; linarith
      · simp [AffineMap.lineMap_apply_module]
        field_simp
        ring
    · refine ⟨(z 0 - p 0) / (q 0 - p 0), ?_⟩
      apply plane_ext
      · simp [AffineMap.lineMap_apply_module]
        field_simp
        ring
      · simp [AffineMap.lineMap_apply_module]
        field_simp
        linear_combination (-1 : ℝ) * hc


lemma parallel_trans {u0 u1 v0 v1 w0 w1 : ℝ} (hu : u0 ≠ 0 ∨ u1 ≠ 0)
    (h1 : u0 * v1 - u1 * v0 = 0) (h2 : u0 * w1 - u1 * w0 = 0) :
    v0 * w1 - v1 * w0 = 0 := by
  rcases hu with hu | hu
  · apply mul_left_cancel₀ hu
    linear_combination v0 * h2 - w0 * h1
  · apply mul_left_cancel₀ hu
    linear_combination v1 * h2 - w1 * h1

lemma ne_coords {P Q : A.Plane} (h : P ≠ Q) : P 0 ≠ Q 0 ∨ P 1 ≠ Q 1 := by
  by_contra hc
  push Not at hc
  exact h (plane_ext hc.1 hc.2)

lemma pos_of_ne {u0 u1 : ℝ} (h : u0 ≠ 0 ∨ u1 ≠ 0) : 0 < u0 ^ 2 + u1 ^ 2 := by
  rcases h with h | h
  · have := sq_pos_of_ne_zero h; positivity
  · have := sq_pos_of_ne_zero h; positivity

/-- the midpoint of a chord is strictly inside the circle -/
lemma mid_inside {P Q M : A.Plane} {o0 o1 R : ℝ} (hne : P ≠ Q)
    (hP : (P 0 - o0) ^ 2 + (P 1 - o1) ^ 2 = R) (hQ : (Q 0 - o0) ^ 2 + (Q 1 - o1) ^ 2 = R)
    (hM0 : M 0 = (P 0 + Q 0) / 2) (hM1 : M 1 = (P 1 + Q 1) / 2) :
    (M 0 - o0) ^ 2 + (M 1 - o1) ^ 2 < R := by
  have h := pos_of_ne (u0 := P 0 - Q 0) (u1 := P 1 - Q 1) (by
    rcases ne_coords hne with h | h
    · left; intro h'; apply h; linarith
    · right; intro h'; apply h; linarith)
  rw [hM0, hM1]
  nlinarith

/-- a point of a chord's line that is strictly inside the circle is strictly between the ends -/
lemma between_of_inside {U V M : A.Plane} {o0 o1 R : ℝ} (hne : U ≠ V)
    (hU : (U 0 - o0) ^ 2 + (U 1 - o1) ^ 2 = R) (hV : (V 0 - o0) ^ 2 + (V 1 - o1) ^ 2 = R)
    (hl : (V 0 - U 0) * (M 1 - U 1) - (V 1 - U 1) * (M 0 - U 0) = 0)
    (hin : (M 0 - o0) ^ 2 + (M 1 - o1) ^ 2 < R) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ M 0 = U 0 + t * (V 0 - U 0) ∧ M 1 = U 1 + t * (V 1 - U 1) := by
  have hnu : 0 < (V 0 - U 0) ^ 2 + (V 1 - U 1) ^ 2 := by
    apply pos_of_ne
    rcases ne_coords hne with h | h
    · left; intro h'; apply h; linarith
    · right; intro h'; apply h; linarith
  set nu := (V 0 - U 0) ^ 2 + (V 1 - U 1) ^ 2 with hnu_def
  set d := (M 0 - U 0) * (V 0 - U 0) + (M 1 - U 1) * (V 1 - U 1) with hd
  have k0 : nu * (M 0 - U 0) = d * (V 0 - U 0) := by
    rw [hnu_def, hd]; linear_combination (-(V 1 - U 1)) * hl
  have k1 : nu * (M 1 - U 1) = d * (V 1 - U 1) := by
    rw [hnu_def, hd]; linear_combination (V 0 - U 0) * hl
  set t := d / nu with ht
  have e0 : M 0 = U 0 + t * (V 0 - U 0) := by
    rw [ht]; field_simp; linear_combination k0
  have e1 : M 1 = U 1 + t * (V 1 - U 1) := by
    rw [ht]; field_simp; linear_combination k1
  have key : (M 0 - o0) ^ 2 + (M 1 - o1) ^ 2 - R = nu * (t * (t - 1)) := by
    rw [e0, e1, hnu_def]
    linear_combination (1 - t) * hU + t * hV
  have hneg : t * (t - 1) < 0 := by
    by_contra h
    push Not at h
    nlinarith [mul_nonneg hnu.le h]
  refine ⟨t, ?_, ?_, e0, e1⟩ <;> nlinarith

lemma line_le_of_parallel {U V U' V' M : A.Plane} (hUV : U ≠ V) (hU'V' : U' ≠ V')
    (hM : (V 0 - U 0) * (M 1 - U 1) - (V 1 - U 1) * (M 0 - U 0) = 0)
    (hM' : (V' 0 - U' 0) * (M 1 - U' 1) - (V' 1 - U' 1) * (M 0 - U' 0) = 0)
    (hpar : (V 0 - U 0) * (V' 1 - U' 1) - (V 1 - U 1) * (V' 0 - U' 0) = 0) :
    line[ℝ, U', V'] ≤ line[ℝ, U, V] := by
  have hvw := parallel_trans (u0 := V' 0 - U' 0) (u1 := V' 1 - U' 1) (v0 := M 0 - U' 0)
    (v1 := M 1 - U' 1) (w0 := V 0 - U 0) (w1 := V 1 - U 1)
    (by
      rcases ne_coords hU'V' with h | h
      · left; intro h'; apply h; linarith
      · right; intro h'; apply h; linarith)
    hM' (by linear_combination -hpar)
  apply affineSpan_pair_le_of_mem_of_mem
  · rw [mem_line_iff _ _ _ hUV]; linear_combination hM + hvw
  · rw [mem_line_iff _ _ _ hUV]; linear_combination hM + hpar + hvw

lemma line_eq_of_parallel {U V U' V' M : A.Plane} (hUV : U ≠ V) (hU'V' : U' ≠ V')
    (hM : (V 0 - U 0) * (M 1 - U 1) - (V 1 - U 1) * (M 0 - U 0) = 0)
    (hM' : (V' 0 - U' 0) * (M 1 - U' 1) - (V' 1 - U' 1) * (M 0 - U' 0) = 0)
    (hpar : (V 0 - U 0) * (V' 1 - U' 1) - (V 1 - U 1) * (V' 0 - U' 0) = 0) :
    line[ℝ, U, V] = line[ℝ, U', V'] :=
  le_antisymm (line_le_of_parallel hU'V' hUV hM' hM (by linear_combination -hpar))
    (line_le_of_parallel hUV hU'V' hM hM' hpar)

lemma cross_of_line_eq {U V U' V' : A.Plane} (h : line[ℝ, U, V] = line[ℝ, U', V'])
    (hU'V' : U' ≠ V') :
    (V 0 - U 0) * (V' 1 - U' 1) - (V 1 - U 1) * (V' 0 - U' 0) = 0 := by
  have h1 : U ∈ line[ℝ, U', V'] := h ▸ left_mem_affineSpan_pair ℝ U V
  have h2 : V ∈ line[ℝ, U', V'] := h ▸ right_mem_affineSpan_pair ℝ U V
  rw [mem_line_iff _ _ _ hU'V'] at h1 h2
  linear_combination h1 - h2

lemma seg_iff {P Q X : A.Plane} :
    X ∈ segment ℝ P Q ↔ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ X 0 = P 0 + t * (Q 0 - P 0) ∧
      X 1 = P 1 + t * (Q 1 - P 1) := by
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨b, hb, by linarith, ?_, ?_⟩
    · simp; have : a = 1 - b := by linarith
      subst this; ring
    · simp; have : a = 1 - b := by linarith
      subst this; ring
  · rintro ⟨t, h0, h1, e0, e1⟩
    refine ⟨1 - t, t, by linarith, h0, by ring, ?_⟩
    apply plane_ext
    · simp [e0]; ring
    · simp [e1]; ring

lemma midpoint_coord (P Q : A.Plane) (i : Fin 2) :
    (midpoint ℝ P Q) i = (P i + Q i) / 2 := by
  simp [midpoint_eq_smul_add]; ring

lemma sphere_coord {s : Sphere A.Plane} {z : A.Plane} (h : z ∈ s) :
    (z 0 - s.center 0) ^ 2 + (z 1 - s.center 1) ^ 2 = s.radius ^ 2 := by
  rw [mem_sphere, EuclideanSpace.dist_eq] at h
  rw [← h, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

lemma mem_sphere_of_coord {c z : A.Plane} {r : ℝ}
    (h : (z 0 - c 0) ^ 2 + (z 1 - c 1) ^ 2 = r ^ 2) : z ∈ (⟨c, |r|⟩ : Sphere A.Plane) := by
  rw [mem_sphere, EuclideanSpace.dist_eq]
  simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs, h]
  exact Real.sqrt_sq_eq_abs r

lemma mem_line_imp {p q z : A.Plane} (h : z ∈ line[ℝ, p, q]) :
    (q 0 - p 0) * (z 1 - p 1) - (q 1 - p 1) * (z 0 - p 0) = 0 := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at h
  obtain ⟨t, rfl⟩ := h
  simp [AffineMap.lineMap_apply_module]
  ring

lemma false_of_concurrent_a {a0 a1 b0 b1 c0 c1 m0 m1 : ℝ} (hm : m0 ≠ a0 ∨ m1 ≠ a1)
    (hab : (b0 - a0) * (m1 - a1) - (b1 - a1) * (m0 - a0) = 0)
    (hcd : (a0 - c0) * (m1 - c1) - (a1 - c1) * (m0 - c0) = 0)
    (hne : (b0 - a0) * (a1 - c1) - (b1 - a1) * (a0 - c0) ≠ 0) : False := by
  apply hne
  have hu : m0 - a0 ≠ 0 ∨ m1 - a1 ≠ 0 := by
    rcases hm with h | h
    · left; intro h'; apply h; linarith
    · right; intro h'; apply h; linarith
  exact parallel_trans hu (by linear_combination -hab) (by linear_combination -hcd)

lemma false_of_concurrent_b {a0 a1 b0 b1 d0 d1 m0 m1 : ℝ} (hm : m0 ≠ b0 ∨ m1 ≠ b1)
    (hab : (b0 - a0) * (m1 - a1) - (b1 - a1) * (m0 - a0) = 0)
    (hcd : (d0 - b0) * (m1 - b1) - (d1 - b1) * (m0 - b0) = 0)
    (hne : (b0 - a0) * (d1 - b1) - (b1 - a1) * (d0 - b0) ≠ 0) : False := by
  apply hne
  have hu : m0 - b0 ≠ 0 ∨ m1 - b1 ≠ 0 := by
    rcases hm with h | h
    · left; intro h'; apply h; linarith
    · right; intro h'; apply h; linarith
  exact parallel_trans hu (by linear_combination -hab) (by linear_combination -hcd)

/-- `B.Statement → A.Statement` -/
lemma B_imp_A (hB : B.Statement) : A.Statement := by
  intro s P Q M a b c d X Y hP hQ hPQ hM ha hb hc hd hab hcd l1 l2 l3 hMab hMcd hX1 hX2 hY1 hY2
  have hPc := sphere_coord hP
  have hQc := sphere_coord hQ
  have hac := sphere_coord ha
  have hbc := sphere_coord hb
  have hcc := sphere_coord hc
  have hdc := sphere_coord hd
  subst hM
  have m0 := midpoint_coord P Q 0
  have m1 := midpoint_coord P Q 1
  set M := midpoint ℝ P Q with hMdef
  have hMPQ : (Q 0 - P 0) * (M 1 - P 1) - (Q 1 - P 1) * (M 0 - P 0) = 0 := by
    rw [m0, m1]; ring
  obtain ⟨t1, -, -, e10, e11⟩ := seg_iff.mp hMab
  obtain ⟨t2, -, -, e20, e21⟩ := seg_iff.mp hMcd
  have hMab' : (b 0 - a 0) * (M 1 - a 1) - (b 1 - a 1) * (M 0 - a 0) = 0 := by
    rw [e10, e11]; ring
  have hMcd' : (d 0 - c 0) * (M 1 - c 1) - (d 1 - c 1) * (M 0 - c 0) = 0 := by
    rw [e20, e21]; ring
  have key := hB (toR2 s.center) s.radius (toR2 P) (toR2 Q) (toR2 M) (toR2 a) (toR2 b)
    (toR2 c) (toR2 d) (toR2 X) (toR2 Y)
    (by simpa [B.OnCircle] using hPc) (by simpa [B.OnCircle] using hQc)
    (fun h => hPQ (toR2_inj h))
    ⟨by simp [m0], by simp [m1]⟩
    (by simpa [B.OnCircle] using hac) (by simpa [B.OnCircle] using hbc)
    (fun h => hab (toR2_inj h))
    (by simpa [B.OnCircle] using hcc) (by simpa [B.OnCircle] using hdc)
    (fun h => hcd (toR2_inj h))
    (by simp only [B.OnLine, B.cross, toR2, Prod.fst_sub, Prod.snd_sub]; exact hMab')
    (by simp only [B.OnLine, B.cross, toR2, Prod.fst_sub, Prod.snd_sub]; exact hMcd')
    (by
      intro h
      apply l1
      refine line_eq_of_parallel hab hPQ hMab' hMPQ ?_
      simpa [B.cross, toR2] using h)
    (by
      intro h
      apply l2
      refine line_eq_of_parallel hcd hPQ hMcd' hMPQ ?_
      simpa [B.cross, toR2] using h)
    (by
      intro h
      apply l3
      refine line_eq_of_parallel hab hcd hMab' hMcd' ?_
      simpa [B.cross, toR2] using h)
    (by
      have := mem_line_imp hX1
      simp only [B.OnLine, B.cross, toR2, Prod.fst_sub, Prod.snd_sub]; exact this)
    (by
      obtain ⟨t, h0, h1, e0, e1⟩ := seg_iff.mp hX2
      exact ⟨t, h0, h1, by simpa using e0, by simpa using e1⟩)
    (by
      have := mem_line_imp hY1
      simp only [B.OnLine, B.cross, toR2, Prod.fst_sub, Prod.snd_sub]; exact this)
    (by
      obtain ⟨t, h0, h1, e0, e1⟩ := seg_iff.mp hY2
      exact ⟨t, h0, h1, by simpa using e0, by simpa using e1⟩)
  obtain ⟨k0, k1⟩ := key
  apply plane_ext
  · rw [midpoint_coord X Y 0]; simpa using k0
  · rw [midpoint_coord X Y 1]; simpa using k1

/-- `A.Statement → B.Statement` -/
lemma A_imp_B (hA : A.Statement) : B.Statement := by
  intro O r P Q M a b c d X Y hP hQ hPQ hM ha hb hab hc hd hcd hlab hlcd c1 c2 c3
    hXl hXs hYl hYs
  simp only [B.OnCircle] at hP hQ ha hb hc hd
  simp only [B.OnLine, B.cross, Prod.fst_sub, Prod.snd_sub] at hlab hlcd hXl hYl
  simp only [B.cross, Prod.fst_sub, Prod.snd_sub] at c1 c2 c3
  obtain ⟨hM0, hM1⟩ := hM
  -- interior point
  have hin : (M.1 - O.1) ^ 2 + (M.2 - O.2) ^ 2 < r ^ 2 := by
    have := mid_inside (P := ofR2 P) (Q := ofR2 Q) (M := ofR2 M) (o0 := O.1) (o1 := O.2)
      (R := r ^ 2) (fun h => hPQ (by simpa using congrArg toR2 h)) (by simpa using hP)
      (by simpa using hQ) (by simpa using hM0) (by simpa using hM1)
    simpa using this
  have hPQ' : ofR2 P ≠ ofR2 Q := fun h => hPQ (by simpa using congrArg toR2 h)
  have hab' : ofR2 a ≠ ofR2 b := fun h => hab (by simpa using congrArg toR2 h)
  have hcd' : ofR2 c ≠ ofR2 d := fun h => hcd (by simpa using congrArg toR2 h)
  have hMPQ : (Q.1 - P.1) * (M.2 - P.2) - (Q.2 - P.2) * (M.1 - P.1) = 0 := by
    rw [hM0, hM1]; ring
  -- M strictly between the ends of both chords
  obtain ⟨t1, ht1, ht1', e10, e11⟩ := between_of_inside (U := ofR2 a) (V := ofR2 b) (M := ofR2 M)
    (o0 := O.1) (o1 := O.2) (R := r ^ 2) hab' (by simpa using ha) (by simpa using hb)
    (by simpa using hlab) (by simpa using hin)
  obtain ⟨t2, ht2, ht2', e20, e21⟩ := between_of_inside (U := ofR2 c) (V := ofR2 d) (M := ofR2 M)
    (o0 := O.1) (o1 := O.2) (R := r ^ 2) hcd' (by simpa using hc) (by simpa using hd)
    (by simpa using hlcd) (by simpa using hin)
  have hmne : ∀ z : ℝ × ℝ, (z.1 - O.1) ^ 2 + (z.2 - O.2) ^ 2 = r ^ 2 →
      M.1 ≠ z.1 ∨ M.2 ≠ z.2 := by
    intro z hz
    by_contra h
    push Not at h
    rw [h.1, h.2] at hin
    linarith
  have had : a ≠ d := by
    intro h
    have hd0 : d.1 = a.1 := by rw [h]
    have hd1 : d.2 = a.2 := by rw [h]
    rw [hd0, hd1] at hlcd c3
    exact false_of_concurrent_a (hmne a ha) hlab hlcd c3
  have hbc : b ≠ c := by
    intro h
    have hc0 : c.1 = b.1 := by rw [h]
    have hc1 : c.2 = b.2 := by rw [h]
    rw [hc0, hc1] at hlcd c3
    exact false_of_concurrent_b (hmne b hb) hlab hlcd c3
  have had' : ofR2 a ≠ ofR2 d := fun h => had (by simpa using congrArg toR2 h)
  have hbc' : ofR2 b ≠ ofR2 c := fun h => hbc (by simpa using congrArg toR2 h)
  have key := hA ⟨ofR2 O, |r|⟩ (ofR2 P) (ofR2 Q) (ofR2 M) (ofR2 a) (ofR2 b) (ofR2 c) (ofR2 d)
    (ofR2 X) (ofR2 Y)
    (mem_sphere_of_coord (by simpa using hP)) (mem_sphere_of_coord (by simpa using hQ)) hPQ'
    (by
      apply plane_ext
      · rw [midpoint_coord]; simpa using hM0
      · rw [midpoint_coord]; simpa using hM1)
    (mem_sphere_of_coord (by simpa using ha)) (mem_sphere_of_coord (by simpa using hb))
    (mem_sphere_of_coord (by simpa using hc)) (mem_sphere_of_coord (by simpa using hd))
    hab' hcd'
    (by
      intro h
      have := cross_of_line_eq h hPQ'
      apply c1; simpa using this)
    (by
      intro h
      have := cross_of_line_eq h hPQ'
      apply c2; simpa using this)
    (by
      intro h
      have := cross_of_line_eq h hcd'
      apply c3; simpa using this)
    (seg_iff.mpr ⟨t1, ht1.le, ht1'.le, e10, e11⟩) (seg_iff.mpr ⟨t2, ht2.le, ht2'.le, e20, e21⟩)
    ((mem_line_iff _ _ _ had').mpr (by simpa using hXl))
    (by
      obtain ⟨t, h0, h1, e0, e1⟩ := hXs
      exact seg_iff.mpr ⟨t, h0, h1, by simpa using e0, by simpa using e1⟩)
    ((mem_line_iff _ _ _ hbc').mpr (by simpa using hYl))
    (by
      obtain ⟨t, h0, h1, e0, e1⟩ := hYs
      exact seg_iff.mpr ⟨t, h0, h1, by simpa using e0, by simpa using e1⟩)
  constructor
  · have := congrArg (fun p : A.Plane => p 0) key
    simpa [midpoint_coord] using this
  · have := congrArg (fun p : A.Plane => p 1) key
    simpa [midpoint_coord] using this

/-- **A ↔ B**: the two independently written statements of the butterfly theorem agree. Each
direction takes the other statement as hypothesis and translates the hypotheses and conclusion
(circle, chords, lines, midpoints) between the abstract and coordinate readings. -/
theorem equiv : A.Statement ↔ B.Statement := ⟨A_imp_B, B_imp_A⟩

end TuriMath.ButterflyTheorem
