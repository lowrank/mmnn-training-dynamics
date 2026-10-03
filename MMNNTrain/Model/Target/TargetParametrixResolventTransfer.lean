import MMNNTrain.Model.Target.TargetParametrixRidgeTransfer

/-!
## Mathematical correspondence

Role: Parametrix-to-resolvent proof support.
Mathematical content: An approximate inverse with controlled norm and error gives a bound on the
target resolvent quadratic form.
Lean entry: `resolvent_quadratic_le_of_parametrix_norm`.
Manuscript references (secondary): `lem: readable target parametrix`.
A supporting module is not by itself a proof of the full referenced paper statement.
-/

/-!
The algebraic target-parametrix transfer for a positive resolvent.

The population parametrix and the empirical-to-population resolvent comparison
remain hypotheses.  This file records only the quadratic-form step which uses
an approximate reconstruction by a covariance operator.
-/

namespace MMNNTrain

noncomputable section

/-- A positive self-adjoint resolvent has the elementary two-term quadratic
sum bound used to reassemble independent and deterministic residual pieces. -/
theorem resolvent_quadratic_add_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (R : E →L[ℝ] E) (hself : IsSelfAdjoint R)
    (hpositive : ∀ u : E, 0 ≤ inner ℝ (R u) u) (u w : E) :
    inner ℝ (R (u + w)) (u + w) ≤
      2 * inner ℝ (R u) u + 2 * inner ℝ (R w) w := by
  have hcross (a b : E) : inner ℝ (R a) b = inner ℝ (R b) a := by
    calc
      inner ℝ (R a) b = inner ℝ a (ContinuousLinearMap.adjoint R b) :=
        (ContinuousLinearMap.adjoint_inner_right R a b).symm
      _ = inner ℝ a (R b) := by rw [hself.adjoint_eq]
      _ = inner ℝ (R b) a := real_inner_comm _ _
  have hdiff :
      inner ℝ (R (u - w)) (u - w) =
        inner ℝ (R u) u - 2 * inner ℝ (R u) w + inner ℝ (R w) w := by
    simp only [map_sub, inner_sub_left, inner_sub_right]
    rw [hcross w u]
    ring
  have hnonneg :
      0 ≤ inner ℝ (R u) u - 2 * inner ℝ (R u) w + inner ℝ (R w) w := by
    rw [← hdiff]
    exact hpositive (u - w)
  have hcross_upper : 2 * inner ℝ (R u) w ≤
      inner ℝ (R u) u + inner ℝ (R w) w := by
    linarith
  have hsum :
      inner ℝ (R (u + w)) (u + w) =
        inner ℝ (R u) u + 2 * inner ℝ (R u) w + inner ℝ (R w) w := by
    simp only [map_add, inner_add_left, inner_add_right]
    rw [hcross w u]
    ring
  rw [hsum]
  linarith

/-- An approximate reconstruction `v = C h + r` bounds a positive resolvent
quadratic form once the two required resolvent energy inequalities are known.
For the manuscript's comparison `R = (C + (mu / 2) I)⁻¹`, the hypotheses are
the standard functional-calculus inequalities `C R C ≤ C` and
`(mu / 2) R ≤ I`; no such comparison is asserted here. -/
theorem resolvent_quadratic_le_of_parametrix
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (C R : E →L[ℝ] E) {mu : ℝ} (hmu : 0 < mu)
    (hself : IsSelfAdjoint R) (hpositive : ∀ u : E, 0 ≤ inner ℝ (R u) u)
    (hrange : ∀ h : E, inner ℝ (R (C h)) (C h) ≤ inner ℝ (C h) h)
    (hridge : ∀ u : E, (mu / 2) * inner ℝ (R u) u ≤ ‖u‖ ^ 2)
    (v h remainder : E) (hreconstruct : v = C h + remainder) :
    mu * inner ℝ (R v) v ≤
      2 * mu * inner ℝ (C h) h + 4 * ‖remainder‖ ^ 2 := by
  have hsplit := resolvent_quadratic_add_le R hself hpositive (C h) remainder
  have hscaled :
      mu * inner ℝ (R (C h + remainder)) (C h + remainder) ≤
        mu * (2 * inner ℝ (R (C h)) (C h) +
          2 * inner ℝ (R remainder) remainder) :=
    mul_le_mul_of_nonneg_left hsplit hmu.le
  have hmain :
      mu * inner ℝ (R (C h + remainder)) (C h + remainder) ≤
        2 * mu * inner ℝ (C h) h + 4 * ‖remainder‖ ^ 2 := by
    have hrange_scaled :
        (2 * mu) * inner ℝ (R (C h)) (C h) ≤ (2 * mu) * inner ℝ (C h) h :=
      mul_le_mul_of_nonneg_left (hrange h) (by nlinarith)
    have hridge_scaled :
        4 * ((mu / 2) * inner ℝ (R remainder) remainder) ≤ 4 * ‖remainder‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (hridge remainder) (by norm_num)
    calc
      mu * inner ℝ (R (C h + remainder)) (C h + remainder) ≤
          mu * (2 * inner ℝ (R (C h)) (C h) +
            2 * inner ℝ (R remainder) remainder) := hscaled
      _ = (2 * mu) * inner ℝ (R (C h)) (C h) +
          4 * ((mu / 2) * inner ℝ (R remainder) remainder) := by ring
      _ ≤ (2 * mu) * inner ℝ (C h) h + 4 * ‖remainder‖ ^ 2 := by
        exact add_le_add hrange_scaled hridge_scaled
  rw [hreconstruct]
  exact hmain

/-- The preceding parametrix-resolvent estimate in the norm form used by the
target-ridge bound.  It relies only on the reconstruction identity after the
two resolvent energy hypotheses have been supplied. -/
theorem resolvent_quadratic_le_of_parametrix_norm
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (C R : E →L[ℝ] E) {mu : ℝ} (hmu : 0 < mu)
    (hself : IsSelfAdjoint R) (hpositive : ∀ u : E, 0 ≤ inner ℝ (R u) u)
    (hrange : ∀ h : E, inner ℝ (R (C h)) (C h) ≤ inner ℝ (C h) h)
    (hridge : ∀ u : E, (mu / 2) * inner ℝ (R u) u ≤ ‖u‖ ^ 2)
    (v h remainder : E) (hreconstruct : v = C h + remainder) :
    mu * inner ℝ (R v) v ≤
      2 * mu * ‖h‖ * (‖v‖ + ‖remainder‖) + 4 * ‖remainder‖ ^ 2 := by
  have hCh : C h = v - remainder := by
    calc
      C h = (C h + remainder) - remainder := by module
      _ = v - remainder := by rw [← hreconstruct]
  have henergy : inner ℝ (C h) h ≤ ‖h‖ * (‖v‖ + ‖remainder‖) := by
    calc
      inner ℝ (C h) h ≤ ‖C h‖ * ‖h‖ := real_inner_le_norm _ _
      _ = ‖h‖ * ‖C h‖ := by ring
      _ = ‖h‖ * ‖v - remainder‖ := by rw [hCh]
      _ ≤ ‖h‖ * (‖v‖ + ‖remainder‖) := by
        gcongr
        exact norm_sub_le _ _
  have henergy_scaled :
      2 * mu * inner ℝ (C h) h ≤ 2 * mu * (‖h‖ * (‖v‖ + ‖remainder‖)) :=
    mul_le_mul_of_nonneg_left henergy (by nlinarith)
  calc
    mu * inner ℝ (R v) v ≤
        2 * mu * inner ℝ (C h) h + 4 * ‖remainder‖ ^ 2 :=
      resolvent_quadratic_le_of_parametrix C R hmu hself hpositive hrange hridge
        v h remainder hreconstruct
    _ ≤ 2 * mu * ‖h‖ * (‖v‖ + ‖remainder‖) + 4 * ‖remainder‖ ^ 2 := by
      simpa only [mul_assoc] using add_le_add henergy_scaled (le_refl (4 * ‖remainder‖ ^ 2))

end

end MMNNTrain
