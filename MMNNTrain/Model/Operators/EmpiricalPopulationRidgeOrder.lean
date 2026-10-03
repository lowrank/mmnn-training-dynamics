import MMNNTrain.Model.Target.TargetParametrixResolventTransfer
import MMNNTrain.Scaffold.OperatorTheory.Ridge.RealHilbertRidgeOrder

/-!
The deterministic order layer in the empirical-to-population ridge argument.

An operator-norm covariance comparison gives the required order between the
two *shifted* quadratic forms.  Passing that order through inversion is kept
as a separate, explicit resolvent-order hypothesis: the available C-star
order API applies directly to complex Hilbert spaces, whereas the MMNN
covariances here act on a real `Lp` space.  Thus this file neither asserts an
empirical concentration estimate nor silently imports a complexification
argument.
-/

namespace MMNNTrain

noncomputable section

/-- An operator-norm covariance error at most `ε ≤ μ / 2` gives the exact
quadratic-form order
`population + (μ / 2) I ≤ empirical + μ I` used before ridge inversion.
No positivity or invertibility is needed for this algebraic shift statement. -/
theorem quadratic_ridge_shift_order_of_opNorm_sub_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (empirical population : E →L[ℝ] E) {ε mu : ℝ}
    (herror : ‖empirical - population‖ ≤ ε) (hsmall : ε ≤ mu / 2)
    (f : E) :
    inner ℝ (population f) f + (mu / 2) * ‖f‖ ^ 2 ≤
      inner ℝ (empirical f) f + mu * ‖f‖ ^ 2 := by
  have hperturb :
      inner ℝ (population f) f - inner ℝ (empirical f) f ≤ ε * ‖f‖ ^ 2 := by
    calc
      inner ℝ (population f) f - inner ℝ (empirical f) f =
          inner ℝ ((population - empirical) f) f := by
        rw [sub_apply, inner_sub_left]
      _ ≤ ‖(population - empirical) f‖ * ‖f‖ := real_inner_le_norm _ _
      _ ≤ (‖population - empirical‖ * ‖f‖) * ‖f‖ := by
        gcongr
        exact (population - empirical).le_opNorm f
      _ = ‖population - empirical‖ * ‖f‖ ^ 2 := by ring
      _ = ‖empirical - population‖ * ‖f‖ ^ 2 := by
        rw [norm_sub_rev]
      _ ≤ ε * ‖f‖ ^ 2 := by
        gcongr
  have hsmall_scaled : ε * ‖f‖ ^ 2 ≤ (mu / 2) * ‖f‖ ^ 2 := by
    exact mul_le_mul_of_nonneg_right hsmall (sq_nonneg ‖f‖)
  linarith [hperturb.trans hsmall_scaled]

/-- The real-Hilbert inverse-order step for two shifted ridge operators.  It
removes the formerly separate empirical-resolvent order hypothesis once the
shifted quadratic order and the two exact resolvent identities are supplied. -/
theorem empirical_resolvent_quadratic_order_of_shift_order
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (populationShift empiricalShift populationResolvent empiricalResolvent : E →L[ℝ] E)
    (hself : IsSelfAdjoint populationShift)
    (hpositive : ∀ u : E, 0 ≤ inner ℝ (populationShift u) u)
    (horder : ∀ u : E,
      inner ℝ (populationShift u) u ≤ inner ℝ (empiricalShift u) u)
    (hpopulationInverse : populationShift * populationResolvent = 1)
    (hempiricalInverse : empiricalShift * empiricalResolvent = 1) :
    ∀ u : E,
      inner ℝ (empiricalResolvent u) u ≤ inner ℝ (populationResolvent u) u := by
  intro u
  exact inner_rightInverse_le_of_quadratic_order
    populationShift empiricalShift populationResolvent empiricalResolvent hself hpositive horder
      hpopulationInverse hempiricalInverse u

/-- If the empirical ridge resolvent is known in quadratic form to be bounded
by the population one, the existing population parametrix calculation gives
the manuscript's empirical resolvent estimate.  The resolvent order, its
positivity, and its two functional-calculus bounds remain explicit inputs. -/
theorem empirical_resolvent_quadratic_le_of_order_and_parametrix_norm
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (C empiricalResolvent populationResolvent : E →L[ℝ] E) {mu : ℝ}
    (hmu : 0 < mu)
    (hresolventOrder : ∀ u : E,
      inner ℝ (empiricalResolvent u) u ≤ inner ℝ (populationResolvent u) u)
    (hself : IsSelfAdjoint populationResolvent)
    (hpositive : ∀ u : E, 0 ≤ inner ℝ (populationResolvent u) u)
    (hrange : ∀ h : E,
      inner ℝ (populationResolvent (C h)) (C h) ≤ inner ℝ (C h) h)
    (hridge : ∀ u : E,
      (mu / 2) * inner ℝ (populationResolvent u) u ≤ ‖u‖ ^ 2)
    (v h remainder : E) (hreconstruct : v = C h + remainder) :
    mu * inner ℝ (empiricalResolvent v) v ≤
      2 * mu * ‖h‖ * (‖v‖ + ‖remainder‖) + 4 * ‖remainder‖ ^ 2 := by
  calc
    mu * inner ℝ (empiricalResolvent v) v ≤
        mu * inner ℝ (populationResolvent v) v := by
      exact mul_le_mul_of_nonneg_left (hresolventOrder v) hmu.le
    _ ≤ 2 * mu * ‖h‖ * (‖v‖ + ‖remainder‖) + 4 * ‖remainder‖ ^ 2 :=
      resolvent_quadratic_le_of_parametrix_norm C populationResolvent hmu hself hpositive
        hrange hridge v h remainder hreconstruct

/-- The empirical parametrix estimate with resolvent order discharged by the
real-Hilbert shifted-inverse lemma. -/
theorem empirical_resolvent_quadratic_le_of_shift_order_and_parametrix_norm
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (C populationShift empiricalShift empiricalResolvent populationResolvent : E →L[ℝ] E)
    {mu : ℝ} (hmu : 0 < mu)
    (hshiftSelf : IsSelfAdjoint populationShift)
    (hshiftPositive : ∀ u : E, 0 ≤ inner ℝ (populationShift u) u)
    (hshiftOrder : ∀ u : E,
      inner ℝ (populationShift u) u ≤ inner ℝ (empiricalShift u) u)
    (hpopulationInverse : populationShift * populationResolvent = 1)
    (hempiricalInverse : empiricalShift * empiricalResolvent = 1)
    (hself : IsSelfAdjoint populationResolvent)
    (hpositive : ∀ u : E, 0 ≤ inner ℝ (populationResolvent u) u)
    (hrange : ∀ h : E,
      inner ℝ (populationResolvent (C h)) (C h) ≤ inner ℝ (C h) h)
    (hridge : ∀ u : E,
      (mu / 2) * inner ℝ (populationResolvent u) u ≤ ‖u‖ ^ 2)
    (v h remainder : E) (hreconstruct : v = C h + remainder) :
    mu * inner ℝ (empiricalResolvent v) v ≤
      2 * mu * ‖h‖ * (‖v‖ + ‖remainder‖) + 4 * ‖remainder‖ ^ 2 := by
  exact empirical_resolvent_quadratic_le_of_order_and_parametrix_norm
    C empiricalResolvent populationResolvent hmu
    (empirical_resolvent_quadratic_order_of_shift_order
      populationShift empiricalShift populationResolvent empiricalResolvent hshiftSelf
        hshiftPositive hshiftOrder hpopulationInverse hempiricalInverse)
    hself hpositive hrange hridge v h remainder hreconstruct

end

end MMNNTrain
