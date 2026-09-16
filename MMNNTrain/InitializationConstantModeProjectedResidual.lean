import MMNNTrain.InitializationConstantModeRawResidualEvents

/-!
The canonical, samplewise constant-mode residual projection.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- Orthogonal-coordinate notation for the constant direction in normalized
source `L²`. -/
def constantModeProjection (f : Lp ℝ 2 normalizedIntervalMeasure) :
    Lp ℝ 2 normalizedIntervalMeasure :=
  (inner ℝ f RealTrigPolynomial.oneL2) • RealTrigPolynomial.oneL2

/-- The relative residual failure measured against its own constant-mode
projection, rather than an externally selected scalar. -/
def initializationConstantModeProjectedResidualBadEvent
    (target : RealTrigPolynomial) (n r : ℕ) (lambda : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  {z | (lambda / 4) * ‖constantModeProjection
      (residualL2 (decodeInitialization z).1 (decodeInitialization z).2
        target.continuous_eval)‖ <
    ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
      target.continuous_eval - constantModeProjection
        (residualL2 (decodeInitialization z).1 (decodeInitialization z).2
          target.continuous_eval)‖}

/-- A failure of the raw covariance lower form is covered by insufficient
scalar covariance or failure of the residual's canonical constant projection. -/
theorem initializationConstantModeRawCovarianceBadEvent_subset_scalar_union_projectedResidual
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0)
    (a lambda : ℝ) (hlambda : 0 < lambda) :
    initializationConstantModeRawCovarianceBadEvent target n r a lambda ⊆
      {z | (n : ℝ) *
          inner ℝ (normalizedOutputFeatureCovariance (decodeInitialization z).1
            (decodeInitialization z).2 RealTrigPolynomial.oneL2) RealTrigPolynomial.oneL2 <
          (n : ℝ) * lambda} ∪
        initializationConstantModeProjectedResidualBadEvent target n r lambda := by
  intro z hz
  let f := residualL2 (decodeInitialization z).1 (decodeInitialization z).2
    target.continuous_eval
  by_cases hscalar : (n : ℝ) *
      inner ℝ (normalizedOutputFeatureCovariance (decodeInitialization z).1
        (decodeInitialization z).2 RealTrigPolynomial.oneL2) RealTrigPolynomial.oneL2 <
      (n : ℝ) * lambda
  · exact Or.inl hscalar
  · right
    by_contra hrelative
    have hmode : (n : ℝ) * lambda ≤
        (n : ℝ) * inner ℝ (normalizedOutputFeatureCovariance (decodeInitialization z).1
          (decodeInitialization z).2 RealTrigPolynomial.oneL2) RealTrigPolynomial.oneL2 :=
      le_of_not_gt hscalar
    change ¬ (lambda / 4) * ‖constantModeProjection f‖ <
      ‖f - constantModeProjection f‖ at hrelative
    have hrelative' : ‖f - (inner ℝ f RealTrigPolynomial.oneL2) •
        RealTrigPolynomial.oneL2‖ ≤
        (lambda / 4) * ‖(inner ℝ f RealTrigPolynomial.oneL2) •
          RealTrigPolynomial.oneL2‖ := by
      simpa only [constantModeProjection] using le_of_not_gt hrelative
    have hgood := normalizedOutputFeatureCovariance_quadratic_lower_of_constantMode_positiveRelative
      hn z (inner ℝ f RealTrigPolynomial.oneL2) lambda f hmode hlambda hrelative'
    change inner ℝ
      (normalizedOutputFeatureCovariance (decodeInitialization z).1
        (decodeInitialization z).2 f) f <
        constantModeRelativeCoefficient lambda * ‖f‖ ^ 2 at hz
    exact (not_lt_of_ge hgood) hz

end

end MMNNTrain
