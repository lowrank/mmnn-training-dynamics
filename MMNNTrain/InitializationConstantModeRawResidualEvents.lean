import MMNNTrain.InitializationConstantModeRawResidualPositive

/-!
The exact residual event left by the rank-one constant covariance route.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

def initializationConstantModeRawCovarianceBadEvent
    (target : RealTrigPolynomial) (n r : ℕ) (a lambda : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  {z | inner ℝ
      (normalizedOutputFeatureCovariance (decodeInitialization z).1 (decodeInitialization z).2
        (residualL2 (decodeInitialization z).1 (decodeInitialization z).2 target.continuous_eval))
      (residualL2 (decodeInitialization z).1 (decodeInitialization z).2 target.continuous_eval) <
      constantModeRelativeCoefficient lambda *
        ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
          target.continuous_eval‖ ^ 2}

def initializationConstantModeRelativeResidualBadEvent
    (target : RealTrigPolynomial) (n r : ℕ) (a lambda : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  {z | (lambda / 4) * ‖a • RealTrigPolynomial.oneL2‖ <
      ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
        target.continuous_eval - a • RealTrigPolynomial.oneL2‖}

/-- Outside the scalar covariance lower tail and the named relative residual
bad event, the positive rank-one raw covariance lower form holds. -/
theorem initializationConstantModeRawCovarianceBadEvent_subset_scalar_union_relative
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0)
    (a lambda : ℝ) (hlambda : 0 < lambda) :
    initializationConstantModeRawCovarianceBadEvent target n r a lambda ⊆
      {z | (n : ℝ) *
          inner ℝ (normalizedOutputFeatureCovariance (decodeInitialization z).1
            (decodeInitialization z).2 RealTrigPolynomial.oneL2) RealTrigPolynomial.oneL2 <
          (n : ℝ) * lambda} ∪
        initializationConstantModeRelativeResidualBadEvent target n r a lambda := by
  intro z hz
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
    have hrelative' : ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
        target.continuous_eval - a • RealTrigPolynomial.oneL2‖ ≤
        (lambda / 4) * ‖a • RealTrigPolynomial.oneL2‖ := by
      exact le_of_not_gt hrelative
    have hgood := normalizedOutputFeatureCovariance_quadratic_lower_of_constantMode_positiveRelative
      hn z a lambda
        (residualL2 (decodeInitialization z).1 (decodeInitialization z).2 target.continuous_eval)
        hmode hlambda hrelative'
    exact (not_lt_of_ge hgood) hz

end

end MMNNTrain
