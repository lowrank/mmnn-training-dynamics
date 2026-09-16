import MMNNTrain.InitializationConstantModeTargetProjection

/-!
The event-level splice from constant covariance to target projection.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- This canonical target-projection tolerance corresponds to the positive
scalar covariance floor. -/
def constantModeTargetProjectionError (lambda : ℝ) : ℝ := lambda / (4 + lambda)

theorem constantModeTargetProjectionError_budget {lambda : ℝ} (hlambda : 0 < lambda) :
    constantModeTargetProjectionError lambda ≤
      (lambda / 4) * (1 - constantModeTargetProjectionError lambda) := by
  unfold constantModeTargetProjectionError
  have hden : 4 + lambda ≠ 0 := by linarith
  field_simp [hden]
  norm_num

/-- For a constant target space, raw covariance failure is covered by the
scalar covariance failure or failure of the standard target-projection event. -/
theorem initializationConstantModeRawCovarianceBadEvent_subset_scalar_union_targetProjection
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0)
    (henergy : target.centeredTargetL2Energy = 0) (a lambda : ℝ) (hlambda : 0 < lambda) :
    initializationConstantModeRawCovarianceBadEvent target n r a lambda ⊆
      {z | (n : ℝ) *
          inner ℝ (normalizedOutputFeatureCovariance (decodeInitialization z).1
            (decodeInitialization z).2 RealTrigPolynomial.oneL2) RealTrigPolynomial.oneL2 <
          (n : ℝ) * lambda} ∪
        (initialTargetProjectionRelativeResidualEvent target (n := n) (r := r)
          (constantModeTargetProjectionError lambda))ᶜ := by
  intro z hz
  by_cases hscalar : (n : ℝ) *
      inner ℝ (normalizedOutputFeatureCovariance (decodeInitialization z).1
        (decodeInitialization z).2 RealTrigPolynomial.oneL2) RealTrigPolynomial.oneL2 <
      (n : ℝ) * lambda
  · exact Or.inl hscalar
  · right
    intro htarget
    have hcanonical :=
      target.mem_compl_constantModeProjectedResidualBadEvent_of_targetProjectionRelative
        henergy z hlambda (constantModeTargetProjectionError_budget hlambda) htarget
    have hcover :=
      initializationConstantModeRawCovarianceBadEvent_subset_scalar_union_projectedResidual
        target hn a lambda hlambda hz
    rcases hcover with hscalar' | hcanonical'
    · exact hscalar hscalar'
    · exact hcanonical hcanonical'

end RealTrigPolynomial

end

end MMNNTrain
