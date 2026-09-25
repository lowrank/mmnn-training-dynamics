import MMNNTrain.PositiveRidgeLowFilterWidthOrder
import MMNNTrain.InitializationPostKickStrictReferenceRationalFilterEntry

/-!
# Numerical entry low-filter bound for the full actual tangent operator

The strict-reference reconstruction budget and a residual upper cap supply
the absolute fixed-filter threshold used by actual moving-kernel PL.  The
scalar inequality converting a relative budget to `sqrt(eps)/32` remains
explicit.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The fixed rational low filter of the literal post-kick, four-block
population tangent operator, with its ridge scaled by the width. -/
noncomputable def initializationPostFirstKickFullActualLowFilter
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0) (eta : ℝ)
    (z : InitializationCoordinate n r → ℝ) {mu : ℝ} (hmu : 0 < mu) :
    Lp ℝ 2 normalizedIntervalMeasure →L[ℝ] Lp ℝ 2 normalizedIntervalMeasure :=
  positiveRidgeLowFilter
    (populationL2TangentOperator (decodeInitialization z).1
      (simultaneousStep (decodeInitialization z).2
        (populationGradient (decodeInitialization z).1
          (decodeInitialization z).2 target.eval) eta))
    (populationL2TangentOperator_quadratic_nonneg (decodeInitialization z).1
      (simultaneousStep (decodeInitialization z).2
        (populationGradient (decodeInitialization z).1
          (decodeInitialization z).2 target.eval) eta))
    (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hmu)

/-- A strict-reference reconstruction budget and a concrete residual upper
cap yield the absolute `sqrt(eps)/32` entry low-filter threshold for the
full actual tangent operator. -/
theorem InitializationPostFirstKickStrictReferenceCondition.norm_fullActualEntryLowFilter_le
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (hn : n ≠ 0) {z : InitializationCoordinate n r → ℝ} (hz : z ∈ shell)
    (hsmall : covarianceError ≤ mu / 2) {delta eps residualUpper : ℝ}
    (hdelta : 0 ≤ delta)
    (hparametrix : condition.HasRidgeReconstructionBudget z delta)
    (hresidualUpper : ‖initializationPostFirstKickOutputResidual target eta z‖ ≤
      residualUpper)
    (hscalar : delta * residualUpper ≤ Real.sqrt eps / 32) :
    ‖initializationPostFirstKickFullActualLowFilter target hn eta z hmu
      (initializationPostFirstKickOutputResidual target eta z)‖ ≤
      Real.sqrt eps / 32 := by
  obtain ⟨h, remainder, hreconstruct, hbudget⟩ := hparametrix
  let v := initializationPostFirstKickOutputResidual target eta z
  have hfilterSq :
      ‖initializationPostFirstKickFullActualLowFilter target hn eta z hmu v‖ ^ 2 ≤
        delta ^ 2 * ‖v‖ ^ 2 := by
    calc
      _ ≤ 2 * mu * ‖h‖ * (‖v‖ + ‖remainder‖) + 4 * ‖remainder‖ ^ 2 := by
        simpa only [initializationPostFirstKickFullActualLowFilter, v] using
          condition.sq_norm_fullActualLowFilter_le_of_reference_reconstruction
            hn hz hsmall v h remainder hreconstruct
      _ ≤ delta ^ 2 * ‖v‖ ^ 2 := hbudget
  have hfilter :
      ‖initializationPostFirstKickFullActualLowFilter target hn eta z hmu v‖ ≤
        delta * ‖v‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hdelta (norm_nonneg _))).mp
    simpa only [mul_pow] using hfilterSq
  calc
    ‖initializationPostFirstKickFullActualLowFilter target hn eta z hmu v‖ ≤
        delta * ‖v‖ := hfilter
    _ ≤ delta * residualUpper := mul_le_mul_of_nonneg_left hresidualUpper hdelta
    _ ≤ Real.sqrt eps / 32 := hscalar

#print axioms InitializationPostFirstKickStrictReferenceCondition.norm_fullActualEntryLowFilter_le

end

end MMNNTrain
