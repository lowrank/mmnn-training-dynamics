import MMNNTrain.InitializationFullEntryGaussianBudgetNonneg
import MMNNTrain.InitializationTrigonometricFiveCovarianceFullEntryShell
import MMNNTrain.MeasureRealProbabilityLowerBound

/-!
The native probability version of the trigonometric covariance/full-entry
lower-residual ledger.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real

noncomputable section

namespace RealTrigPolynomial

/-- The literal row-Gram determinant event gives an `ENNReal` lower bound for
the full-entry/lower-residual shell, with the direct covariance small-ball
charge and no singular-value comparison. -/
theorem one_sub_ofReal_fullEntryGaussianFailureBudget_add_trigonometricFiveRowGramDetEvent_charge_le
    (target : RealTrigPolynomial) {n r : ℕ} (B A W H delta : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    {sigma residualFloor : ℝ} (hn : n ≠ 0) (hsigma : 0 < sigma)
    (hsigma_lower : sigma ^ 2 ≤ delta / 1875) :
    1 - ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H +
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r)
          (sourceTrigonometricFiveOutputAnalysisRowGramDetEvent (n := n) (r := r) delta)ᶜ +
        (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
          ENNReal.ofReal (2 * residualFloor)) ^ 5).toReal) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationFullEntryResidualL2LowerShellEvent target B A W H residualFloor) := by
  apply one_sub_ofReal_le_measure_of_one_sub_le_measureReal
  · exact add_nonneg (fullEntryGaussianFailureBudget_nonneg n r B A W H) ENNReal.toReal_nonneg
  · exact target.initialization_fullEntryResidualL2LowerShellEvent_measure_lower_of_trigonometricFiveRowGramDetEvent
      B A W H delta hB hA hW hH hn hsigma hsigma_lower

end RealTrigPolynomial

end

end MMNNTrain
