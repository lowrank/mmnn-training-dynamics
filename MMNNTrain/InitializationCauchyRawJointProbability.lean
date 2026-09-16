import MMNNTrain.InitializationDirectTaylorTargetGramMeasurability
import MMNNTrain.InitializationTargetProjectionDirectTaylorHighShellProbability
import MMNNTrain.MeasureRealIntersectionLowerBound

/-!
The probability ledger joining the raw Cauchy determinant event to the
projected-high residual shell.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- Lower bounds for the projected-high residual shell and the raw Cauchy
determinant event give their joint lower bound, with no independence claim. -/
theorem fullEntryDirectTaylorHighShell_inter_rawTargetGramDet_measure_lower_of_lower
    (target : RealTrigPolynomial) {n r : ℕ}
    (B A W H delta tau highRadius amplitudeRadius residualFloor d : ℝ)
    (M : ℕ) {shellLower determinantLower : ℝ}
    (hshell : shellLower ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (fullEntryDirectTaylorHighResidualShellEvent target B A W H delta tau
          highRadius amplitudeRadius residualFloor))
    (hdeterminant : determinantLower ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (target.initializationDirectTaylorCompressionTargetGramDetLowerEvent M d)) :
    shellLower + determinantLower - 1 ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (fullEntryDirectTaylorHighResidualShellEvent target B A W H delta tau
          highRadius amplitudeRadius residualFloor ∩
          target.initializationDirectTaylorCompressionTargetGramDetLowerEvent M d) := by
  exact measureReal_inter_lower_of_lower
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
    (fullEntryDirectTaylorHighResidualShellEvent target B A W H delta tau
      highRadius amplitudeRadius residualFloor)
    (target.initializationDirectTaylorCompressionTargetGramDetLowerEvent M d)
    (measurableSet_initializationDirectTaylorCompressionTargetGramDetLowerEvent target M d)
    hshell hdeterminant

end RealTrigPolynomial

end

end MMNNTrain
