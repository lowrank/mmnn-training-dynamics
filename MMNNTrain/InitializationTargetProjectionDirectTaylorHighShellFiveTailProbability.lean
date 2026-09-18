import MMNNTrain.InitializationTargetProjectionDirectTaylorHighShellProbability
import MMNNTrain.InitializationTrigonometricFiveCovarianceRelativeBandProbability

/-!
The projected-high shell with an explicit five-row determinant-tail input.

This is the probability-facing composition of the high-shell construction and
the relative-band trigonometric covariance ledger.  It replaces the raw
complement measure in the former statement by any proved real tail bound.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- An explicit five-row Gram-determinant tail, the full-entry ledger, and
the standard amplitude shell give the projected-high shell probability bound. -/
theorem fullEntryDirectTaylorHighShell_prob_lower_of_trigonometricFiveTail
    (target : RealTrigPolynomial) {n r : ℕ}
    (B A W H rowDetThreshold delta tau amplitudeCap residualFloor sigma tailBound : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hn : n ≠ 0) (hdelta : 0 < delta) (htau : 0 < tau)
    (hsigma : 0 < sigma) (hsigma_lower : sigma ^ 2 ≤ rowDetThreshold / 1875)
    (hamplitudeCap : 0 ≤ amplitudeCap)
    (htail : ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (nonAmplitudeEnvironmentTuple n r)).real
      (sourceTrigonometricFiveOutputAnalysisRowGramDetEvent (n := n) (r := r)
        rowDetThreshold)ᶜ ≤ tailBound) :
    1 - (fullEntryGaussianFailureBudget n r B A W H + tailBound +
      ((ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
        ENNReal.ofReal (2 * residualFloor)) ^ 5).toReal +
      ∑ _k : Fin n, 2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ)))) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (fullEntryDirectTaylorHighResidualShellEvent target B A W H delta tau
          ((1 + delta + tau) * (Real.sqrt (n : ℝ) * amplitudeCap))
          (Real.sqrt (n : ℝ) * amplitudeCap) residualFloor) := by
  apply target.fullEntryDirectTaylorHighShell_prob_lower_of_lowerShell_and_amplitude
    B A W H delta tau amplitudeCap residualFloor hH hW hn hdelta htau
    (hamplitudeCap := hamplitudeCap)
  exact target.initialization_fullEntryResidualL2LowerShellEvent_measure_lower_of_trigonometricTail
    B A W H rowDetThreshold hB hA hW hH hn hsigma hsigma_lower htail

end RealTrigPolynomial

end

end MMNNTrain
