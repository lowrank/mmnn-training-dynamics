import MMNNTrain.InitializationCauchyRawJointProbability
import MMNNTrain.TargetDirectTaylorCompressionResidual

/-!
The deterministic initial PL consequence of the raw determinant/residual shell
joint event.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- The projected-high residual shell and raw direct-Taylor determinant event
give the initial population-gradient PL inequality at the log-degree scale. -/
theorem populationGradient_pl_of_fullEntryDirectTaylorHighShell_and_rawDet
    (target : RealTrigPolynomial) {n r : ℕ}
    (B A W H delta tau highRadius amplitudeRadius residualFloor : ℝ)
    (hH : 0 ≤ H) (hW : 0 ≤ W) (hn : n ≠ 0) (hdelta : 0 < delta) (htau : 0 < tau)
    (z : InitializationCoordinate n r → ℝ) (d : ℝ) (hd : 0 ≤ d)
    (relativeError : ℝ) (hrelativeError_nonneg : 0 ≤ relativeError)
    (hrelativeError : relativeError < 1)
    (hcoefficient : 0 ≤
      d / ((1 + delta) ^ 2 * (1 + target.centeredTargetL2Energy) *
        max 1 target.centeredTargetL2Energy) - (2 * delta + delta ^ 2))
    (hshellBudget : highRadius + (delta + tau) * amplitudeRadius ≤
      relativeError * residualFloor)
    (hz : z ∈ fullEntryDirectTaylorHighResidualShellEvent target B A W H delta tau
      highRadius amplitudeRadius residualFloor ∩
      target.initializationDirectTaylorCompressionTargetGramDetLowerEvent
        (fullEntryDirectTaylorExplicitTailLogDegree n r W H delta) d) :
    (n : ℝ) *
        (2 * ((d / ((1 + delta) ^ 2 * (1 + target.centeredTargetL2Energy) *
          max 1 target.centeredTargetL2Energy) - (2 * delta + delta ^ 2)) *
          (1 - relativeError) ^ 2 - 2 * relativeError)) *
        populationLoss (decodeInitialization z).1 (decodeInitialization z).2 target.eval ≤
      trainableNormSq
        (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval) := by
  have hsource : ‖sourceInitialAmplitudeDirectTaylorEuclideanError
      (nonAmplitudeEnvironmentTuple n r z)
      (fullEntryDirectTaylorExplicitTailLogDegree n r W H delta)‖ ≤ delta :=
    fullEntryEvent_opNorm_sourceInitialAmplitudeDirectTaylorEuclideanError_le_of_logDegree
      B A W H delta hn hH hW z hz.1.1 hdelta
  have hresidual :=
    target.fullEntryDirectTaylorHighResidualShellEvent_subset_initialTargetProjectionRelativeResidualEvent
      B A W H delta tau highRadius amplitudeRadius residualFloor relativeError hH hW hn
      hdelta htau hrelativeError_nonneg hshellBudget hz.1
  have hdet := hz.2
  change d ≤ (target.directTaylorCompressionTargetGram
    (nonAmplitudeEnvironmentTuple n r z)
    (fullEntryDirectTaylorExplicitTailLogDegree n r W H delta)).det at hdet
  have htrace := target.directTaylorCompressionTargetGram_trace_le_of_error
    hn (nonAmplitudeEnvironmentTuple n r z)
    (fullEntryDirectTaylorExplicitTailLogDegree n r W H delta) hsource
  have htrace_pos : 0 < (1 + delta) ^ 2 * (1 + target.centeredTargetL2Energy) := by
    have henergy := target.centeredTargetL2Energy_nonneg
    positivity
  exact target.populationGradient_pl_of_targetProjection_relativeResidual_ofRawTaylorDet
    hn z (fullEntryDirectTaylorExplicitTailLogDegree n r W H delta) hsource hd hdet htrace htrace_pos
    relativeError hrelativeError_nonneg hrelativeError hcoefficient hresidual

end RealTrigPolynomial

end

end MMNNTrain
