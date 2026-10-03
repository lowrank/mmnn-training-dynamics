import MMNNTrain.Initialization.Reference.InitializationTargetProjectionDirectTaylorHigh
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryExplicitTailLogDegree

/-!
The projected direct-Taylor high-sector residual condition with the full-entry
logarithmic tail degree substituted.  This discharges the deterministic
source-error term while retaining the genuinely analytic relative high-sector
estimate as an explicit premise.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

namespace RealTrigPolynomial

/-- On full entry, the logarithmic direct-Taylor degree supplies the error
term in the projected-high relative residual condition. -/
theorem fullEntryEvent_initial_targetProjection_relativeResidual_of_directTaylorHigh_logDegree
    (target : RealTrigPolynomial) {n r : ℕ} (B A W H : ℝ)
    (hH : 0 ≤ H) (hW : 0 ≤ W)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H)
    (hn : n ≠ 0) {delta tau : ℝ} (hdelta : 0 < delta) (htau : 0 < tau)
    (projectionError : ℝ)
    (hsource :
      ‖target.sourceInitialAmplitudeOffTargetOutputDirectTaylorHighApproximation
          (nonAmplitudeEnvironmentTuple n r z)
          (fullEntryDirectTaylorExplicitTailLogDegree n r W H delta) tau
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ +
        (delta + tau) * ‖initializationStandardizedOutputAmplitudeEuclideanVector n r z‖ ≤
        projectionError * ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
          target.continuous_eval‖) :
    ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2 target.continuous_eval -
        target.targetL2StarProjection
          (residualL2 (decodeInitialization z).1 (decodeInitialization z).2
            target.continuous_eval)‖ ≤
      projectionError * ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
        target.continuous_eval‖ := by
  exact target.initial_targetProjection_relativeResidual_of_directTaylorHigh_add_error_le
    hn z (fullEntryDirectTaylorExplicitTailLogDegree n r W H delta)
    (fullEntryEvent_opNorm_sourceInitialAmplitudeDirectTaylorEuclideanError_le_of_logDegree
      B A W H delta hn hH hW z hz hdelta)
    htau projectionError hsource

end RealTrigPolynomial

end

end MMNNTrain
