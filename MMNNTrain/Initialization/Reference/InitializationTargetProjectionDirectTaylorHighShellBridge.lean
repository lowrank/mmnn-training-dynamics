import MMNNTrain.Initialization.Reference.InitializationTargetProjectionDirectTaylorHighConditional
import MMNNTrain.Initialization.Reference.InitializationTargetProjectionDirectTaylorHighLogDegree
import MMNNTrain.Initialization.Reference.InitializationTargetProjectionSourceEvent

/-!
The deterministic radius bridge from the conditional projected-high small-ball
event to the initialized target-projection residual event.

The three displayed shell conditions are intentionally separate: a high-sector
small-ball radius, an upper amplitude-energy radius, and a lower residual
radius.  This isolates the remaining probability ledger without claiming any
of those shells has yet been estimated jointly.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- The full-entry shell on which an absolute projected-high bound can be
converted to the relative target-projection residual condition. -/
def fullEntryDirectTaylorHighResidualShellEvent
    (target : RealTrigPolynomial) {n r : ℕ}
    (B A W H delta tau highRadius amplitudeRadius residualFloor : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  {z | z ∈ fullEntryEvent n r B A W H ∧
    target.sourceInitialAmplitudeOffTargetOutputDirectTaylorHighNorm
      (nonAmplitudeEnvironmentTuple n r z)
      (fullEntryDirectTaylorExplicitTailLogDegree n r W H delta) tau
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤ highRadius ∧
    ‖initializationStandardizedOutputAmplitudeEuclideanVector n r z‖ ≤ amplitudeRadius ∧
    residualFloor ≤ ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
      target.continuous_eval‖}

/-- Full entry, an amplitude cap, and a residual floor produce the projected
high shell at the deterministic direct-Taylor radius. -/
theorem fullEntryDirectTaylorHighResidualShellEvent_of_amplitude_and_lowerResidual
    (target : RealTrigPolynomial) {n r : ℕ}
    (B A W H delta tau amplitudeRadius residualFloor : ℝ)
    (hH : 0 ≤ H) (hW : 0 ≤ W) (hn : n ≠ 0) (hdelta : 0 < delta) (htau : 0 < tau)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H)
    (hamplitude : ‖initializationStandardizedOutputAmplitudeEuclideanVector n r z‖ ≤
      amplitudeRadius)
    (hresidual : residualFloor ≤ ‖residualL2 (decodeInitialization z).1
      (decodeInitialization z).2 target.continuous_eval‖) :
    z ∈ fullEntryDirectTaylorHighResidualShellEvent target B A W H delta tau
      ((1 + delta + tau) * amplitudeRadius) amplitudeRadius residualFloor := by
  refine ⟨hz, ?_, hamplitude, hresidual⟩
  rw [sourceInitialAmplitudeOffTargetOutputDirectTaylorHighNorm_eq]
  calc
    ‖target.sourceInitialAmplitudeOffTargetOutputDirectTaylorHighApproximation
        (nonAmplitudeEnvironmentTuple n r z)
        (fullEntryDirectTaylorExplicitTailLogDegree n r W H delta) tau
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ ≤
        (1 + delta + tau) * ‖initializationStandardizedOutputAmplitudeEuclideanVector n r z‖ := by
      apply
        norm_sourceInitialAmplitudeOffTargetOutputDirectTaylorHighApproximation_apply_le_of_error
          target hn
      · exact fullEntryEvent_opNorm_sourceInitialAmplitudeDirectTaylorEuclideanError_le_of_logDegree
          B A W H delta hn hH hW z hz hdelta
      · exact htau
    _ ≤ (1 + delta + tau) * amplitudeRadius := by
      apply mul_le_mul_of_nonneg_left hamplitude
      linarith

/-- The three shell radii give the exact relative target-projection residual
event whenever their displayed deterministic budget closes. -/
theorem fullEntryDirectTaylorHighResidualShellEvent_subset_initialTargetProjectionRelativeResidualEvent
    (target : RealTrigPolynomial) {n r : ℕ}
    (B A W H delta tau highRadius amplitudeRadius residualFloor projectionError : ℝ)
    (hH : 0 ≤ H) (hW : 0 ≤ W) (hn : n ≠ 0)
    (hdelta : 0 < delta) (htau : 0 < tau) (hprojection : 0 ≤ projectionError)
    (hbudget : highRadius + (delta + tau) * amplitudeRadius ≤
      projectionError * residualFloor) :
    fullEntryDirectTaylorHighResidualShellEvent target B A W H delta tau
      highRadius amplitudeRadius residualFloor ⊆
      initialTargetProjectionRelativeResidualEvent target (n := n) (r := r) projectionError := by
  intro z hz
  rcases hz with ⟨hzentry, hhigh, hamplitude, hresidual⟩
  change ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
      target.continuous_eval -
        target.targetL2StarProjection
          (residualL2 (decodeInitialization z).1 (decodeInitialization z).2
            target.continuous_eval)‖ ≤
      projectionError * ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
        target.continuous_eval‖
  apply target.fullEntryEvent_initial_targetProjection_relativeResidual_of_directTaylorHigh_logDegree
    B A W H hH hW z hzentry hn hdelta htau projectionError
  have hhigh' :
      ‖target.sourceInitialAmplitudeOffTargetOutputDirectTaylorHighApproximation
          (nonAmplitudeEnvironmentTuple n r z)
          (fullEntryDirectTaylorExplicitTailLogDegree n r W H delta) tau
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ ≤ highRadius := by
    simpa only [sourceInitialAmplitudeOffTargetOutputDirectTaylorHighNorm_eq] using hhigh
  calc
    ‖target.sourceInitialAmplitudeOffTargetOutputDirectTaylorHighApproximation
        (nonAmplitudeEnvironmentTuple n r z)
        (fullEntryDirectTaylorExplicitTailLogDegree n r W H delta) tau
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ +
      (delta + tau) * ‖initializationStandardizedOutputAmplitudeEuclideanVector n r z‖ ≤
        highRadius + (delta + tau) * amplitudeRadius := by
      gcongr
    _ ≤ projectionError * residualFloor := hbudget
    _ ≤ projectionError * ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
        target.continuous_eval‖ := by
      exact mul_le_mul_of_nonneg_left hresidual hprojection

/-- Equivalently, target-projection failure is contained in failure of the
full-entry projected-high residual shell. -/
theorem compl_initialTargetProjectionRelativeResidualEvent_subset_compl_fullEntryDirectTaylorHighResidualShellEvent
    (target : RealTrigPolynomial) {n r : ℕ}
    (B A W H delta tau highRadius amplitudeRadius residualFloor projectionError : ℝ)
    (hH : 0 ≤ H) (hW : 0 ≤ W) (hn : n ≠ 0)
    (hdelta : 0 < delta) (htau : 0 < tau) (hprojection : 0 ≤ projectionError)
    (hbudget : highRadius + (delta + tau) * amplitudeRadius ≤
      projectionError * residualFloor) :
    (initialTargetProjectionRelativeResidualEvent target (n := n) (r := r) projectionError)ᶜ ⊆
      (fullEntryDirectTaylorHighResidualShellEvent target B A W H delta tau
        highRadius amplitudeRadius residualFloor)ᶜ := by
  exact Set.compl_subset_compl.mpr
    (target.fullEntryDirectTaylorHighResidualShellEvent_subset_initialTargetProjectionRelativeResidualEvent
      B A W H delta tau highRadius amplitudeRadius residualFloor projectionError
      hH hW hn hdelta htau hprojection hbudget)

end RealTrigPolynomial

end

end MMNNTrain
