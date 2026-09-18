import MMNNTrain.InitializationSourceOutputConditionalTail
import MMNNTrain.InitializationResidualL2AmplitudeEnergyCeiling
import MMNNTrain.InitializationTargetProjectionDirectTaylorHighShellProbability

/-!
The projected high-residual shell together with the dimension-free source
output cap.

No independence between the high shell and the source-output cap is claimed
or needed.  A single complement-union ledger retains both events, charging
only their displayed failures.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- Any projected high shell that retains its amplitude-energy construction
can also retain a source-output cap at the sole cost of the uniform Markov
tail. -/
theorem fullEntryDirectTaylorHighShell_inter_amplitude_inter_sourceOutputCap_prob_lower
    (target : RealTrigPolynomial) {n r : ℕ}
    (B A W H delta tau highRadius amplitudeRadius residualFloor amplitudeCap sourceOutputCap : ℝ)
    {shellFailure : ℝ}
    (hshell : 1 - shellFailure ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (fullEntryDirectTaylorHighResidualShellEvent target B A W H delta tau
          highRadius amplitudeRadius residualFloor ∩
          initializationStandardizedOutputAmplitudeEnergyShellEvent n r amplitudeCap))
    (hn : n ≠ 0)
    (hsourceMeasurable : Measurable
      (fun ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
        sourceInitialAmplitudeOutputL2Norm ex.1 ex.2))
    (hsourceOutputCap : 0 < sourceOutputCap) :
    1 - (shellFailure + (1 / 3 : ℝ) / sourceOutputCap ^ 2) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        ((fullEntryDirectTaylorHighResidualShellEvent target B A W H delta tau
          highRadius amplitudeRadius residualFloor ∩
          initializationStandardizedOutputAmplitudeEnergyShellEvent n r amplitudeCap) ∩
          (initializationSourceInitialAmplitudeOutputL2NormTailEvent n r sourceOutputCap)ᶜ) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let shell := fullEntryDirectTaylorHighResidualShellEvent target B A W H delta tau
    highRadius amplitudeRadius residualFloor ∩
    initializationStandardizedOutputAmplitudeEnergyShellEvent n r amplitudeCap
  let sourceTail := initializationSourceInitialAmplitudeOutputL2NormTailEvent n r sourceOutputCap
  have htail : μ.real sourceTail ≤ (1 / 3 : ℝ) / sourceOutputCap ^ 2 := by
    simpa only [μ, sourceTail] using
      measureReal_initializationSourceInitialAmplitudeOutputL2NormTailEvent_le
        n r hn hsourceMeasurable hsourceOutputCap
  have hinter := measureReal_inter_compl_lower_of_measure_le μ shell sourceTail
    (by simpa only [μ, shell] using hshell) htail
  calc
    1 - (shellFailure + (1 / 3 : ℝ) / sourceOutputCap ^ 2) =
        1 - shellFailure - (1 / 3 : ℝ) / sourceOutputCap ^ 2 := by ring
    _ ≤ μ.real (shell ∩ sourceTailᶜ) := hinter
    _ = (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        ((fullEntryDirectTaylorHighResidualShellEvent target B A W H delta tau
          highRadius amplitudeRadius residualFloor ∩
          initializationStandardizedOutputAmplitudeEnergyShellEvent n r amplitudeCap) ∩
          (initializationSourceInitialAmplitudeOutputL2NormTailEvent n r sourceOutputCap)ᶜ) := by
      rfl

/-- On the joint projected shell and source-output cap, the literal initial
residual has the width-free affine ceiling. -/
theorem norm_residualL2_le_fullEntry_add_sourceOutputCap_of_mem_highShell_inter_amplitude
    (target : RealTrigPolynomial) {n r : ℕ}
    (B A W H delta tau highRadius amplitudeRadius residualFloor amplitudeCap sourceOutputCap : ℝ)
    (hn : n ≠ 0) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈
      (fullEntryDirectTaylorHighResidualShellEvent target B A W H delta tau
        highRadius amplitudeRadius residualFloor ∩
        initializationStandardizedOutputAmplitudeEnergyShellEvent n r amplitudeCap) ∩
        (initializationSourceInitialAmplitudeOutputL2NormTailEvent n r sourceOutputCap)ᶜ) :
    ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
      target.continuous_eval‖ ≤ B + target.coefficientSum + sourceOutputCap := by
  apply target.norm_residualL2_le_fullEntry_add_sourceOutputCap B A W H hn z hz.1.1.1
  rw [sourceInitialAmplitudeOutputL2Norm_eq]
  exact le_of_lt (not_le.mp hz.2)

end RealTrigPolynomial

end

end MMNNTrain
