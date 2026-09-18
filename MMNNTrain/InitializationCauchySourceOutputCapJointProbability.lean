import MMNNTrain.InitializationCauchySourceResidualJointProbability
import MMNNTrain.InitializationSourceOutputConditionalTail

/-!
The Cauchy/reference entry event with the dimension-free source-output cap.

This is only probability bookkeeping.  It deliberately reuses the existing
row/reference/high-shell union ledger and adds the source cap through one
further complement intersection, without asserting independence.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- The literal initialization event on which the Cauchy row certificate, the
actual-reference certificate, the projected high shell, its retained
amplitude-energy witness, and the width-free source-output cap all hold.

Giving this event a name is useful for the final deterministic hitting
composition: the stopped-ball bridge uses its row/reference/high projection,
whereas the residual transport uses the retained source-output projection. -/
def initializationCauchySourceOutputCapGoodEvent
    (target : RealTrigPolynomial) (n r : ℕ)
    (N : ℕ) (nodeBound energyBound biasBound sourceEpsilon cauchySigma referenceEpsilon : ℝ)
    (B A W H sourceDelta tau highRadius amplitudeRadius residualFloor amplitudeCap
      sourceOutputCap : ℝ) : Set (InitializationCoordinate n r → ℝ) :=
  (((initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent
      n r 7 N nodeBound energyBound biasBound sourceEpsilon cauchySigma ∩
      (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReferenceBadEvent
        target n r referenceEpsilon)ᶜ) ∩
      (fullEntryDirectTaylorHighResidualShellEvent target B A W H sourceDelta tau
        highRadius amplitudeRadius residualFloor ∩
        initializationStandardizedOutputAmplitudeEnergyShellEvent n r amplitudeCap)) ∩
      (initializationSourceInitialAmplitudeOutputL2NormTailEvent n r sourceOutputCap)ᶜ)

/-- The named capped good event projects to the exact Cauchy/reference/high
event used by the existing raw direct-Taylor stopped-ball hitting theorem. -/
theorem mem_initializationCauchySourceOutputCapGoodEvent_to_cauchyHighShell
    (target : RealTrigPolynomial) {n r : ℕ}
    (N : ℕ) (nodeBound energyBound biasBound sourceEpsilon cauchySigma referenceEpsilon : ℝ)
    (B A W H sourceDelta tau highRadius amplitudeRadius residualFloor amplitudeCap
      sourceOutputCap : ℝ)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationCauchySourceOutputCapGoodEvent target n r N
      nodeBound energyBound biasBound sourceEpsilon cauchySigma referenceEpsilon B A W H sourceDelta tau
      highRadius amplitudeRadius residualFloor amplitudeCap sourceOutputCap) :
    z ∈
      (initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent
        n r 7 N nodeBound energyBound biasBound sourceEpsilon cauchySigma ∩
        (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReferenceBadEvent
          target n r referenceEpsilon)ᶜ) ∩
      fullEntryDirectTaylorHighResidualShellEvent target B A W H sourceDelta tau
        highRadius amplitudeRadius residualFloor :=
  ⟨hz.1.1, hz.1.2.1.1⟩

/-- On the named capped good event, the source-output cap gives the
dimension-free affine residual ceiling needed for initial-relative transport.
The energy-shell component remains available independently for the geometric
high-shell argument. -/
theorem norm_residualL2_le_fullEntry_add_sourceOutputCap_of_mem_cauchySourceOutputCapGoodEvent
    (target : RealTrigPolynomial) {n r : ℕ}
    (B A W H sourceDelta tau highRadius amplitudeRadius residualFloor amplitudeCap
      sourceOutputCap : ℝ)
    (hn : n ≠ 0) (z : InitializationCoordinate n r → ℝ)
    {N : ℕ} {nodeBound energyBound biasBound sourceEpsilon cauchySigma referenceEpsilon : ℝ}
    (hz : z ∈ initializationCauchySourceOutputCapGoodEvent target n r N
      nodeBound energyBound biasBound sourceEpsilon cauchySigma referenceEpsilon B A W H sourceDelta tau
      highRadius amplitudeRadius residualFloor amplitudeCap sourceOutputCap) :
    ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
      target.continuous_eval‖ ≤ B + target.coefficientSum + sourceOutputCap := by
  apply target.norm_residualL2_le_fullEntry_add_sourceOutputCap_of_mem_highShell_inter_amplitude
    B A W H sourceDelta tau highRadius amplitudeRadius residualFloor amplitudeCap sourceOutputCap
      hn z
  exact ⟨hz.1.2.1, hz.2⟩

/-- The literal Cauchy/reference/high/energy event can retain the source
output cap at its Markov failure charge. -/
theorem
    measureReal_rowEnergyActualReference_inter_fullEntryHighShell_inter_amplitude_inter_sourceOutputCap_lower
    (target : RealTrigPolynomial) {n r : ℕ}
    (nodeBound energyBound biasBound sourceEpsilon cauchySigma referenceEpsilon : ℝ)
    (N : ℕ) (B A W H sourceDelta tau highRadius amplitudeRadius residualFloor amplitudeCap : ℝ)
    {rowFailure referenceFailure shellFailure : ℝ}
    (hrow :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent
          n r 7 N nodeBound energyBound biasBound sourceEpsilon cauchySigma)ᶜ ≤ rowFailure)
    (href :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReferenceBadEvent
          target n r referenceEpsilon) ≤ referenceFailure)
    (hshell : 1 - shellFailure ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (fullEntryDirectTaylorHighResidualShellEvent target B A W H sourceDelta tau
          highRadius amplitudeRadius residualFloor ∩
          initializationStandardizedOutputAmplitudeEnergyShellEvent n r amplitudeCap))
    (hn : n ≠ 0)
    (hsourceMeasurable : Measurable
      (fun ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
        sourceInitialAmplitudeOutputL2Norm ex.1 ex.2))
    (sourceOutputCap : ℝ) (hsourceOutputCap : 0 < sourceOutputCap) :
    1 - (shellFailure + rowFailure + referenceFailure +
      (1 / 3 : ℝ) / sourceOutputCap ^ 2) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationCauchySourceOutputCapGoodEvent target n r N
          nodeBound energyBound biasBound sourceEpsilon cauchySigma referenceEpsilon B A W H sourceDelta tau
          highRadius amplitudeRadius residualFloor amplitudeCap sourceOutputCap) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let base :=
    (initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent
      n r 7 N nodeBound energyBound biasBound sourceEpsilon cauchySigma ∩
      (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReferenceBadEvent
        target n r referenceEpsilon)ᶜ) ∩
      (fullEntryDirectTaylorHighResidualShellEvent target B A W H sourceDelta tau
        highRadius amplitudeRadius residualFloor ∩
        initializationStandardizedOutputAmplitudeEnergyShellEvent n r amplitudeCap)
  let sourceTail := initializationSourceInitialAmplitudeOutputL2NormTailEvent n r sourceOutputCap
  have hbase : 1 - (shellFailure + rowFailure + referenceFailure) ≤ μ.real base := by
    simpa only [μ, base] using
      target.measureReal_rowEnergyActualReference_inter_fullEntryHighShell_inter_amplitude_lower_of_complTails
        nodeBound energyBound biasBound sourceEpsilon cauchySigma referenceEpsilon N
        B A W H sourceDelta tau highRadius amplitudeRadius residualFloor amplitudeCap
        hrow href hshell
  have htail : μ.real sourceTail ≤ (1 / 3 : ℝ) / sourceOutputCap ^ 2 := by
    simpa only [μ, sourceTail] using
      measureReal_initializationSourceInitialAmplitudeOutputL2NormTailEvent_le
        n r hn hsourceMeasurable hsourceOutputCap
  have hinter := measureReal_inter_compl_lower_of_measure_le μ base sourceTail hbase htail
  calc
    1 - (shellFailure + rowFailure + referenceFailure +
        (1 / 3 : ℝ) / sourceOutputCap ^ 2) =
        1 - (shellFailure + rowFailure + referenceFailure) -
          (1 / 3 : ℝ) / sourceOutputCap ^ 2 := by ring
    _ ≤ μ.real (base ∩ sourceTailᶜ) := hinter
    _ = (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationCauchySourceOutputCapGoodEvent target n r N
          nodeBound energyBound biasBound sourceEpsilon cauchySigma referenceEpsilon B A W H sourceDelta tau
          highRadius amplitudeRadius residualFloor amplitudeCap sourceOutputCap) := by
      rfl

end RealTrigPolynomial

end

end MMNNTrain
