import MMNNTrain.InitializationCauchyRowEnergyFeatureFailure
import MMNNTrain.InitializationTargetProjectionDirectTaylorHighShellProbability

/-!
The Cauchy source-error/reference event and the projected-high residual shell
are joined through complement tail bounds.  This deliberately avoids an
independence claim and does not need an auxiliary event-measurability proof.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- Complement tail bounds for the Cauchy source event and the reference event
join any residual-shell lower bound into the literal three-way good event. -/
theorem measureReal_rowEnergyActualReference_inter_fullEntryHighShell_lower_of_complTails
    (target : RealTrigPolynomial) {n r : ℕ}
    (nodeBound energyBound biasBound sourceEpsilon cauchySigma referenceEpsilon : ℝ)
    (N : ℕ) (B A W H sourceDelta tau highRadius amplitudeRadius residualFloor : ℝ)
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
          highRadius amplitudeRadius residualFloor)) :
    1 - (shellFailure + rowFailure + referenceFailure) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        ((initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent
          n r 7 N nodeBound energyBound biasBound sourceEpsilon cauchySigma ∩
          (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReferenceBadEvent
            target n r referenceEpsilon)ᶜ) ∩
          fullEntryDirectTaylorHighResidualShellEvent target B A W H sourceDelta tau
            highRadius amplitudeRadius residualFloor) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let rowGood := initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent
    n r 7 N nodeBound energyBound biasBound sourceEpsilon cauchySigma
  let referenceBad := initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReferenceBadEvent
    target n r referenceEpsilon
  let shell := fullEntryDirectTaylorHighResidualShellEvent target B A W H sourceDelta tau
    highRadius amplitudeRadius residualFloor
  have htail : μ.real (rowGoodᶜ ∪ referenceBad) ≤ rowFailure + referenceFailure :=
    (measureReal_union_le _ _).trans (add_le_add hrow href)
  have hinter := measureReal_inter_compl_lower_of_measure_le μ shell
    (rowGoodᶜ ∪ referenceBad) (by simpa only [μ, shell] using hshell) htail
  calc
    1 - (shellFailure + rowFailure + referenceFailure) =
        (1 - shellFailure) - (rowFailure + referenceFailure) := by ring
    _ ≤ μ.real (shell ∩ (rowGoodᶜ ∪ referenceBad)ᶜ) := hinter
    _ = μ.real ((rowGood ∩ referenceBadᶜ) ∩ shell) := by
      congr 1
      ext z
      simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_union, not_or, not_not]
      constructor
      · rintro ⟨hshell, hrowGood, hrefGood⟩
        exact ⟨⟨hrowGood, hrefGood⟩, hshell⟩
      · rintro ⟨⟨hrowGood, hrefGood⟩, hshell⟩
        exact ⟨hshell, hrowGood, hrefGood⟩
    _ = (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        ((initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent
          n r 7 N nodeBound energyBound biasBound sourceEpsilon cauchySigma ∩
          (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReferenceBadEvent
            target n r referenceEpsilon)ᶜ) ∩
          fullEntryDirectTaylorHighResidualShellEvent target B A W H sourceDelta tau
            highRadius amplitudeRadius residualFloor) := by rfl

/-- The trigonometric five-row-Gram residual shell therefore joins directly
to the explicit Cauchy source-error failure charge and any reference tail. -/
theorem measureReal_rowEnergyActualReference_inter_trigonometricFiveHighShell_lower
    (target : RealTrigPolynomial) {n r : ℕ}
    (B A W H rowDetThreshold sourceDelta tau amplitudeCap residualFloor sourceSigma : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hsourceDelta : 0 < sourceDelta) (htau : 0 < tau)
    (hsourceSigma : 0 < sourceSigma)
    (hsourceSigma_lower : sourceSigma ^ 2 ≤ rowDetThreshold / 1875)
    (hamplitudeCap : 0 ≤ amplitudeCap)
    (N : ℕ) (nodeBound energyBound biasBound sourceEpsilon cauchySigma referenceEpsilon : ℝ)
    (hn : n ≠ 0) (hr : r ≠ 0) (hN : 0 < N) (hnodeBound : 0 < nodeBound)
    (henergyBound : 0 ≤ energyBound) (hbiasBound : 0 ≤ biasBound)
    (hsourceEpsilon : 0 ≤ sourceEpsilon) (hcauchySigma : 0 ≤ cauchySigma)
    {referenceFailure : ℝ}
    (href :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReferenceBadEvent
          target n r referenceEpsilon) ≤ referenceFailure) :
    1 - (fullEntryGaussianFailureBudget n r B A W H +
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r)
        (sourceTrigonometricFiveOutputAnalysisRowGramDetEvent (n := n) (r := r)
          rowDetThreshold)ᶜ +
        (ENNReal.ofReal ((Real.sqrt (2 * Real.pi) * sourceSigma)⁻¹) *
          ENNReal.ofReal (2 * residualFloor)) ^ 5).toReal +
      ∑ _k : Fin n, 2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ))) +
      cauchyRowEnergyFailure n r N nodeBound energyBound biasBound sourceEpsilon cauchySigma +
      referenceFailure) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        ((initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent
          n r 7 N nodeBound energyBound biasBound sourceEpsilon cauchySigma ∩
          (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReferenceBadEvent
            target n r referenceEpsilon)ᶜ) ∩
          fullEntryDirectTaylorHighResidualShellEvent target B A W H sourceDelta tau
            ((1 + sourceDelta + tau) * (Real.sqrt (n : ℝ) * amplitudeCap))
            (Real.sqrt (n : ℝ) * amplitudeCap) residualFloor) := by
  apply target.measureReal_rowEnergyActualReference_inter_fullEntryHighShell_lower_of_complTails
    nodeBound energyBound biasBound sourceEpsilon cauchySigma referenceEpsilon N
    B A W H sourceDelta tau
      ((1 + sourceDelta + tau) * (Real.sqrt (n : ℝ) * amplitudeCap))
      (Real.sqrt (n : ℝ) * amplitudeCap) residualFloor
  · exact initialization_complexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent_compl_measureReal_le
      n r N nodeBound energyBound biasBound sourceEpsilon cauchySigma hn hr hN hnodeBound
        henergyBound hbiasBound hsourceEpsilon hcauchySigma
  · exact href
  · exact target.fullEntryDirectTaylorHighShell_prob_lower_of_trigonometricFiveRowGram
      B A W H rowDetThreshold sourceDelta tau amplitudeCap residualFloor sourceSigma
      hB hA hW hH hn hsourceDelta htau hsourceSigma hsourceSigma_lower hamplitudeCap

/-- The Cauchy source/reference ledger can retain the amplitude-energy shell
carried by the stronger projected-high event.  No new tail is charged: the
shell already paid for the energy event when it was constructed. -/
theorem measureReal_rowEnergyActualReference_inter_fullEntryHighShell_inter_amplitude_lower_of_complTails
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
          initializationStandardizedOutputAmplitudeEnergyShellEvent n r amplitudeCap)) :
    1 - (shellFailure + rowFailure + referenceFailure) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        ((initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent
          n r 7 N nodeBound energyBound biasBound sourceEpsilon cauchySigma ∩
          (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReferenceBadEvent
            target n r referenceEpsilon)ᶜ) ∩
          (fullEntryDirectTaylorHighResidualShellEvent target B A W H sourceDelta tau
            highRadius amplitudeRadius residualFloor ∩
            initializationStandardizedOutputAmplitudeEnergyShellEvent n r amplitudeCap)) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let rowGood := initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent
    n r 7 N nodeBound energyBound biasBound sourceEpsilon cauchySigma
  let referenceBad := initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReferenceBadEvent
    target n r referenceEpsilon
  let shell := fullEntryDirectTaylorHighResidualShellEvent target B A W H sourceDelta tau
    highRadius amplitudeRadius residualFloor ∩
    initializationStandardizedOutputAmplitudeEnergyShellEvent n r amplitudeCap
  have htail : μ.real (rowGoodᶜ ∪ referenceBad) ≤ rowFailure + referenceFailure :=
    (measureReal_union_le _ _).trans (add_le_add hrow href)
  have hinter := measureReal_inter_compl_lower_of_measure_le μ shell
    (rowGoodᶜ ∪ referenceBad) (by simpa only [μ, shell] using hshell) htail
  calc
    1 - (shellFailure + rowFailure + referenceFailure) =
        (1 - shellFailure) - (rowFailure + referenceFailure) := by ring
    _ ≤ μ.real (shell ∩ (rowGoodᶜ ∪ referenceBad)ᶜ) := hinter
    _ = μ.real ((rowGood ∩ referenceBadᶜ) ∩ shell) := by
      congr 1
      ext z
      simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_union, not_or, not_not]
      constructor
      · rintro ⟨hshell, hrowGood, hrefGood⟩
        exact ⟨⟨hrowGood, hrefGood⟩, hshell⟩
      · rintro ⟨⟨hrowGood, hrefGood⟩, hshell⟩
        exact ⟨hshell, hrowGood, hrefGood⟩
    _ = (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        ((initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent
          n r 7 N nodeBound energyBound biasBound sourceEpsilon cauchySigma ∩
          (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReferenceBadEvent
            target n r referenceEpsilon)ᶜ) ∩
          (fullEntryDirectTaylorHighResidualShellEvent target B A W H sourceDelta tau
            highRadius amplitudeRadius residualFloor ∩
            initializationStandardizedOutputAmplitudeEnergyShellEvent n r amplitudeCap)) := by rfl

/-- The trigonometric five-row source construction yields the same literal
Cauchy/reference/high/energy good event at its original failure charge. -/
theorem measureReal_rowEnergyActualReference_inter_trigonometricFiveHighShell_inter_amplitude_lower
    (target : RealTrigPolynomial) {n r : ℕ}
    (B A W H rowDetThreshold sourceDelta tau amplitudeCap residualFloor sourceSigma : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hsourceDelta : 0 < sourceDelta) (htau : 0 < tau)
    (hsourceSigma : 0 < sourceSigma)
    (hsourceSigma_lower : sourceSigma ^ 2 ≤ rowDetThreshold / 1875)
    (hamplitudeCap : 0 ≤ amplitudeCap)
    (N : ℕ) (nodeBound energyBound biasBound sourceEpsilon cauchySigma referenceEpsilon : ℝ)
    (hn : n ≠ 0) (hr : r ≠ 0) (hN : 0 < N) (hnodeBound : 0 < nodeBound)
    (henergyBound : 0 ≤ energyBound) (hbiasBound : 0 ≤ biasBound)
    (hsourceEpsilon : 0 ≤ sourceEpsilon) (hcauchySigma : 0 ≤ cauchySigma)
    {referenceFailure : ℝ}
    (href :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReferenceBadEvent
          target n r referenceEpsilon) ≤ referenceFailure) :
    1 - (fullEntryGaussianFailureBudget n r B A W H +
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r)
        (sourceTrigonometricFiveOutputAnalysisRowGramDetEvent (n := n) (r := r)
          rowDetThreshold)ᶜ +
        (ENNReal.ofReal ((Real.sqrt (2 * Real.pi) * sourceSigma)⁻¹) *
          ENNReal.ofReal (2 * residualFloor)) ^ 5).toReal +
      ∑ _k : Fin n, 2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ))) +
      cauchyRowEnergyFailure n r N nodeBound energyBound biasBound sourceEpsilon cauchySigma +
      referenceFailure) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        ((initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent
          n r 7 N nodeBound energyBound biasBound sourceEpsilon cauchySigma ∩
          (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReferenceBadEvent
            target n r referenceEpsilon)ᶜ) ∩
          (fullEntryDirectTaylorHighResidualShellEvent target B A W H sourceDelta tau
            ((1 + sourceDelta + tau) * (Real.sqrt (n : ℝ) * amplitudeCap))
            (Real.sqrt (n : ℝ) * amplitudeCap) residualFloor ∩
            initializationStandardizedOutputAmplitudeEnergyShellEvent n r amplitudeCap)) := by
  apply target.
    measureReal_rowEnergyActualReference_inter_fullEntryHighShell_inter_amplitude_lower_of_complTails
    nodeBound energyBound biasBound sourceEpsilon cauchySigma referenceEpsilon N
    B A W H sourceDelta tau
      ((1 + sourceDelta + tau) * (Real.sqrt (n : ℝ) * amplitudeCap))
      (Real.sqrt (n : ℝ) * amplitudeCap) residualFloor amplitudeCap
  · exact initialization_complexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent_compl_measureReal_le
      n r N nodeBound energyBound biasBound sourceEpsilon cauchySigma hn hr hN hnodeBound
        henergyBound hbiasBound hsourceEpsilon hcauchySigma
  · exact href
  · exact target.fullEntryDirectTaylorHighShell_inter_amplitude_prob_lower_of_trigonometricFiveRowGram
      B A W H rowDetThreshold sourceDelta tau amplitudeCap residualFloor sourceSigma
      hB hA hW hH hn hsourceDelta htau hsourceSigma hsourceSigma_lower hamplitudeCap

end RealTrigPolynomial

end

end MMNNTrain
