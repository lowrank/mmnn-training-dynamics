import MMNNTrain.InitializationCauchySourceResidualJointProbability
import MMNNTrain.InitializationCauchyRelativeBandHiddenEnergyFailureBudget

/-!
The diagonal relative-band reference tail is inserted into the three-way
Cauchy-source/reference/residual-shell event used by the raw first-kick PL
bridge.  All charges remain explicit and no independence is used.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- The calibrated diagonal relative-band reference failure and the
trigonometric residual shell give an explicit lower probability for the full
Cauchy source-error/reference/residual event. -/
theorem measureReal_diagonal_rowEnergyActualReference_inter_trigonometricFiveHighShell_lower
    (target : RealTrigPolynomial) {t N : ℕ}
    (B A W H rowDetThreshold sourceDelta tau amplitudeCap residualFloor sourceSigma : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hsourceDelta : 0 < sourceDelta) (htau : 0 < tau)
    (hsourceSigma : 0 < sourceSigma)
    (hsourceSigma_lower : sourceSigma ^ 2 ≤ rowDetThreshold / 1875)
    (hamplitudeCap : 0 ≤ amplitudeCap)
    (ht : 5 ≤ t) (nodeBound energyBound biasBound sourceEpsilon cauchySigma : ℝ)
    (hN : 0 < N) (hnodeBound : 0 < nodeBound) (henergyBound : 0 ≤ energyBound)
    (hbiasBound : 0 ≤ biasBound) (hsourceEpsilon : 0 ≤ sourceEpsilon)
    (hcauchySigma : 0 ≤ cauchySigma)
    (relativeBandDelta eta epsilon rho failureBudget q : ℝ)
    (hrelativeBandDelta : 0 ≤ relativeBandDelta)
    (hrelativeBandDelta_lt_one : relativeBandDelta < 1)
    (hrelativeBandDelta_rank : 2 / (9 * (t : ℝ) + 2) ≤ relativeBandDelta)
    (heta : 0 ≤ eta) (hepsilon : 0 ≤ epsilon)
    (hfailureBudget : 0 < failureBudget)
    (hfailureBudget_le : failureBudget ≤ 4 * (t : ℝ) * (t : ℝ))
    (hbudget : target.centeredTargetL2BasisRepresentativeEnvelope ^ 2 *
      (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
          t relativeBandDelta eta +
        initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
          t t N (initializationAllHiddenWeightRowEnergyThreshold t t failureBudget)) ≤ rho)
    (hfailure : target.targetBasisTestPopulationReferenceRelativeBandHiddenEnergyFailure
      t t N relativeBandDelta eta epsilon failureBudget < q) :
    1 - (fullEntryGaussianFailureBudget t t B A W H +
      ((initializationProbabilitySpace t t : Measure (InitializationCoordinate t t → ℝ)).map
        (nonAmplitudeEnvironmentTuple t t)
        (sourceTrigonometricFiveOutputAnalysisRowGramDetEvent (n := t) (r := t)
          rowDetThreshold)ᶜ +
        (ENNReal.ofReal ((Real.sqrt (2 * Real.pi) * sourceSigma)⁻¹) *
          ENNReal.ofReal (2 * residualFloor)) ^ 5).toReal +
      ∑ _k : Fin t, 2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ))) +
      cauchyRowEnergyFailure t t N nodeBound energyBound biasBound sourceEpsilon cauchySigma +
      q) ≤
      (initializationProbabilitySpace t t : Measure (InitializationCoordinate t t → ℝ)).real
        ((initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent
          t t 7 N nodeBound energyBound biasBound sourceEpsilon cauchySigma ∩
          (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReferenceBadEvent
            target t t (epsilon + rho))ᶜ) ∩
          fullEntryDirectTaylorHighResidualShellEvent target B A W H sourceDelta tau
            ((1 + sourceDelta + tau) * (Real.sqrt (t : ℝ) * amplitudeCap))
            (Real.sqrt (t : ℝ) * amplitudeCap) residualFloor) := by
  have htpos : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have htne : t ≠ 0 := Nat.ne_of_gt htpos
  let k : Fin t := ⟨0, htpos⟩
  have hthreshold_nonneg : 0 ≤
      initializationAllHiddenWeightRowEnergyThreshold t t failureBudget :=
    initializationAllHiddenWeight_rowEnergyThreshold_nonneg
      t t htne htne hfailureBudget hfailureBudget_le
  have hrefBase := measureReal_targetBasisTestPopulationReferenceBadEvent_le_relativeBand
    k htne htpos hN target relativeBandDelta eta
      (initializationAllHiddenWeightRowEnergyThreshold t t failureBudget)
      epsilon rho hrelativeBandDelta hrelativeBandDelta_lt_one hrelativeBandDelta_rank heta
      hthreshold_nonneg hepsilon hbudget
  have hrefCharge :
      (initializationProbabilitySpace t t : Measure (InitializationCoordinate t t → ℝ)).real
        (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReferenceBadEvent
          target t t (epsilon + rho)) ≤
        target.targetBasisTestPopulationReferenceRelativeBandHiddenEnergyFailure
          t t N relativeBandDelta eta epsilon failureBudget := by
    unfold targetBasisTestPopulationReferenceRelativeBandHiddenEnergyFailure
    rw [initializationAllHiddenWeight_rowEnergyTail_charge_eq_half_failureBudget
      t t htne htne hfailureBudget]
    exact hrefBase
  apply target.measureReal_rowEnergyActualReference_inter_trigonometricFiveHighShell_lower
    B A W H rowDetThreshold sourceDelta tau amplitudeCap residualFloor sourceSigma
    hB hA hW hH hsourceDelta htau hsourceSigma hsourceSigma_lower hamplitudeCap N
    nodeBound energyBound biasBound sourceEpsilon cauchySigma (epsilon + rho)
    htne htne hN hnodeBound henergyBound hbiasBound hsourceEpsilon hcauchySigma
  exact hrefCharge.trans (le_of_lt hfailure)

end RealTrigPolynomial

end

end MMNNTrain
