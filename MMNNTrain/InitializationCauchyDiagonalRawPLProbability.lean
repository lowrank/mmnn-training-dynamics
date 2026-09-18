import MMNNTrain.InitializationCauchyDiagonalReferenceTailCompatibility
import MMNNTrain.InitializationCauchyDiagonalSourceResidualJointProbability
import MMNNTrain.InitializationCauchyRawPLHighShellProbability

/-!
The synchronized diagonal reference/tail selector is fed into the Cauchy
source/reference/high-shell ledger.  The output is a lower probability bound
for a literal *initial* PL event, not a stopped-GD result.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- The deterministic loss in the actual-reference determinant transfer is
nonnegative at nonnegative error tolerances. -/
theorem directTaylorActualReferenceDeterminantLoss_nonneg
    (target : RealTrigPolynomial) (n r : ℕ) {tolerance referenceEpsilon : ℝ}
    (htolerance : 0 ≤ tolerance) (hreferenceEpsilon : 0 ≤ referenceEpsilon) :
    0 ≤ target.directTaylorActualReferenceDeterminantLoss n r tolerance referenceEpsilon := by
  have hquadratic : 0 ≤ 2 * tolerance + tolerance ^ 2 := by
    exact add_nonneg (mul_nonneg (by norm_num) htolerance) (sq_nonneg tolerance)
  have hentry (i j : Fin 2) : 0 ≤
      target.directTaylorActualCovarianceEntryError tolerance referenceEpsilon i j := by
    unfold directTaylorActualCovarianceEntryError
    exact add_nonneg hreferenceEpsilon
      (mul_nonneg (mul_nonneg hquadratic (norm_nonneg _)) (norm_nonneg _))
  have h00 := hentry (0 : Fin 2) (0 : Fin 2)
  have h01 := hentry (0 : Fin 2) (1 : Fin 2)
  have h10 := hentry (1 : Fin 2) (0 : Fin 2)
  have h11 := hentry (1 : Fin 2) (1 : Fin 2)
  have hterm00 : 0 ≤
      |(initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r) 0 0| *
        target.directTaylorActualCovarianceEntryError tolerance referenceEpsilon 1 1 :=
    mul_nonneg (abs_nonneg _) h11
  have hterm11 : 0 ≤
      |(initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r) 1 1| *
        target.directTaylorActualCovarianceEntryError tolerance referenceEpsilon 0 0 :=
    mul_nonneg (abs_nonneg _) h00
  have hterm01 : 0 ≤
      |(initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r) 0 1| *
        target.directTaylorActualCovarianceEntryError tolerance referenceEpsilon 1 0 :=
    mul_nonneg (abs_nonneg _) h10
  have hterm10 : 0 ≤
      |(initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r) 1 0| *
        target.directTaylorActualCovarianceEntryError tolerance referenceEpsilon 0 1 :=
    mul_nonneg (abs_nonneg _) h01
  have htermDiag : 0 ≤
      target.directTaylorActualCovarianceEntryError tolerance referenceEpsilon 0 0 *
        target.directTaylorActualCovarianceEntryError tolerance referenceEpsilon 1 1 :=
    mul_nonneg h00 h11
  have htermOffDiag : 0 ≤
      target.directTaylorActualCovarianceEntryError tolerance referenceEpsilon 0 1 *
        target.directTaylorActualCovarianceEntryError tolerance referenceEpsilon 1 0 :=
    mul_nonneg h01 h10
  unfold directTaylorActualReferenceDeterminantLoss
  linarith

/-- A positive raw determinant threshold at the half-reference baseline
already forces the population-reference determinant to be positive. -/
theorem directTaylorActualReferenceDeterminant_pos_of_halfThreshold_pos
    (target : RealTrigPolynomial) (n r : ℕ) {tolerance referenceEpsilon : ℝ}
    (htolerance : 0 ≤ tolerance) (hreferenceEpsilon : 0 ≤ referenceEpsilon)
    (hthreshold : 0 < target.directTaylorActualReferenceDeterminantThreshold n r
      ((initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r).det / 2)
      tolerance referenceEpsilon) :
    0 < (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r).det := by
  have hloss := target.directTaylorActualReferenceDeterminantLoss_nonneg n r
    htolerance hreferenceEpsilon
  rw [target.directTaylorActualReferenceDeterminantThreshold_eq_sub_loss] at hthreshold
  linarith

/-- Positive centered target energy, the calibrated diagonal Cauchy tail,
and a compatible high-residual shell give a direct lower probability for the
initialized raw population-gradient PL event.  All remaining scalar
high-shell choices are displayed hypotheses. -/
theorem exists_diagonal_rawPLHighShellEvent_lower_of_centeredTargetL2Energy_pos
    (target : RealTrigPolynomial) (henergy : 0 < target.centeredTargetL2Energy)
    {q : ℝ} (hq : 0 < q)
    (B A W H rowDetThreshold sourceDelta tau amplitudeCap residualFloor sourceSigma : ℕ → ℝ)
    (hB : ∀ t, 0 ≤ B t) (hA : ∀ t, 0 ≤ A t) (hW : ∀ t, 0 ≤ W t)
    (hH : ∀ t, 0 ≤ H t) (hsourceDelta : ∀ t, 0 < sourceDelta t)
    (htau : ∀ t, 0 < tau t) (hsourceSigma : ∀ t, 0 < sourceSigma t)
    (hsourceSigma_lower : ∀ t, sourceSigma t ^ 2 ≤ rowDetThreshold t / 1875)
    (hamplitudeCap : ∀ t, 0 ≤ amplitudeCap t)
    (nodeBound energyBound biasBound sourceEpsilon cauchySigma : ℕ → ℝ)
    (hnodeBound : ∀ t, 0 < nodeBound t) (henergyBound : ∀ t, 0 ≤ energyBound t)
    (hbiasBound : ∀ t, 0 ≤ biasBound t) (hsourceEpsilon : ∀ t, 0 ≤ sourceEpsilon t)
    (hcauchySigma : ∀ t, 0 ≤ cauchySigma t)
    (relativeError : ℝ) (hrelativeError_nonneg : 0 ≤ relativeError)
    (hrelativeError : relativeError < 1)
    (hshellBudget : ∃ minWidth : ℕ, ∀ t : ℕ, minWidth ≤ t →
      (1 + sourceDelta t + tau t) * (Real.sqrt (t : ℝ) * amplitudeCap t) +
          (sourceDelta t + tau t) * (Real.sqrt (t : ℝ) * amplitudeCap t) ≤
        relativeError * residualFloor t) :
    ∃ t N : ℕ, ∃ relativeBandDelta eta failureBudget tolerance epsilon rho : ℝ,
      5 ≤ t ∧ 0 < N ∧ 0 < relativeBandDelta ∧ relativeBandDelta < 1 ∧
      2 / (9 * (t : ℝ) + 2) ≤ relativeBandDelta ∧ 0 ≤ eta ∧
      0 < failureBudget ∧ failureBudget ≤ 4 * (t : ℝ) * (t : ℝ) ∧
      target.centeredTargetL2BasisRepresentativeEnvelope ^ 2 *
        (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
            t relativeBandDelta eta +
          initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
            t t N (initializationAllHiddenWeightRowEnergyThreshold t t failureBudget)) ≤ rho ∧
      target.targetBasisTestPopulationReferenceRelativeBandHiddenEnergyFailure
        t t N relativeBandDelta eta epsilon failureBudget < q ∧
      0 < tolerance ∧ 0 < epsilon ∧ 0 < rho ∧
      0 < target.directTaylorActualReferenceDeterminantThreshold t t
        ((initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target t t).det / 2)
        tolerance (epsilon + rho) ∧
      0 < target.directTaylorActualReferenceRawPLCoefficient t t
        ((initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target t t).det / 2)
        tolerance (epsilon + rho) ∧
      1 - (fullEntryGaussianFailureBudget t t (B t) (A t) (W t) (H t) +
        ((initializationProbabilitySpace t t : Measure (InitializationCoordinate t t → ℝ)).map
          (nonAmplitudeEnvironmentTuple t t)
          (sourceTrigonometricFiveOutputAnalysisRowGramDetEvent (n := t) (r := t)
            (rowDetThreshold t))ᶜ +
          (ENNReal.ofReal ((Real.sqrt (2 * Real.pi) * sourceSigma t)⁻¹) *
            ENNReal.ofReal (2 * residualFloor t)) ^ 5).toReal +
        ∑ _k : Fin t, 2 * Real.exp (-amplitudeCap t ^ 2 / (2 * (1 / 3 : ℝ))) +
        cauchyRowEnergyFailure t t N (nodeBound t) (energyBound t) (biasBound t)
          (sourceEpsilon t) (cauchySigma t) + q) ≤
        (initializationProbabilitySpace t t : Measure (InitializationCoordinate t t → ℝ)).real
          (initializationCauchyRawPLHighShellEvent target t t
            ((initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target t t).det / 2)
            tolerance (epsilon + rho) relativeError) := by
  obtain ⟨minWidth, hshellBudget⟩ := hshellBudget
  obtain ⟨t, N, relativeBandDelta, eta, failureBudget, tolerance, epsilon, rho,
    ht, htmin, hN, hdelta, hdelta_lt_one, hdelta_rank, heta, hfailureBudget,
    hfailureBudget_le, hbudget, hfailure, htolerance, hepsilon, hrho, hthreshold,
    hcoefficient⟩ :=
    target.exists_diagonal_relativeBandData_and_rawPLMargins_ge_of_centeredTargetL2Energy_pos
      henergy minWidth hq
  let highRadius := (1 + sourceDelta t + tau t) * (Real.sqrt (t : ℝ) * amplitudeCap t)
  let amplitudeRadius := Real.sqrt (t : ℝ) * amplitudeCap t
  have htpos : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have hne : t ≠ 0 := Nat.ne_of_gt htpos
  have hreferenceEpsilon : 0 ≤ epsilon + rho := by linarith
  have hreferenceDet_pos :=
    target.directTaylorActualReferenceDeterminant_pos_of_halfThreshold_pos t t
      htolerance.le hreferenceEpsilon hthreshold
  have hdet :
      (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target t t).det / 2 ≤
        (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target t t).det := by
    linarith
  let M := initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureDirectTaylorLogDegree
    t t N (energyBound t) (sourceEpsilon t) (cauchySigma t) tolerance
  have hcertificate :
      InitializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureDirectTaylorExplicitTailDegreeCertificate
        t t N (energyBound t) (sourceEpsilon t) (cauchySigma t) M tolerance := by
    simpa only [M] using
      initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureDirectTaylorExplicitTailDegreeCertificate_of_logDegree
        t t N (energyBound t) (sourceEpsilon t) (cauchySigma t) tolerance
          (hcauchySigma t) htolerance
  have hledger := target.measureReal_diagonal_rowEnergyActualReference_inter_trigonometricFiveHighShell_lower
    (B t) (A t) (W t) (H t) (rowDetThreshold t) (sourceDelta t) (tau t)
      (amplitudeCap t) (residualFloor t) (sourceSigma t)
      (hB t) (hA t) (hW t) (hH t) (hsourceDelta t) (htau t) (hsourceSigma t)
      (hsourceSigma_lower t) (hamplitudeCap t) ht
      (nodeBound t) (energyBound t) (biasBound t) (sourceEpsilon t) (cauchySigma t)
      hN (hnodeBound t) (henergyBound t) (hbiasBound t) (hsourceEpsilon t)
      (hcauchySigma t) relativeBandDelta eta epsilon rho failureBudget q
      hdelta.le hdelta_lt_one hdelta_rank heta hepsilon.le hfailureBudget hfailureBudget_le
      hbudget hfailure
  refine ⟨t, N, relativeBandDelta, eta, failureBudget, tolerance, epsilon, rho,
    ht, hN, hdelta, hdelta_lt_one, hdelta_rank, heta, hfailureBudget,
    hfailureBudget_le, hbudget, hfailure, htolerance, hepsilon, hrho, hthreshold,
    hcoefficient, ?_⟩
  apply target.measureReal_cauchyRawPLHighShellEvent_lower
    hne N (nodeBound t) (energyBound t) (biasBound t) (sourceEpsilon t) (cauchySigma t)
    hN (hcauchySigma t) M
    tolerance (epsilon + rho)
    ((initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target t t).det / 2)
    hcertificate hdet hthreshold.le relativeError hrelativeError_nonneg hrelativeError
    hcoefficient.le (B t) (A t) (W t) (H t) (sourceDelta t) (tau t)
    highRadius amplitudeRadius (residualFloor t) (hH t) (hW t) (hsourceDelta t) (htau t)
  · change highRadius + (sourceDelta t + tau t) * amplitudeRadius ≤
      relativeError * residualFloor t
    exact hshellBudget t htmin
  · simpa only [highRadius, amplitudeRadius] using hledger

end RealTrigPolynomial

end

end MMNNTrain
