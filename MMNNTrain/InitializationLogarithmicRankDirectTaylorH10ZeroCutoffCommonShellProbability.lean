import MMNNTrain.InitializationDirectTaylorH10ActualCovarianceZeroCutoffLogDegree
import MMNNTrain.InitializationLogarithmicRankDirectTaylorH10CommonShellData

/-!
The canonical zero-cutoff direct-Taylor `H^10` high-shell probability ledger
at logarithmic hidden rank.

The earlier common-shell specialization still asked for a separate Cauchy
remainder-scale inequality.  At strict cutoff zero, the mesh-resolved
logarithmic degree already proves that inequality.  This file composes that
canonical degree choice with the existing common source five-row and target
determinant data, leaving only the genuinely independent finite mesh and
scalar tail parameters visible.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- At the logarithmic hidden rank, the common source/target determinant data
and the canonical zero-cutoff Cauchy degree give the literal actual-covariance
high-shell probability ledger.  In particular, no separately assumed Cauchy
remainder-scale inequality remains. -/
theorem
    measureReal_directTaylorH10ActualCovarianceHighShell_logarithmic_zeroCutoff_of_commonShellData
    {n r : ℕ} (target : RealTrigPolynomial) (R sourceD targetD : ℝ)
    (sourceFloor sourceDelta sourceRho sourceSigma targetFloor targetTolerance : ℝ)
    (hrank : r = logarithmicHiddenRank R n)
    (hsourceData : directTaylorH10SourceShellCalibrationData
      R sourceD sourceFloor sourceDelta sourceRho sourceSigma n)
    (htargetData : directTaylorH10TargetDeterminantTailData
      target R targetD targetFloor targetTolerance n)
    {cauchyDelta meshD tolerance scaleA tailD : ℝ}
    (hn : n ≠ 0) (hr : r ≠ 0) (hcauchyDelta : 0 < cauchyDelta)
    (hcauchyDeltaone : cauchyDelta ≤ 1) (hmeshD : 0 < meshD)
    (htolerance : 0 < tolerance) (hsourceD : 0 ≤ sourceD) (htailD : 0 ≤ tailD)
    (hlog : 1 < Real.log (n : ℝ))
    (htoleranceScale : tolerance ≤ (Real.log (n : ℝ)) ^ scaleA)
    (B A W H : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (sourceTau amplitudeCap residualFloor : ℝ)
    (hsourceDelta : 0 < sourceDelta) (hsourceTau : 0 < sourceTau)
    (hsourceSigma : 0 < sourceSigma) (hamplitudeCap : 0 ≤ amplitudeCap) :
    1 -
        (fullEntryGaussianFailureBudget n r B A W H +
          logarithmicTailTolerance n sourceD +
          ((ENNReal.ofReal ((√(2 * Real.pi) * sourceSigma)⁻¹) *
            ENNReal.ofReal (2 * residualFloor)) ^ 5).toReal +
          ∑ _k : Fin n, 2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ))) +
          (logarithmicTailTolerance n sourceD + 2 * cauchyDelta +
            logarithmicTailTolerance n tailD) +
          (2 * cauchyDelta + logarithmicTailTolerance n tailD) +
          logarithmicTailTolerance n targetD) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationDirectTaylorH10ActualCovarianceHighShellGoodEvent target n r
          (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoiceLogDegree
            n r cauchyDelta meshD tolerance)
          B A W H 0
          (sourceOutputMarkovRadius n sourceD + strictComplementMarkovRadius n scaleA tailD)
          (strictComplementMarkovRadius n scaleA tailD)
          (targetFloor - finiteTwoDeterminantEntrywiseLoss
            (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r)
            targetTolerance)
          sourceDelta sourceTau
          ((1 + sourceDelta + sourceTau) * (Real.sqrt (n : ℝ) * amplitudeCap))
          (Real.sqrt (n : ℝ) * amplitudeCap) residualFloor) := by
  subst r
  change
    (n : ℝ) ^ 5 * sourceFloor ≤
        (initializationOuterFeatureMatrixFiberFivePopulationReference n
          (logarithmicHiddenRank R n)).det ∧
      2 / (9 * (logarithmicHiddenRank R n : ℝ) + 2) ≤ sourceDelta ∧
      0 ≤ 9 * sourceRho * (n : ℝ) ∧
      (∀ i j : Fin 5, (n : ℝ) * 4 *
          initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
            n sourceDelta (9 * sourceRho * (n : ℝ)) <
          relativeBandReferenceEntryRadius n ((n : ℝ) ^ 5 * sourceFloor)) ∧
      0 ≤ (n : ℝ) * sourceFloor / 12500 ∧
      0 ≤ relativeBandReferenceQuadraticMargin n ((n : ℝ) ^ 5 * sourceFloor) / 2 -
        5 * ((n : ℝ) * sourceFloor / 12500) ∧
      sourceSigma ^ 2 ≤
        ((relativeBandReferenceQuadraticMargin n ((n : ℝ) ^ 5 * sourceFloor) / 2 -
          5 * ((n : ℝ) * sourceFloor / 12500)) ^ 5 / (n : ℝ) ^ 5) / 1875 ∧
      ((initializationProbabilitySpace n (logarithmicHiddenRank R n) :
        Measure (InitializationCoordinate n (logarithmicHiddenRank R n) → ℝ)).map
          (nonAmplitudeEnvironmentTuple n (logarithmicHiddenRank R n))).real
        (sourceTrigonometricFiveOutputAnalysisRowGramDetEvent (n := n)
          (r := logarithmicHiddenRank R n) ((sourceFloor / 2500) ^ 5))ᶜ <
          logarithmicTailTolerance n sourceD at hsourceData
  change
    0 < targetFloor - finiteTwoDeterminantEntrywiseLoss
        (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n
          (logarithmicHiddenRank R n)) targetTolerance ∧
      (initializationProbabilitySpace n (logarithmicHiddenRank R n) :
        Measure (InitializationCoordinate n (logarithmicHiddenRank R n) → ℝ)).real
        (initializationOuterFeatureMatrixFiberTargetBasisTestReferenceDetLowerEvent target n
          (logarithmicHiddenRank R n)
          (targetFloor - finiteTwoDeterminantEntrywiseLoss
            (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n
              (logarithmicHiddenRank R n)) targetTolerance))ᶜ <
          logarithmicTailTolerance n targetD at htargetData
  rcases hsourceData with ⟨_, _, _, _, _, _, hsourceSigmaSq, hsourceTail⟩
  rcases htargetData with ⟨_, htargetTail⟩
  have hsourceSigmaLower : sourceSigma ^ 2 ≤ (sourceFloor / 2500) ^ 5 / 1875 := by
    calc
      sourceSigma ^ 2 ≤
          ((relativeBandReferenceQuadraticMargin n ((n : ℝ) ^ 5 * sourceFloor) / 2 -
            5 * ((n : ℝ) * sourceFloor / 12500)) ^ 5 / (n : ℝ) ^ 5) / 1875 :=
        hsourceSigmaSq
      _ = (sourceFloor / 2500) ^ 5 / 1875 :=
        directTaylorH10SourceShell_smallBallThreshold_eq hn
  exact
    measureReal_initializationDirectTaylorH10ActualCovarianceHighShellGoodEvent_lower_zeroCutoff
      target hn hr hcauchyDelta hcauchyDeltaone hmeshD htolerance hsourceD htailD hlog
      htoleranceScale B A W H
      (targetFloor - finiteTwoDeterminantEntrywiseLoss
        (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n
          (logarithmicHiddenRank R n)) targetTolerance)
      hB hA hW hH (le_of_lt htargetTail)
      ((sourceFloor / 2500) ^ 5) sourceDelta sourceTau amplitudeCap residualFloor sourceSigma
      (logarithmicTailTolerance n sourceD) hsourceDelta hsourceTau hsourceSigma
      hsourceSigmaLower hamplitudeCap (le_of_lt hsourceTail)

end RealTrigPolynomial

end

end MMNNTrain
