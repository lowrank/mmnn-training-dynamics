import MMNNTrain.InitializationDirectTaylorH10ActualCovarianceHighShellTail
import MMNNTrain.InitializationLogarithmicRankDirectTaylorH10CommonShellData

/-!
The source five-row and target-reference determinant tails can be substituted
directly into the actual direct-Taylor `H^10` high-shell ledger.  This removes
both abstract determinant-failure parameters at a fixed logarithmic width.

The continuous residual-shell probability and the scalar Cauchy/H10 schedule
are deliberately retained as hypotheses: neither follows from the two finite
determinant tails.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- At a literal logarithmic hidden rank, the common source/target determinant
data supplies the two determinant charges in the actual high-shell event.
The remaining displayed hypotheses are exactly the independent Cauchy/H10 and
residual-shell inputs of the existing probability ledger. -/
theorem
    measureReal_directTaylorH10ActualCovarianceHighShell_logarithmic_of_commonShellData
    {n r M : ℕ} (target : RealTrigPolynomial) (R sourceD targetD : ℝ)
    (sourceFloor sourceDelta sourceRho sourceSigma targetFloor targetTolerance : ℝ)
    (hrank : r = logarithmicHiddenRank R n)
    (hsourceData : directTaylorH10SourceShellCalibrationData
      R sourceD sourceFloor sourceDelta sourceRho sourceSigma n)
    (htargetData : directTaylorH10TargetDeterminantTailData
      target R targetD targetFloor targetTolerance n)
    (N : ℕ) (strictTau : ℝ)
    (hn : n ≠ 0) (hr : r ≠ 0) (hN : 0 < N) (hM : 10 ≤ M) (hstrictTau : 0 ≤ strictTau)
    {cauchyDelta : ℝ} (hcauchyDelta : 0 < cauchyDelta)
    (hnodeBudget : cauchyDelta / 2 < 8 * (complexDiskLatticeNodeTailCount r N : ℝ))
    (henergyBudget : cauchyDelta / 2 ≤ 4 * (r : ℝ) * (n : ℝ))
    (hbiasBudget : cauchyDelta ≤ 4 * (r : ℝ))
    (houtputBudget : cauchyDelta ≤ 8 * (n : ℝ) * (complexDiskLatticeMesh 7 N).card)
    (houterBudget : cauchyDelta ≤ 4 * (n : ℝ) * (r : ℝ))
    (scaleA tailD : ℝ) (hsourceD : 0 ≤ sourceD) (htailD : 0 ≤ tailD)
    (hlog : 1 < Real.log (n : ℝ))
    (hscale : strictTau * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ) +
        initializationDirectTaylorH10CauchyRemainderEnvelope n r N
          (complexDiskLatticeEnergyThreshold n r (cauchyDelta / 2))
          (initializationComplexDiskLatticeFullHiddenOuterFeatureOutputTailThreshold n N
            (initializationComplexDiskLatticeFullHiddenEnvelope n 7 N
              (complexDiskLatticeNodeThreshold r 7 N (cauchyDelta / 2))
              (complexDiskLatticeEnergyThreshold n r (cauchyDelta / 2))
              (initializationComplexDiskLatticeFullHiddenBiasThreshold n r cauchyDelta))
            cauchyDelta)
          (initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold n r
            cauchyDelta)
          M ≤ (Real.log (n : ℝ)) ^ scaleA)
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
        (initializationDirectTaylorH10ActualCovarianceHighShellGoodEvent target n r M
          B A W H strictTau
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
  have hledger :=
    measureReal_directTaylorH10ActualCovarianceHighShell_logarithmic_of_trigFiveTail_shellFirst
      target N strictTau hn hr hN hM hstrictTau hcauchyDelta hnodeBudget henergyBudget
      hbiasBudget houtputBudget houterBudget scaleA sourceD tailD hsourceD htailD hlog hscale
      B A W H
      (targetFloor - finiteTwoDeterminantEntrywiseLoss
        (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n
          (logarithmicHiddenRank R n)) targetTolerance)
      hB hA hW hH (le_of_lt htargetTail)
      ((sourceFloor / 2500) ^ 5) sourceDelta sourceTau amplitudeCap residualFloor sourceSigma
      (logarithmicTailTolerance n sourceD) hsourceDelta hsourceTau hsourceSigma
      hsourceSigmaLower hamplitudeCap (le_of_lt hsourceTail)
  simpa only using hledger

end RealTrigPolynomial

end

end MMNNTrain
