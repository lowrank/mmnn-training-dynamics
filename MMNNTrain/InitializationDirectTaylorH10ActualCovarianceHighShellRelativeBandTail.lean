import MMNNTrain.InitializationDirectTaylorH10ActualCovarianceHighShellTail
import MMNNTrain.InitializationOuterFeatureMatrixFiberGaussianChordRelativeBandExplicitMargin
import MMNNTrain.InitializationTrigonometricFiveGramMarginTailBridge

/-!
The general-width relative-band five-row tail inserted into the direct-Taylor
actual-covariance shell-first ledger.  This leaves only the scalar choice of a
population determinant floor, mesh slack, and inverse-logarithmic schedule.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

private abbrev directTaylorH10RelativeBandCharge
    (n r : ℕ) (rowDelta rowEta : ℝ) : ℝ :=
  initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
    n r rowDelta rowEta

/-- A quantitative five-row population floor and relative-band mesh slack
give the literal direct-Taylor H10 shell-first probability ledger at arbitrary
positive widths. -/
theorem
    exists_measureReal_directTaylorH10ActualCovarianceHighShell_logarithmic_of_relativeBand
    {n r M : ℕ} (target : RealTrigPolynomial) (N : ℕ) (strictTau : ℝ)
    (hn : n ≠ 0) (hr : r ≠ 0) (hN : 0 < N) (hM : 10 ≤ M) (hstrictTau : 0 ≤ strictTau)
    {cauchyDelta : ℝ} (hcauchyDelta : 0 < cauchyDelta)
    (hnodeBudget : cauchyDelta / 2 < 8 * (complexDiskLatticeNodeTailCount r N : ℝ))
    (henergyBudget : cauchyDelta / 2 ≤ 4 * (r : ℝ) * (n : ℝ))
    (hbiasBudget : cauchyDelta ≤ 4 * (r : ℝ))
    (houtputBudget : cauchyDelta ≤ 8 * (n : ℝ) * (complexDiskLatticeMesh 7 N).card)
    (houterBudget : cauchyDelta ≤ 4 * (n : ℝ) * (r : ℝ))
    (scaleA sourceD tailD : ℝ) (hsourceD : 0 ≤ sourceD) (htailD : 0 ≤ tailD)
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
    (B A W H targetDetFloor : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    {targetDetFailure : ℝ}
    (htargetDet :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationOuterFeatureMatrixFiberTargetBasisTestReferenceDetLowerEvent
          target n r targetDetFloor)ᶜ ≤ targetDetFailure)
    (sourceDetFloor rowEpsilon sourceDelta sourceTau amplitudeCap residualFloor sigma : ℝ)
    (hsourceDetFloor : 0 ≤ sourceDetFloor)
    (hsourceDet : sourceDetFloor ≤
      (initializationOuterFeatureMatrixFiberFivePopulationReference n r).det)
    (rowDelta rowEta : ℝ) (hrowDelta : 0 ≤ rowDelta)
    (hrowDelta_lt_one : rowDelta < 1)
    (hrowDelta_rank : 2 / (9 * (r : ℝ) + 2) ≤ rowDelta) (hrowEta : 0 ≤ rowEta)
    (hrowSlack : ∀ _ _ : Fin 5, (n : ℝ) * 4 *
      initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
        n rowDelta rowEta < relativeBandReferenceEntryRadius n sourceDetFloor)
    (hrowEpsilon : 0 ≤ rowEpsilon)
    (hrowMargin : 0 ≤ relativeBandReferenceQuadraticMargin n sourceDetFloor / 2 -
      5 * rowEpsilon)
    (hsourceDelta : 0 < sourceDelta) (hsourceTau : 0 < sourceTau)
    (hsigma : 0 < sigma)
    (hsigmaLower : sigma ^ 2 ≤
      ((relativeBandReferenceQuadraticMargin n sourceDetFloor / 2 - 5 * rowEpsilon) ^ 5 /
        (n : ℝ) ^ 5) / 1875)
    (hamplitudeCap : 0 ≤ amplitudeCap) :
    ∃ rowN : ℕ, ∃ rowFailureBudget : ℝ, 0 < rowN ∧ 0 < rowFailureBudget ∧
      rowFailureBudget ≤ 4 * (n : ℝ) * (r : ℝ) ∧
      1 -
          (fullEntryGaussianFailureBudget n r B A W H +
            (50 * Real.exp (-rowEpsilon ^ 2 /
              (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1)) +
              (((rowN + 1 : ℕ) : ℝ) ^ 2 *
                  directTaylorH10RelativeBandCharge n r rowDelta rowEta +
                rowFailureBudget / 2)) +
            ((ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
              ENNReal.ofReal (2 * residualFloor)) ^ 5).toReal +
            ∑ _k : Fin n, 2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ))) +
            (logarithmicTailTolerance n sourceD + 2 * cauchyDelta +
              logarithmicTailTolerance n tailD) +
            (2 * cauchyDelta + logarithmicTailTolerance n tailD) + targetDetFailure) ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          (initializationDirectTaylorH10ActualCovarianceHighShellGoodEvent target n r M
            B A W H strictTau
            (sourceOutputMarkovRadius n sourceD + strictComplementMarkovRadius n scaleA tailD)
            (strictComplementMarkovRadius n scaleA tailD) targetDetFloor sourceDelta sourceTau
            ((1 + sourceDelta + sourceTau) * (Real.sqrt (n : ℝ) * amplitudeCap))
            (Real.sqrt (n : ℝ) * amplitudeCap) residualFloor) := by
  obtain ⟨rowN, rowFailureBudget, hrowN, hrowFailureBudget,
      hrowFailureBudget_le, hfiniteTail⟩ :=
    exists_relativeBandReferenceTail_fiveGramMargin_explicitMargin
      ⟨0, Nat.pos_of_ne_zero hn⟩ hn (Nat.pos_of_ne_zero hr) rowDelta rowEta hrowDelta
      hrowDelta_lt_one
      hrowDelta_rank hrowEta hsourceDetFloor hsourceDet hrowSlack hrowEpsilon
  refine ⟨rowN, rowFailureBudget, hrowN, hrowFailureBudget, hrowFailureBudget_le, ?_⟩
  apply measureReal_directTaylorH10ActualCovarianceHighShell_logarithmic_of_trigFiveTail_shellFirst
    target N strictTau hn hr hN hM hstrictTau hcauchyDelta hnodeBudget henergyBudget
    hbiasBudget houtputBudget houterBudget scaleA sourceD tailD hsourceD htailD hlog hscale
    B A W H targetDetFloor hB hA hW hH htargetDet
    ((relativeBandReferenceQuadraticMargin n sourceDetFloor / 2 - 5 * rowEpsilon) ^ 5 /
      (n : ℝ) ^ 5)
    sourceDelta sourceTau amplitudeCap residualFloor sigma
    (50 * Real.exp (-rowEpsilon ^ 2 /
      (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1)) +
      (((rowN + 1 : ℕ) : ℝ) ^ 2 *
        directTaylorH10RelativeBandCharge n r rowDelta rowEta + rowFailureBudget / 2))
    hsourceDelta hsourceTau hsigma hsigmaLower hamplitudeCap
  exact
    (sourceTrigonometricFiveRowGramDetEvent_compl_measureReal_le_finiteFiveGramMarginBad
      (gamma := relativeBandReferenceQuadraticMargin n sourceDetFloor / 2) hn hrowMargin).trans
      hfiniteTail

end RealTrigPolynomial

end

end MMNNTrain
