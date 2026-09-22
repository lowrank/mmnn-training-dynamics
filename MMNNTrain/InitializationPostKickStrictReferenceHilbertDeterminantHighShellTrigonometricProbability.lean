import MMNNTrain.InitializationPostKickStrictReferenceHilbertDeterminantHighShell
import MMNNTrain.InitializationTargetProjectionDirectTaylorHighShellFiveTailProbability
import MMNNTrain.InitializationFullEntryFactorialProbabilityCalibration
import MMNNTrain.InitializationFullEntryGaussianBudgetCalibration
import MMNNTrain.InitializationAmplitudeBudgetCalibration
import MMNNTrain.InitializationSmallBallBudgetCalibration
import MMNNTrain.InitializationEntryMarkovBudgetCalibration
import MMNNTrain.InitializationGeneralDeltaStrictComplementGlobalTailRate
import MMNNTrain.InitializationSourceOutputMarkovTailRate
import MMNNTrain.InitializationOuterFeatureMatrixFiberTargetBasisTestCenteredTailVariance
import MMNNTrain.InitializationOuterFeatureMatrixFiberGaussianChordDiagonalGridRelativeBandTailDecay
import MMNNTrain.InitializationTrigonometricFiveDiagonalTailEventually
import MMNNTrain.InitializationHiddenWeightRowEnergyTailCalibration

/-!
The synchronized high-shell probability ledger with its projected-high charge
instantiated by the existing trigonometric-five row-Gram tail.
-/

namespace MMNNTrain

open Filter MeasureTheory Set Topology
open scoped ENNReal

noncomputable section

namespace RealTrigPolynomial

/-- The explicit failure charge in the canonical synchronized
Hilbert/determinant probability ledger. -/
def initializationPostKickStrictReferenceHilbertDeterminantHighShellCanonicalFailureCharge
    (target : RealTrigPolynomial) (m s N : ℕ)
    (B A W H delta amplitudeCap residualFloor sigma rowTail eta tau epsilon sourceD tailD : ℝ) : ℝ :=
  fullEntryGaussianFailureBudget (2 + m) (1 + s) B A W H + rowTail +
    ((ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
      ENNReal.ofReal (2 * residualFloor)) ^ 5).toReal +
    ∑ _k : Fin (2 + m), 2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ))) +
    logarithmicTailTolerance (2 + m) sourceD +
    (2 * delta + logarithmicTailTolerance (2 + m) tailD) +
    (fullEntryGaussianFailureBudget (2 + m) (1 + s) B A W H +
      (1 / 3 : ℝ) *
        (Real.sqrt (1 + ((1 + s : ℕ) : ℝ) * W ^ 2) *
          Real.sqrt ((2 + m : ℕ) : ℝ)) ^ 2 /
        sourceOutputMarkovRadius (2 + m) sourceD ^ 2) +
    (8 * Real.exp (-epsilon ^ 2 /
      (2 * ∑ _q : Fin (2 + m), boundedIntervalSubgaussianVariance
        (-target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope (2 + m))
        (target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope (2 + m)))) +
      (((N + 1 : ℕ) : ℝ) ^ 2 *
        initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
          (2 + m) (1 + s) delta eta +
        2 * ((1 + s : ℕ) : ℝ) * ((2 + m : ℕ) : ℝ) *
          Real.exp (-(3 * tau / 2))))

/-- Every summand in the canonical synchronized probability charge is
nonnegative.  The only non-obvious input is the nonnegativity of the
caller-supplied row-tail upper bound. -/
theorem initializationPostKickStrictReferenceHilbertDeterminantHighShellCanonicalFailureCharge_nonneg
    (target : RealTrigPolynomial) (m s N : ℕ)
    (B A W H delta amplitudeCap residualFloor sigma rowDetThreshold rowTail eta tau epsilon
      sourceD tailD : ℝ)
    (hdelta : 0 ≤ delta) (hlog : 1 < Real.log ((2 + m : ℕ) : ℝ))
    (hrowTail :
      ((initializationProbabilitySpace (2 + m) (1 + s) :
        Measure (InitializationCoordinate (2 + m) (1 + s) → ℝ)).map
        (nonAmplitudeEnvironmentTuple (2 + m) (1 + s))).real
        (sourceTrigonometricFiveOutputAnalysisRowGramDetEvent (n := 2 + m) (r := 1 + s)
          rowDetThreshold)ᶜ ≤ rowTail) :
    0 ≤ initializationPostKickStrictReferenceHilbertDeterminantHighShellCanonicalFailureCharge
      target m s N B A W H delta amplitudeCap residualFloor sigma rowTail eta tau epsilon
        sourceD tailD := by
  have hrowTail_nonneg : 0 ≤ rowTail :=
    (measureReal_nonneg.trans hrowTail)
  have hlog_nonneg : 0 ≤ Real.log ((2 + m : ℕ) : ℝ) :=
    le_trans (by norm_num) hlog.le
  have hsource_radius :
      0 < sourceOutputMarkovRadius (2 + m) sourceD :=
    sourceOutputMarkovRadius_pos hlog
  have hsource_tol : 0 ≤ logarithmicTailTolerance (2 + m) sourceD := by
    unfold logarithmicTailTolerance
    exact Real.rpow_nonneg hlog_nonneg _
  have htail_tol : 0 ≤ logarithmicTailTolerance (2 + m) tailD := by
    unfold logarithmicTailTolerance
    exact Real.rpow_nonneg hlog_nonneg _
  have hfull : 0 ≤ fullEntryGaussianFailureBudget (2 + m) (1 + s) B A W H := by
    unfold fullEntryGaussianFailureBudget
    positivity
  have hrank :
      0 ≤ initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
        (2 + m) (1 + s) delta eta := by
    unfold initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
    exact add_nonneg
      (uniformFixedBlockGaussianChordRelativeBandUniversalCharge_nonneg (1 + s) delta)
      (by positivity)
  have hfinite_sum : 0 ≤
      ∑ _k : Fin (2 + m), 2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ))) := by
    positivity
  have hsmall_ball : 0 ≤
      ((ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
        ENNReal.ofReal (2 * residualFloor)) ^ 5).toReal := by
    exact ENNReal.toReal_nonneg
  have hmarkov : 0 ≤
      (1 / 3 : ℝ) *
        (Real.sqrt (1 + ((1 + s : ℕ) : ℝ) * W ^ 2) *
          Real.sqrt ((2 + m : ℕ) : ℝ)) ^ 2 /
        sourceOutputMarkovRadius (2 + m) sourceD ^ 2 := by
    positivity
  have hdelta_tail : 0 ≤
      2 * delta + logarithmicTailTolerance (2 + m) tailD :=
    add_nonneg (mul_nonneg (by norm_num) hdelta) htail_tol
  have hentry_markov : 0 ≤
      fullEntryGaussianFailureBudget (2 + m) (1 + s) B A W H + (1 / 3 : ℝ) *
        (Real.sqrt (1 + ((1 + s : ℕ) : ℝ) * W ^ 2) *
          Real.sqrt ((2 + m : ℕ) : ℝ)) ^ 2 /
        sourceOutputMarkovRadius (2 + m) sourceD ^ 2 :=
    add_nonneg hfull hmarkov
  have hrank_terms : 0 ≤
      (((N + 1 : ℕ) : ℝ) ^ 2 *
        initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
          (2 + m) (1 + s) delta eta +
        2 * ((1 + s : ℕ) : ℝ) * ((2 + m : ℕ) : ℝ) *
          Real.exp (-(3 * tau / 2))) := by
    exact add_nonneg
      (mul_nonneg (sq_nonneg _) hrank)
      (by positivity)
  have hdet_tail : 0 ≤
      8 * Real.exp (-epsilon ^ 2 /
        (2 * ∑ _q : Fin (2 + m), boundedIntervalSubgaussianVariance
          (-target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope (2 + m))
          (target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope (2 + m)))) +
        (((N + 1 : ℕ) : ℝ) ^ 2 *
          initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
            (2 + m) (1 + s) delta eta +
          2 * ((1 + s : ℕ) : ℝ) * ((2 + m : ℕ) : ℝ) *
            Real.exp (-(3 * tau / 2))) :=
    add_nonneg (by positivity) hrank_terms
  unfold initializationPostKickStrictReferenceHilbertDeterminantHighShellCanonicalFailureCharge
  have h1 : 0 ≤
      fullEntryGaussianFailureBudget (2 + m) (1 + s) B A W H + rowTail :=
    add_nonneg hfull hrowTail_nonneg
  have h2 : 0 ≤
      (fullEntryGaussianFailureBudget (2 + m) (1 + s) B A W H + rowTail) +
        ((ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
          ENNReal.ofReal (2 * residualFloor)) ^ 5).toReal :=
    add_nonneg h1 hsmall_ball
  have h3 : 0 ≤
      ((fullEntryGaussianFailureBudget (2 + m) (1 + s) B A W H + rowTail) +
        ((ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
          ENNReal.ofReal (2 * residualFloor)) ^ 5).toReal) +
        ∑ _k : Fin (2 + m), 2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ))) :=
    add_nonneg h2 hfinite_sum
  have h4 : 0 ≤
      (((fullEntryGaussianFailureBudget (2 + m) (1 + s) B A W H + rowTail) +
        ((ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
          ENNReal.ofReal (2 * residualFloor)) ^ 5).toReal) +
        ∑ _k : Fin (2 + m), 2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ)))) +
        logarithmicTailTolerance (2 + m) sourceD :=
    add_nonneg h3 hsource_tol
  have h5 := add_nonneg h4 hdelta_tail
  have h6 := add_nonneg h5 hentry_markov
  exact add_nonneg h6 hdet_tail

/-- The named charge is bounded by the sum of independently calibrated
component budgets.  Keeping the eight components explicit makes the later
logarithmic calibration compositional rather than another expanded union
bound proof. -/
theorem initializationPostKickStrictReferenceHilbertDeterminantHighShellCanonicalFailureCharge_le_of_component_bounds
    (target : RealTrigPolynomial) (m s N : ℕ)
    (B A W H delta amplitudeCap residualFloor sigma rowTail eta tau epsilon sourceD tailD : ℝ)
    (qfull qrow qsmall qamplitude qsource qcomplement qentry qdet : ℝ)
    (hfull : fullEntryGaussianFailureBudget (2 + m) (1 + s) B A W H ≤ qfull)
    (hrow : rowTail ≤ qrow)
    (hsmall :
      ((ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
        ENNReal.ofReal (2 * residualFloor)) ^ 5).toReal ≤ qsmall)
    (hamplitude :
      ∑ _k : Fin (2 + m), 2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ))) ≤
        qamplitude)
    (hsource : logarithmicTailTolerance (2 + m) sourceD ≤ qsource)
    (hcomplement : 2 * delta + logarithmicTailTolerance (2 + m) tailD ≤ qcomplement)
    (hentry : fullEntryGaussianFailureBudget (2 + m) (1 + s) B A W H +
      (1 / 3 : ℝ) *
        (Real.sqrt (1 + ((1 + s : ℕ) : ℝ) * W ^ 2) *
          Real.sqrt ((2 + m : ℕ) : ℝ)) ^ 2 /
        sourceOutputMarkovRadius (2 + m) sourceD ^ 2 ≤ qentry)
    (hdet :
      8 * Real.exp (-epsilon ^ 2 /
        (2 * ∑ _q : Fin (2 + m), boundedIntervalSubgaussianVariance
          (-target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope (2 + m))
          (target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope (2 + m)))) +
        (((N + 1 : ℕ) : ℝ) ^ 2 *
          initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
            (2 + m) (1 + s) delta eta +
          2 * ((1 + s : ℕ) : ℝ) * ((2 + m : ℕ) : ℝ) *
            Real.exp (-(3 * tau / 2))) ≤ qdet) :
    initializationPostKickStrictReferenceHilbertDeterminantHighShellCanonicalFailureCharge
      target m s N B A W H delta amplitudeCap residualFloor sigma rowTail eta tau epsilon
        sourceD tailD ≤
      qfull + qrow + qsmall + qamplitude + qsource + qcomplement + qentry + qdet := by
  unfold initializationPostKickStrictReferenceHilbertDeterminantHighShellCanonicalFailureCharge
  linarith

/-- Equal allocation of a common budget to the eight charge components gives
the corresponding bound on the complete synchronized failure charge. -/
theorem initializationPostKickStrictReferenceHilbertDeterminantHighShellCanonicalFailureCharge_le_of_equal_component_budget
    (target : RealTrigPolynomial) (m s N : ℕ)
    (B A W H delta amplitudeCap residualFloor sigma rowTail eta tau epsilon sourceD tailD q : ℝ)
    (hfull : fullEntryGaussianFailureBudget (2 + m) (1 + s) B A W H ≤ q / 8)
    (hrow : rowTail ≤ q / 8)
    (hsmall :
      ((ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
        ENNReal.ofReal (2 * residualFloor)) ^ 5).toReal ≤ q / 8)
    (hamplitude :
      ∑ _k : Fin (2 + m), 2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ))) ≤ q / 8)
    (hsource : logarithmicTailTolerance (2 + m) sourceD ≤ q / 8)
    (hcomplement : 2 * delta + logarithmicTailTolerance (2 + m) tailD ≤ q / 8)
    (hentry : fullEntryGaussianFailureBudget (2 + m) (1 + s) B A W H +
      (1 / 3 : ℝ) *
        (Real.sqrt (1 + ((1 + s : ℕ) : ℝ) * W ^ 2) *
          Real.sqrt ((2 + m : ℕ) : ℝ)) ^ 2 /
        sourceOutputMarkovRadius (2 + m) sourceD ^ 2 ≤ q / 8)
    (hdet :
      8 * Real.exp (-epsilon ^ 2 /
        (2 * ∑ _q : Fin (2 + m), boundedIntervalSubgaussianVariance
          (-target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope (2 + m))
          (target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope (2 + m)))) +
        (((N + 1 : ℕ) : ℝ) ^ 2 *
          initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
            (2 + m) (1 + s) delta eta +
          2 * ((1 + s : ℕ) : ℝ) * ((2 + m : ℕ) : ℝ) *
            Real.exp (-(3 * tau / 2))) ≤ q / 8) :
    initializationPostKickStrictReferenceHilbertDeterminantHighShellCanonicalFailureCharge
      target m s N B A W H delta amplitudeCap residualFloor sigma rowTail eta tau epsilon
        sourceD tailD ≤ q := by
  have hbound :=
    initializationPostKickStrictReferenceHilbertDeterminantHighShellCanonicalFailureCharge_le_of_component_bounds
      target m s N B A W H delta amplitudeCap residualFloor sigma rowTail eta tau epsilon sourceD tailD
      (q / 8) (q / 8) (q / 8) (q / 8) (q / 8) (q / 8) (q / 8) (q / 8)
      hfull hrow hsmall hamplitude hsource hcomplement hentry hdet
  calc
    initializationPostKickStrictReferenceHilbertDeterminantHighShellCanonicalFailureCharge
        target m s N B A W H delta amplitudeCap residualFloor sigma rowTail eta tau epsilon
          sourceD tailD ≤
        q / 8 + q / 8 + q / 8 + q / 8 + q / 8 + q / 8 + q / 8 + q / 8 := hbound
    _ = q := by ring

/-- The full-entry component is calibrated directly by the existing shared
Gaussian quantile, with no re-expansion of the finite coordinate union bound. -/
theorem initializationPostKickStrictReferenceHilbertDeterminantHighShell_fullEntryComponent_le_q_div_eight_of_sharedQuantile
    (m s : ℕ) (q : ℝ) (hq : 0 < q)
    (hbudget : q / 8 ≤
      2 * (fullEntryGaussianCoordinateCount (2 + m) (1 + s) : ℝ)) :
    fullEntryGaussianFailureBudget (2 + m) (1 + s)
      (fullEntryGaussianTrainableThreshold (2 + m) (1 + s) (q / 8))
      (fullEntryGaussianTrainableThreshold (2 + m) (1 + s) (q / 8))
      (fullEntryGaussianOuterThreshold (2 + m) (1 + s) (q / 8))
      (fullEntryGaussianTrainableThreshold (2 + m) (1 + s) (q / 8)) ≤ q / 8 := by
  exact fullEntryGaussianFailureBudget_le_sharedQuantile
    (2 + m) (1 + s) (by omega) (by omega) (by positivity) hbudget

/-- The shared full-entry, small-ball, and amplitude quantiles discharge four
of the eight canonical charge slots at once.  The remaining hypotheses are
kept explicit so this splice does not hide the row, source, complement,
entry-radius, or determinant estimates. -/
theorem initializationPostKickStrictReferenceHilbertDeterminantHighShellCanonicalFailureCharge_le_of_sharedQuantile_components
    (target : RealTrigPolynomial) (m s N : ℕ)
    (delta sigma rowTail eta tau epsilon sourceD tailD q : ℝ)
    (hq : 0 < q) (hq_le_one : q ≤ 1) (hsigma : 0 < sigma)
    (hrow : rowTail ≤ q / 8)
    (hsource : logarithmicTailTolerance (2 + m) sourceD ≤ q / 8)
    (hcomplement : 2 * delta + logarithmicTailTolerance (2 + m) tailD ≤ q / 8)
    (hentry :
      fullEntryGaussianFailureBudget (2 + m) (1 + s)
          (fullEntryGaussianTrainableThreshold (2 + m) (1 + s) (q / 8))
          (fullEntryGaussianTrainableThreshold (2 + m) (1 + s) (q / 8))
          (fullEntryGaussianOuterThreshold (2 + m) (1 + s) (q / 8))
          (fullEntryGaussianTrainableThreshold (2 + m) (1 + s) (q / 8)) +
        (1 / 3 : ℝ) *
          (Real.sqrt (1 + ((1 + s : ℕ) : ℝ) *
            (fullEntryGaussianOuterThreshold (2 + m) (1 + s) (q / 8)) ^ 2) *
            Real.sqrt ((2 + m : ℕ) : ℝ)) ^ 2 /
          sourceOutputMarkovRadius (2 + m) sourceD ^ 2 ≤ q / 8)
    (hdet :
      8 * Real.exp (-epsilon ^ 2 /
        (2 * ∑ _q : Fin (2 + m), boundedIntervalSubgaussianVariance
          (-target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope (2 + m))
          (target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope (2 + m)))) +
        (((N + 1 : ℕ) : ℝ) ^ 2 *
          initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
            (2 + m) (1 + s) delta eta +
          2 * ((1 + s : ℕ) : ℝ) * ((2 + m : ℕ) : ℝ) *
            Real.exp (-(3 * tau / 2))) ≤ q / 8) :
    initializationPostKickStrictReferenceHilbertDeterminantHighShellCanonicalFailureCharge
      target m s N
      (fullEntryGaussianTrainableThreshold (2 + m) (1 + s) (q / 8))
      (fullEntryGaussianTrainableThreshold (2 + m) (1 + s) (q / 8))
      (fullEntryGaussianOuterThreshold (2 + m) (1 + s) (q / 8))
      (fullEntryGaussianTrainableThreshold (2 + m) (1 + s) (q / 8)) delta
      (initializationAmplitudeCapSharedQuantile (2 + m) q)
      (initializationResidualFloorSharedQuantile sigma q) sigma rowTail eta tau epsilon
      sourceD tailD ≤ q := by
  have hfull :=
    initializationPostKickStrictReferenceHilbertDeterminantHighShell_fullEntryComponent_le_q_div_eight_of_sharedQuantile
      m s q hq (by
        have hcount : (2 : ℝ) ≤
            (fullEntryGaussianCoordinateCount (2 + m) (1 + s) : ℝ) := by
          norm_num [fullEntryGaussianCoordinateCount]
          have hm0 : 0 ≤ ((2 + m : ℕ) : ℝ) := Nat.cast_nonneg _
          have hs0 : 0 ≤ ((1 + s : ℕ) : ℝ) := Nat.cast_nonneg _
          have hms : 0 ≤ ((2 + m : ℕ) : ℝ) * ((1 + s : ℕ) : ℝ) :=
            mul_nonneg hm0 hs0
          nlinarith
        nlinarith)
  have hsmall := initializationSmallBallFailureBudget_le_q_div_eight
    hsigma hq hq_le_one
  have hn : 2 + m ≠ 0 := by omega
  have hamplitude := initializationAmplitudeFailureBudget_le_q_div_eight
    (2 + m) hn hq hq_le_one
  exact initializationPostKickStrictReferenceHilbertDeterminantHighShellCanonicalFailureCharge_le_of_equal_component_budget
    target m s N
      (fullEntryGaussianTrainableThreshold (2 + m) (1 + s) (q / 8))
      (fullEntryGaussianTrainableThreshold (2 + m) (1 + s) (q / 8))
      (fullEntryGaussianOuterThreshold (2 + m) (1 + s) (q / 8))
      (fullEntryGaussianTrainableThreshold (2 + m) (1 + s) (q / 8)) delta
      (initializationAmplitudeCapSharedQuantile (2 + m) q)
      (initializationResidualFloorSharedQuantile sigma q) sigma rowTail eta tau epsilon
      sourceD tailD q hfull hrow hsmall hamplitude hsource hcomplement hentry hdet

/-- The width-aware entry radius can be integrated into the canonical ledger
when it is dominated by the actual source radius.  The entry Gaussian
quantile is spent at `q / 16`, leaving the other seven slots at `q / 8`. -/
theorem initializationPostKickStrictReferenceHilbertDeterminantHighShellCanonicalFailureCharge_le_of_sharedQuantile_components_of_largerEntryRadius
    (target : RealTrigPolynomial) (m s N : ℕ)
    (delta sigma rowTail eta tau epsilon sourceD tailD q : ℝ)
    (hq : 0 < q) (hq_le_one : q ≤ 1) (hsigma : 0 < sigma)
    (hrow : rowTail ≤ q / 8)
    (hsource : logarithmicTailTolerance (2 + m) sourceD ≤ q / 8)
    (hcomplement : 2 * delta + logarithmicTailTolerance (2 + m) tailD ≤ q / 8)
    (hradius :
      initializationEntryMarkovRadiusSharedQuantile (2 + m) (1 + s)
          (fullEntryGaussianOuterThreshold (2 + m) (1 + s) (q / 16)) q ≤
        sourceOutputMarkovRadius (2 + m) sourceD)
    (hdet :
      8 * Real.exp (-epsilon ^ 2 /
        (2 * ∑ _q : Fin (2 + m), boundedIntervalSubgaussianVariance
          (-target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope (2 + m))
          (target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope (2 + m)))) +
        (((N + 1 : ℕ) : ℝ) ^ 2 *
          initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
            (2 + m) (1 + s) delta eta +
          2 * ((1 + s : ℕ) : ℝ) * ((2 + m : ℕ) : ℝ) *
            Real.exp (-(3 * tau / 2))) ≤ q / 8) :
    initializationPostKickStrictReferenceHilbertDeterminantHighShellCanonicalFailureCharge
      target m s N
      (fullEntryGaussianTrainableThreshold (2 + m) (1 + s) (q / 16))
      (fullEntryGaussianTrainableThreshold (2 + m) (1 + s) (q / 16))
      (fullEntryGaussianOuterThreshold (2 + m) (1 + s) (q / 16))
      (fullEntryGaussianTrainableThreshold (2 + m) (1 + s) (q / 16)) delta
      (initializationAmplitudeCapSharedQuantile (2 + m) q)
      (initializationResidualFloorSharedQuantile sigma q) sigma rowTail eta tau epsilon
      sourceD tailD ≤ q := by
  have hn : 2 + m ≠ 0 := by omega
  have hr : 1 + s ≠ 0 := by omega
  have hfull :
      fullEntryGaussianFailureBudget (2 + m) (1 + s)
          (fullEntryGaussianTrainableThreshold (2 + m) (1 + s) (q / 16))
          (fullEntryGaussianTrainableThreshold (2 + m) (1 + s) (q / 16))
          (fullEntryGaussianOuterThreshold (2 + m) (1 + s) (q / 16))
          (fullEntryGaussianTrainableThreshold (2 + m) (1 + s) (q / 16)) ≤ q / 8 := by
    have hcount : (2 : ℝ) ≤
        (fullEntryGaussianCoordinateCount (2 + m) (1 + s) : ℝ) := by
      norm_num [fullEntryGaussianCoordinateCount]
      have hm0 : 0 ≤ ((2 + m : ℕ) : ℝ) := Nat.cast_nonneg _
      have hs0 : 0 ≤ ((1 + s : ℕ) : ℝ) := Nat.cast_nonneg _
      have hms : 0 ≤ ((2 + m : ℕ) : ℝ) * ((1 + s : ℕ) : ℝ) :=
        mul_nonneg hm0 hs0
      nlinarith
    have hfull' := fullEntryGaussianFailureBudget_le_sharedQuantile
      (2 + m) (1 + s) hn hr (δ := q / 16) (by positivity)
      (by nlinarith [hcount])
    exact hfull'.trans (by nlinarith)
  have hsmall := initializationSmallBallFailureBudget_le_q_div_eight
    hsigma hq hq_le_one
  have hamplitude := initializationAmplitudeFailureBudget_le_q_div_eight
    (2 + m) hn hq hq_le_one
  have hentry := initializationEntryComponent_le_q_div_eight_of_sharedQuantiles_of_largerRadius
    (n := 2 + m) (r := 1 + s)
    (W := fullEntryGaussianOuterThreshold (2 + m) (1 + s) (q / 16))
    (q := q) (R := sourceOutputMarkovRadius (2 + m) sourceD)
    hn hr hq hq_le_one hradius
  exact initializationPostKickStrictReferenceHilbertDeterminantHighShellCanonicalFailureCharge_le_of_equal_component_budget
    target m s N
      (fullEntryGaussianTrainableThreshold (2 + m) (1 + s) (q / 16))
      (fullEntryGaussianTrainableThreshold (2 + m) (1 + s) (q / 16))
      (fullEntryGaussianOuterThreshold (2 + m) (1 + s) (q / 16))
      (fullEntryGaussianTrainableThreshold (2 + m) (1 + s) (q / 16)) delta
      (initializationAmplitudeCapSharedQuantile (2 + m) q)
      (initializationResidualFloorSharedQuantile sigma q) sigma rowTail eta tau epsilon
      sourceD tailD q hfull hrow hsmall hamplitude hsource hcomplement hentry hdet

/-- The determinant-side component of the synchronized charge is dominated by
the diagonal Gaussian-chord joint ledger after the exact target-test variance
identity is substituted. -/
theorem initializationPostKickStrictReferenceHilbertDeterminantHighShellDeterminantTail_le_of_diagonalLedger
    (target : RealTrigPolynomial) {t N : ℕ} (ht : t ≠ 0)
    (delta rho epsilon eta tau : ℝ) :
    8 * Real.exp (-epsilon ^ 2 /
      (2 * ∑ _q : Fin t, boundedIntervalSubgaussianVariance
        (-target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope t)
        (target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope t))) +
      (((N + 1 : ℕ) : ℝ) ^ 2 *
        initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
          t t delta eta +
        2 * (t : ℝ) * (t : ℝ) * Real.exp (-(3 * tau / 2))) ≤
      (((N + 1 : ℕ) : ℝ) ^ 2 *
        (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
          t t delta eta +
          8 * Real.exp (-epsilon ^ 2 /
            (2 * (target.centeredTargetL2BasisRepresentativeEnvelope ^ 4 / (t : ℝ)))))) +
        2 * (t : ℝ) * (t : ℝ) * Real.exp (-(3 * tau / 2)) := by
  have hvariance :
      (↑(∑ _q : Fin t, boundedIntervalSubgaussianVariance
        (-target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope t)
        (target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope t)) : ℝ) =
        target.centeredTargetL2BasisRepresentativeEnvelope ^ 4 / (t : ℝ) := by
    simpa only [NNReal.coe_sum] using targetBasisTestGramEntry_varianceSum_eq target ht
  have hrank : 0 ≤
      initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
        t t delta eta := by
    unfold initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
    exact add_nonneg
      (uniformFixedBlockGaussianChordRelativeBandUniversalCharge_nonneg t delta)
      (by positivity)
  have hgrid : 1 ≤ ((N + 1 : ℕ) : ℝ) ^ 2 := by
    have hN : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.succ_le_succ (Nat.zero_le N))
    nlinarith [sq_nonneg (((N + 1 : ℕ) : ℝ) - 1)]
  rw [hvariance]
  calc
    8 * Real.exp (-epsilon ^ 2 /
        (2 * (target.centeredTargetL2BasisRepresentativeEnvelope ^ 4 / (t : ℝ)))) +
        (((N + 1 : ℕ) : ℝ) ^ 2 *
          initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
            t t delta eta +
          2 * (t : ℝ) * (t : ℝ) * Real.exp (-(3 * tau / 2))) =
        1 * (8 * Real.exp (-epsilon ^ 2 /
          (2 * (target.centeredTargetL2BasisRepresentativeEnvelope ^ 4 / (t : ℝ))))) +
          (((N + 1 : ℕ) : ℝ) ^ 2 *
            initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
              t t delta eta +
            2 * (t : ℝ) * (t : ℝ) * Real.exp (-(3 * tau / 2))) := by ring
    _ ≤ ((N + 1 : ℕ) : ℝ) ^ 2 *
          (8 * Real.exp (-epsilon ^ 2 /
            (2 * (target.centeredTargetL2BasisRepresentativeEnvelope ^ 4 / (t : ℝ))))) +
          (((N + 1 : ℕ) : ℝ) ^ 2 *
            initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
              t t delta eta +
            2 * (t : ℝ) * (t : ℝ) * Real.exp (-(3 * tau / 2))) := by
      gcongr
    _ = (((N + 1 : ℕ) : ℝ) ^ 2 *
          (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
            t t delta eta +
            8 * Real.exp (-epsilon ^ 2 /
              (2 * (target.centeredTargetL2BasisRepresentativeEnvelope ^ 4 / (t : ℝ)))))) +
        2 * (t : ℝ) * (t : ℝ) * Real.exp (-(3 * tau / 2)) := by ring

/-- Along the diagonal logarithmic-rank schedule, the determinant component
of the synchronized charge is eventually below every fixed inverse-logarithmic
budget. -/
theorem eventually_initializationPostKickStrictReferenceHilbertDeterminantHighShellDeterminantTail_lt_logarithmicTailTolerance
    (target : RealTrigPolynomial) {a delta rho epsilon D : ℝ}
    (ha : 0 < a) (hdelta : 0 < delta) (hdelta_lt_one : delta < 1)
    (hrho : 0 < rho) (hepsilon : 0 < epsilon) (hD : 0 ≤ D) :
    ∀ᶠ t : ℕ in atTop,
      8 * Real.exp (-epsilon ^ 2 /
        (2 * ∑ _q : Fin t, boundedIntervalSubgaussianVariance
          (-target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope t)
          (target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope t))) +
        ((initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
            t t (t : ℝ) a + 1 : ℕ) : ℝ) ^ 2 *
          initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
            t t delta (9 * rho * (t : ℝ)) +
        2 * (t : ℝ) * (t : ℝ) * Real.exp (-(3 * (t : ℝ) / 2)) <
      logarithmicTailTolerance t D := by
  have hledger :=
    eventually_diagonalGaussianChord_jointFailureCharge_lt_logarithmicTailTolerance
      (K := 1) target ha hdelta hdelta_lt_one hrho hepsilon
        (by norm_num : (0 : ℝ) ≤ 1) hD
  have hlarge := (eventually_ge_atTop 1).and hledger
  filter_upwards [hlarge] with t ht
  have htge : 1 ≤ t := ht.1
  have hledger := ht.2
  have htne : t ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one htge)
  have hdet :=
    initializationPostKickStrictReferenceHilbertDeterminantHighShellDeterminantTail_le_of_diagonalLedger
      (N := initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
        t t (t : ℝ) a) target htne
      delta rho epsilon (9 * rho * (t : ℝ)) (t : ℝ)
  have hlt := hdet.trans_lt (by simpa only [one_mul] using hledger)
  simpa only [add_assoc] using hlt

/-- The ordinary source-output component of the canonical charge can be
allocated any fixed positive share of a width-independent budget once its
logarithmic exponent is positive. -/
theorem eventually_initializationPostKickStrictReferenceHilbertDeterminantHighShell_sourceTail_lt_q_div_eight
    {sourceD q : ℝ} (hsourceD : 0 < sourceD) (hq : 0 < q) :
    ∀ᶠ m : ℕ in atTop,
      logarithmicTailTolerance (2 + m) sourceD < q / 8 := by
  have hbase := eventually_logarithmicTailTolerance_lt
    (zeta := sourceD) (q := q / 8) hsourceD (by positivity)
  have hshift : ∀ᶠ m : ℕ in atTop,
      logarithmicTailTolerance (m + 2) sourceD < q / 8 := by
    simpa only [Function.comp_apply] using
      (tendsto_add_atTop_nat 2).eventually hbase
  simpa only [Nat.add_comm] using hshift

/-- The strict-complement component has the same fixed-budget calibration once
the deterministic `2 * delta` contribution is assigned a small enough share. -/
theorem eventually_initializationPostKickStrictReferenceHilbertDeterminantHighShell_complementTail_lt_q_div_eight
    {delta tailD q : ℝ} (htailD : 0 < tailD) (hq : 0 < q)
    (hdelta_budget : 2 * delta < q / 16) :
    ∀ᶠ m : ℕ in atTop,
      2 * delta + logarithmicTailTolerance (2 + m) tailD < q / 8 := by
  have hbase := eventually_logarithmicTailTolerance_lt
    (zeta := tailD) (q := q / 16) htailD (by positivity)
  have hshift : ∀ᶠ m : ℕ in atTop,
      logarithmicTailTolerance (m + 2) tailD < q / 16 := by
    simpa only [Function.comp_apply] using
      (tendsto_add_atTop_nat 2).eventually hbase
  filter_upwards [hshift] with m hm
  have hsum : 2 * delta + logarithmicTailTolerance (m + 2) tailD <
      q / 16 + q / 16 := add_lt_add hdelta_budget hm
  have hsum' : 2 * delta + logarithmicTailTolerance (2 + m) tailD <
      q / 16 + q / 16 := by
    simpa only [Nat.add_comm] using hsum
  nlinarith

/- The shared diagonal schedule makes all eight canonical charge slots fit
into one prescribed budget.  This is the scalar assembly step: it consumes
the already proved component calibrations, but deliberately does not claim
the corresponding stopped-trajectory event. -/
theorem eventually_initializationPostKickStrictReferenceHilbertDeterminantHighShellCanonicalFailureCharge_le_q_diagonal
    (target : RealTrigPolynomial) {q sigma : ℝ}
    (hq : 0 < q) (hq_le_one : q ≤ 1) (hsigma : 0 < sigma) :
    ∀ᶠ t : ℕ in atTop,
      initializationPostKickStrictReferenceHilbertDeterminantHighShellCanonicalFailureCharge
        target t (t + 1)
        (initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
          (2 + t) (2 + t) ((2 + t : ℕ) : ℝ) 1)
        (fullEntryGaussianTrainableThreshold (2 + t) (2 + t) (q / 16))
        (fullEntryGaussianTrainableThreshold (2 + t) (2 + t) (q / 16))
        (fullEntryGaussianOuterThreshold (2 + t) (2 + t) (q / 16))
        (fullEntryGaussianTrainableThreshold (2 + t) (2 + t) (q / 16))
        (q / 64)
        (initializationAmplitudeCapSharedQuantile (2 + t) q)
        (initializationResidualFloorSharedQuantile sigma q) sigma (q / 8)
        (9 * ((2 + t : ℕ) : ℝ)) ((2 + t : ℕ) : ℝ) 1
        (initializationEntrySourceExponent (2 + t) (2 + t)
          (fullEntryGaussianOuterThreshold (2 + t) (2 + t) (q / 16)) q) 1 ≤ q := by
  let width : ℕ → ℕ := fun t ↦ t + 2
  have hwidth : Tendsto width atTop atTop := by
    simpa only [width] using (tendsto_add_atTop_nat 2)
  have hwidthReal : Tendsto (fun t : ℕ ↦ (width t : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hwidth
  have hlog : ∀ᶠ t : ℕ in atTop, 1 < Real.log (width t : ℝ) :=
    (Real.tendsto_log_atTop.comp hwidthReal).eventually
      (eventually_gt_atTop 1)
  have hlarge : ∀ᶠ t : ℕ in atTop, 12 / q ≤ (width t : ℝ) :=
    hwidthReal.eventually (eventually_ge_atTop (12 / q))
  have hsource : ∀ᶠ t : ℕ in atTop,
      logarithmicTailTolerance (width t)
          (initializationEntrySourceExponent (width t) (width t)
            (fullEntryGaussianOuterThreshold (width t) (width t) (q / 16)) q) ≤ q / 8 := by
    filter_upwards [hlog, hlarge] with t htlog htlarge
    exact logarithmicTailTolerance_entrySourceExponent_le_q_div_eight
      (n := width t) (r := width t)
      (W := fullEntryGaussianOuterThreshold (width t) (width t) (q / 16))
      (q := q) (by dsimp only [width]; omega) hq hq_le_one htlog htlarge
  have hcomplement : ∀ᶠ t : ℕ in atTop,
      2 * (q / 64) + logarithmicTailTolerance (width t) 1 < q / 8 := by
    have h := eventually_initializationPostKickStrictReferenceHilbertDeterminantHighShell_complementTail_lt_q_div_eight
      (delta := q / 64) (tailD := 1) (q := q) (by norm_num) hq (by nlinarith)
    simpa only [width, Nat.add_comm] using h
  have hdetLog : ∀ᶠ t : ℕ in atTop,
      8 * Real.exp (-1 ^ 2 /
          (2 * ∑ _q : Fin (width t), boundedIntervalSubgaussianVariance
            (-target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope (width t))
            (target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope (width t)))) +
        ((initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
            (width t) (width t) (width t : ℝ) 1 + 1 : ℕ) : ℝ) ^ 2 *
          initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
            (width t) (width t) (q / 64) (9 * (width t : ℝ)) +
        2 * (width t : ℝ) * (width t : ℝ) * Real.exp (-(3 * (width t : ℝ) / 2)) <
      logarithmicTailTolerance (width t) 1 := by
    have h := eventually_initializationPostKickStrictReferenceHilbertDeterminantHighShellDeterminantTail_lt_logarithmicTailTolerance
      (target := target) (a := 1) (delta := q / 64) (rho := 1)
      (epsilon := 1) (D := 1) (by norm_num) (by positivity)
      (by nlinarith) (by norm_num) (by norm_num) (by norm_num)
    simpa [width, one_mul, one_pow] using
      (tendsto_add_atTop_nat 2).eventually h
  have hdetTol : ∀ᶠ t : ℕ in atTop,
      logarithmicTailTolerance (width t) 1 < q / 8 := by
    have h := eventually_logarithmicTailTolerance_lt
      (zeta := (1 : ℝ)) (q := q / 8) (by norm_num) (by positivity)
    simpa only [width] using (tendsto_add_atTop_nat 2).eventually h
  filter_upwards [hlog, hsource, hcomplement, hdetLog, hdetTol] with t htlog
    hsource hcomplement hdetLog hdetTol
  let n : ℕ := width t
  let W : ℝ := fullEntryGaussianOuterThreshold n n (q / 16)
  have hn : n ≠ 0 := by
    dsimp only [n, width]
    omega
  have hradius : initializationEntryMarkovRadiusSharedQuantile n n W q ≤
      sourceOutputMarkovRadius n
        (initializationEntrySourceExponent n n W q) :=
    initializationEntryMarkovRadius_le_sourceOutputMarkovRadius_of_exponent
      (n := n) (r := n) (W := W) (q := q) hn hq htlog
  have hdet :
      8 * Real.exp (-1 ^ 2 /
          (2 * ∑ _q : Fin n, boundedIntervalSubgaussianVariance
            (-target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope n)
            (target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope n))) +
        (((initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
            n n (n : ℝ) 1 + 1 : ℕ) : ℝ) ^ 2 *
          initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
            n n (q / 64) (9 * (n : ℝ)) +
          2 * (n : ℝ) * (n : ℝ) * Real.exp (-(3 * (n : ℝ) / 2))) ≤ q / 8 :=
    by simpa only [n, add_assoc] using (hdetLog.trans_le hdetTol.le).le
  have hsource' :
      logarithmicTailTolerance (2 + t)
          (initializationEntrySourceExponent n n W q) ≤ q / 8 := by
    simpa [n, width, W, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hsource
  have hcomplement' :
      2 * (q / 64) + logarithmicTailTolerance (2 + t) 1 ≤ q / 8 := by
    have hcompStrict : 2 * (q / 64) + logarithmicTailTolerance (2 + t) 1 < q / 8 := by
      simpa [width, Nat.add_comm] using hcomplement
    exact hcompStrict.le
  have hradius' :
      initializationEntryMarkovRadiusSharedQuantile (2 + t) (1 + (t + 1))
          (fullEntryGaussianOuterThreshold (2 + t) (1 + (t + 1)) (q / 16)) q ≤
        sourceOutputMarkovRadius (2 + t)
          (initializationEntrySourceExponent n n W q) := by
    simpa [n, width, W, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hradius
  let N : ℕ := initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
    n n (n : ℝ) 1
  have hdet' :
      8 * Real.exp (-1 ^ 2 /
          (2 * ∑ _q : Fin (2 + t), boundedIntervalSubgaussianVariance
            (-target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope (2 + t))
            (target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope (2 + t)))) +
        (((N + 1 : ℕ) : ℝ) ^ 2 *
          initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
            (2 + t) (1 + (t + 1)) (q / 64) (9 * (n : ℝ)) +
          2 * ((1 + (t + 1) : ℕ) : ℝ) * ((2 + t : ℕ) : ℝ) *
            Real.exp (-(3 * (n : ℝ) / 2))) ≤ q / 8 := by
    simpa [n, width, N, Nat.cast_add, Nat.add_comm, Nat.add_left_comm,
      Nat.add_assoc] using hdet
  have hcharge :=
    initializationPostKickStrictReferenceHilbertDeterminantHighShellCanonicalFailureCharge_le_of_sharedQuantile_components_of_largerEntryRadius
      target t (t + 1) N
      (q / 64) sigma (q / 8) (9 * (n : ℝ)) (n : ℝ) 1
      (initializationEntrySourceExponent n n W q) 1 q hq hq_le_one hsigma
      (by norm_num) hsource' hcomplement' hradius' hdet'
  simpa only [n, width, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hcharge

/- The row slot can be supplied by the existing diagonal determinant-tail
theorem, so the scalar charge is accompanied by its actual measurable event. -/
theorem exists_pos_eventually_sourceTrigonometricFiveRowGramDetEvent_compl_le_q_div_eight_diagonal
    (target : RealTrigPolynomial) {q : ℝ} (hq : 0 < q) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ t : ℕ in atTop,
      ((initializationProbabilitySpace (t + 2) (t + 2) :
        Measure (InitializationCoordinate (t + 2) (t + 2) → ℝ)).map
        (nonAmplitudeEnvironmentTuple (t + 2) (t + 2))).real
        (sourceTrigonometricFiveOutputAnalysisRowGramDetEvent (n := t + 2) (r := t + 2)
          ((d / 2500) ^ 5))ᶜ ≤ q / 8 := by
  obtain ⟨d, hd, hdet⟩ :=
    exists_pos_eventually_sourceTrigonometricFiveRowGramDetEvent_compl_lt_logarithmicTailTolerance
      target
  have hdetShift : ∀ᶠ t : ℕ in atTop,
      ((initializationProbabilitySpace (t + 2) (t + 2) :
        Measure (InitializationCoordinate (t + 2) (t + 2) → ℝ)).map
        (nonAmplitudeEnvironmentTuple (t + 2) (t + 2))).real
        (sourceTrigonometricFiveOutputAnalysisRowGramDetEvent (n := t + 2) (r := t + 2)
          ((d / 2500) ^ 5))ᶜ < logarithmicTailTolerance (t + 2) 1 := by
    simpa only [Function.comp_apply] using
      (tendsto_add_atTop_nat 2).eventually (hdet 1 (by norm_num))
  have htol : ∀ᶠ t : ℕ in atTop,
      logarithmicTailTolerance (t + 2) 1 < q / 8 := by
    have h := eventually_logarithmicTailTolerance_lt
      (zeta := (1 : ℝ)) (q := q / 8) (by norm_num) (by positivity)
    simpa only [Function.comp_apply] using (tendsto_add_atTop_nat 2).eventually h
  refine ⟨d, hd, ?_⟩
  filter_upwards [hdetShift, htol] with t hdet htol
  exact (hdet.trans htol).le

/- The row floor can be paired with a positive small-ball scale satisfying the
   exact lower-bound relation consumed by the high-shell theorem. -/
theorem exists_pos_eventually_sourceTrigonometricFiveRowGramDetEvent_compl_le_q_div_eight_diagonal_with_sigma
    (target : RealTrigPolynomial) {q : ℝ} (hq : 0 < q) :
    ∃ d sigma : ℝ, 0 < d ∧ 0 < sigma ∧
      sigma ^ 2 ≤ (d / 2500) ^ 5 / 1875 ∧
      ∀ᶠ t : ℕ in atTop,
        ((initializationProbabilitySpace (t + 2) (t + 2) :
          Measure (InitializationCoordinate (t + 2) (t + 2) → ℝ)).map
          (nonAmplitudeEnvironmentTuple (t + 2) (t + 2))).real
          (sourceTrigonometricFiveOutputAnalysisRowGramDetEvent (n := t + 2) (r := t + 2)
            ((d / 2500) ^ 5))ᶜ ≤ q / 8 := by
  obtain ⟨d, hd, hrow⟩ :=
    exists_pos_eventually_sourceTrigonometricFiveRowGramDetEvent_compl_le_q_div_eight_diagonal
      target hq
  let x : ℝ := (d / 2500) ^ 5
  let sigma : ℝ := Real.sqrt (x / 1875) / 2
  have hx : 0 < x := by
    dsimp only [x]
    positivity
  have hsigma : 0 < sigma := by
    dsimp only [sigma]
    positivity
  have hsigma_sq : sigma ^ 2 ≤ x / 1875 := by
    have hx_nonneg : 0 ≤ x / 1875 := by positivity
    have hsqrt : (Real.sqrt (x / 1875)) ^ 2 = x / 1875 :=
      Real.sq_sqrt hx_nonneg
    dsimp only [sigma]
    nlinarith
  refine ⟨d, sigma, hd, hsigma, ?_, ?_⟩
  · simpa only [x] using hsigma_sq
  · exact hrow

/- The row event and the scalar eight-slot charge can be selected with the
   same fixed determinant floor and small-ball scale. -/
theorem exists_pos_eventually_diagonalCanonicalFailureCharge_le_q_and_row_event
    (target : RealTrigPolynomial) {q : ℝ} (hq : 0 < q) (hq_le_one : q ≤ 1) :
    ∃ d sigma : ℝ, 0 < d ∧ 0 < sigma ∧
      sigma ^ 2 ≤ (d / 2500) ^ 5 / 1875 ∧
      (∀ᶠ t : ℕ in atTop,
        ((initializationProbabilitySpace (t + 2) (t + 2) :
          Measure (InitializationCoordinate (t + 2) (t + 2) → ℝ)).map
          (nonAmplitudeEnvironmentTuple (t + 2) (t + 2))).real
          (sourceTrigonometricFiveOutputAnalysisRowGramDetEvent (n := t + 2) (r := t + 2)
            ((d / 2500) ^ 5))ᶜ ≤ q / 8) ∧
      (∀ᶠ t : ℕ in atTop,
        initializationPostKickStrictReferenceHilbertDeterminantHighShellCanonicalFailureCharge
          target t (t + 1)
          (initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
            (2 + t) (2 + t) ((2 + t : ℕ) : ℝ) 1)
          (fullEntryGaussianTrainableThreshold (2 + t) (2 + t) (q / 16))
          (fullEntryGaussianTrainableThreshold (2 + t) (2 + t) (q / 16))
          (fullEntryGaussianOuterThreshold (2 + t) (2 + t) (q / 16))
          (fullEntryGaussianTrainableThreshold (2 + t) (2 + t) (q / 16))
          (q / 64)
          (initializationAmplitudeCapSharedQuantile (2 + t) q)
          (initializationResidualFloorSharedQuantile sigma q) sigma (q / 8)
          (9 * ((2 + t : ℕ) : ℝ)) ((2 + t : ℕ) : ℝ) 1
          (initializationEntrySourceExponent (2 + t) (2 + t)
            (fullEntryGaussianOuterThreshold (2 + t) (2 + t) (q / 16)) q) 1 ≤ q) := by
  obtain ⟨d, sigma, hd, hsigma, hsigma_sq, hrow⟩ :=
    exists_pos_eventually_sourceTrigonometricFiveRowGramDetEvent_compl_le_q_div_eight_diagonal_with_sigma
      target hq
  have hcharge :=
    eventually_initializationPostKickStrictReferenceHilbertDeterminantHighShellCanonicalFailureCharge_le_q_diagonal
      target hq hq_le_one hsigma
  refine ⟨d, sigma, hd, hsigma, hsigma_sq, ?_, ?_⟩
  · exact hrow
  · exact hcharge

/-- The diagonal mesh selector also supplies the determinant component of the
canonical charge: its hidden-energy ledger is rewritten using the calibrated
all-hidden-row failure-budget identity. -/
theorem eventually_diagonalMesh_hiddenEnergyDeterminant_component_lt_q_div_eight
    (target : RealTrigPolynomial) {q : ℝ} (hq : 0 < q) :
    ∀ᶠ t : ℕ in atTop, ∃ N : ℕ, ∃ delta eta failureBudget : ℝ,
      5 ≤ t ∧ 0 < N ∧ 0 < delta ∧ delta < 1 ∧
      2 / (9 * (t : ℝ) + 2) ≤ delta ∧ 0 ≤ eta ∧
      0 < failureBudget ∧ failureBudget ≤ 4 * (t : ℝ) * (t : ℝ) ∧
      initializationAllHiddenWeightRowEnergyThreshold t t failureBudget = (t : ℝ) ∧
      target.centeredTargetL2BasisRepresentativeEnvelope ^ 2 *
        (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
          t delta eta +
        initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess t t N
          (initializationAllHiddenWeightRowEnergyThreshold t t failureBudget)) ≤
        (q / 8) * target.centeredTargetL2BasisRepresentativeEnvelope ^ 2 / 288 ∧
      delta ≤ q / 64 ∧
      8 * Real.exp (-1 ^ 2 /
          (2 * ∑ _q : Fin t, boundedIntervalSubgaussianVariance
            (-target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope t)
            (target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope t))) +
        (((N + 1 : ℕ) : ℝ) ^ 2 *
          initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
            t t delta eta +
          2 * (t : ℝ) * (t : ℝ) *
            Real.exp (-(3 * initializationAllHiddenWeightRowEnergyThreshold t t failureBudget / 2))) <
        q / 8 := by
  have hbase :=
    eventually_diagonalGaussianChord_mesh_actualRelativeBandCalibration_with_delta_le_q_div_sixty_four
      target (q := q / 8) (by positivity)
  filter_upwards [hbase] with t hdata
  rcases hdata with ⟨N, delta, eta, failureBudget, ht, hN, hdelta, hdelta_lt_one,
    hdelta_rank, heta, hfailureBudget, hfailureBudget_le, hthreshold, hbudget,
    hdelta_small, hfailure⟩
  have hdelta_q : delta ≤ q / 64 := by
    exact hdelta_small.trans (by nlinarith)
  have htne : t ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (by norm_num) ht)
  have hcharge := initializationAllHiddenWeight_rowEnergyTail_charge_eq_half_failureBudget
    t t htne htne hfailureBudget
  have hdet := hfailure
  unfold targetBasisTestPopulationReferenceRelativeBandHiddenEnergyFailure at hdet
  rw [← hcharge] at hdet
  exact ⟨N, delta, eta, failureBudget, ht, hN, hdelta, hdelta_lt_one, hdelta_rank,
    heta, hfailureBudget, hfailureBudget_le, hthreshold, hbudget, hdelta_q, hdet⟩

/-- The same mesh-selected data simultaneously fit the determinant and
strict-complement scalar budgets. -/
theorem eventually_diagonalMesh_determinant_and_complement_components_lt_q_div_eight
    (target : RealTrigPolynomial) {q : ℝ} (hq : 0 < q) :
    ∀ᶠ t : ℕ in atTop, ∃ N : ℕ, ∃ delta eta failureBudget : ℝ,
      delta ≤ q / 64 ∧
      initializationAllHiddenWeightRowEnergyThreshold t t failureBudget = (t : ℝ) ∧
      8 * Real.exp (-1 ^ 2 /
          (2 * ∑ _q : Fin t, boundedIntervalSubgaussianVariance
            (-target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope t)
            (target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope t))) +
        (((N + 1 : ℕ) : ℝ) ^ 2 *
          initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
            t t delta eta +
          2 * (t : ℝ) * (t : ℝ) *
            Real.exp (-(3 * initializationAllHiddenWeightRowEnergyThreshold t t failureBudget / 2))) <
        q / 8 ∧
      2 * delta + logarithmicTailTolerance t 1 < q / 8 := by
  have hdet := eventually_diagonalMesh_hiddenEnergyDeterminant_component_lt_q_div_eight
    target hq
  have htail : ∀ᶠ t : ℕ in atTop,
      logarithmicTailTolerance t 1 < q / 16 := by
    exact eventually_logarithmicTailTolerance_lt (zeta := (1 : ℝ))
      (q := q / 16) (by norm_num) (by positivity)
  filter_upwards [hdet, htail] with t hdata htail
  rcases hdata with ⟨N, delta, eta, failureBudget, _ht, _hN, _hdelta,
    _hdelta_lt_one, _hdelta_rank, _heta, _hfailureBudget, _hfailureBudget_le,
    hthreshold, _hbudget, hdelta, hdet⟩
  have hcomplement : 2 * delta + logarithmicTailTolerance t 1 < q / 8 := by
    nlinarith
  exact ⟨N, delta, eta, failureBudget, hdelta, hthreshold, hdet, hcomplement⟩

/-- The measurable row event, determinant ledger, and strict-complement
budget can be synchronized at one shifted diagonal width. -/
theorem exists_pos_eventually_diagonalRowDeterminantComplementComponents_lt_q_div_eight
    (target : RealTrigPolynomial) {q : ℝ} (hq : 0 < q) :
    ∃ d sigma : ℝ, 0 < d ∧ 0 < sigma ∧
      sigma ^ 2 ≤ (d / 2500) ^ 5 / 1875 ∧
      ∀ᶠ t : ℕ in atTop, ∃ N : ℕ, ∃ delta eta failureBudget : ℝ,
        ((initializationProbabilitySpace (t + 2) (t + 2) :
          Measure (InitializationCoordinate (t + 2) (t + 2) → ℝ)).map
          (nonAmplitudeEnvironmentTuple (t + 2) (t + 2))).real
            (sourceTrigonometricFiveOutputAnalysisRowGramDetEvent (n := t + 2) (r := t + 2)
            ((d / 2500) ^ 5))ᶜ ≤ q / 8 ∧
        initializationAllHiddenWeightRowEnergyThreshold (t + 2) (t + 2) failureBudget =
          ((t + 2 : ℕ) : ℝ) ∧
        delta ≤ q / 64 ∧
        8 * Real.exp (-1 ^ 2 /
            (2 * ∑ _q : Fin (t + 2), boundedIntervalSubgaussianVariance
              (-target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope (t + 2))
              (target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope (t + 2)))) +
          (((N + 1 : ℕ) : ℝ) ^ 2 *
            initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
              (t + 2) (t + 2) delta eta +
            2 * ((t + 2 : ℕ) : ℝ) * ((t + 2 : ℕ) : ℝ) *
              Real.exp (-(3 * initializationAllHiddenWeightRowEnergyThreshold
                (t + 2) (t + 2) failureBudget / 2))) < q / 8 ∧
        2 * delta + logarithmicTailTolerance (t + 2) 1 < q / 8 := by
  obtain ⟨d, sigma, hd, hsigma, hsigma_sq, hrow⟩ :=
    exists_pos_eventually_sourceTrigonometricFiveRowGramDetEvent_compl_le_q_div_eight_diagonal_with_sigma
      target hq
  have hcomponents := eventually_diagonalMesh_determinant_and_complement_components_lt_q_div_eight
    target hq
  have hcomponents_shift : ∀ᶠ t : ℕ in atTop,
      ∃ N : ℕ, ∃ delta eta failureBudget : ℝ,
        delta ≤ q / 64 ∧
        initializationAllHiddenWeightRowEnergyThreshold (t + 2) (t + 2) failureBudget =
          ((t + 2 : ℕ) : ℝ) ∧
        8 * Real.exp (-1 ^ 2 /
            (2 * ∑ _q : Fin (t + 2), boundedIntervalSubgaussianVariance
              (-target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope (t + 2))
              (target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope (t + 2)))) +
          (((N + 1 : ℕ) : ℝ) ^ 2 *
            initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
              (t + 2) (t + 2) delta eta +
            2 * ((t + 2 : ℕ) : ℝ) * ((t + 2 : ℕ) : ℝ) *
              Real.exp (-(3 * initializationAllHiddenWeightRowEnergyThreshold
                (t + 2) (t + 2) failureBudget / 2))) < q / 8 ∧
        2 * delta + logarithmicTailTolerance (t + 2) 1 < q / 8 := by
    simpa only [Function.comp_apply] using
      (tendsto_add_atTop_nat 2).eventually hcomponents
  refine ⟨d, sigma, hd, hsigma, hsigma_sq, ?_⟩
  filter_upwards [hrow, hcomponents_shift] with t hrow hcomponents
  rcases hcomponents with ⟨N, delta, eta, failureBudget, hdelta, hthreshold, hdet,
    hcomplement⟩
  exact ⟨N, delta, eta, failureBudget, hrow, hthreshold, hdelta, hdet, hcomplement⟩

/-- The synchronized row/determinant/complement data combine with the
width-aware source exponent and entry radius to give the full canonical
eight-component charge for the actual mesh-selected parameters. -/
theorem exists_pos_eventually_diagonalCanonicalFailureCharge_le_q_of_mesh_components
    (target : RealTrigPolynomial) {q : ℝ} (hq : 0 < q) (hq_le_one : q ≤ 1) :
    ∃ d sigma : ℝ, 0 < d ∧ 0 < sigma ∧
      sigma ^ 2 ≤ (d / 2500) ^ 5 / 1875 ∧
      ∀ᶠ t : ℕ in atTop, ∃ N : ℕ, ∃ delta eta : ℝ,
        ((initializationProbabilitySpace (t + 2) (t + 2) :
          Measure (InitializationCoordinate (t + 2) (t + 2) → ℝ)).map
          (nonAmplitudeEnvironmentTuple (t + 2) (t + 2))).real
          (sourceTrigonometricFiveOutputAnalysisRowGramDetEvent (n := t + 2) (r := t + 2)
            ((d / 2500) ^ 5))ᶜ ≤ q / 8 ∧
        initializationPostKickStrictReferenceHilbertDeterminantHighShellCanonicalFailureCharge
          target t (t + 1) N
          (fullEntryGaussianTrainableThreshold (t + 2) (t + 2) (q / 16))
          (fullEntryGaussianTrainableThreshold (t + 2) (t + 2) (q / 16))
          (fullEntryGaussianOuterThreshold (t + 2) (t + 2) (q / 16))
          (fullEntryGaussianTrainableThreshold (t + 2) (t + 2) (q / 16)) delta
          (initializationAmplitudeCapSharedQuantile (t + 2) q)
          (initializationResidualFloorSharedQuantile sigma q) sigma (q / 8) eta
          ((t + 2 : ℕ) : ℝ) 1
          (initializationEntrySourceExponent (t + 2) (t + 2)
            (fullEntryGaussianOuterThreshold (t + 2) (t + 2) (q / 16)) q) 1 ≤ q := by
  obtain ⟨d, sigma, hd, hsigma, hsigma_sq, hcomponents⟩ :=
    exists_pos_eventually_diagonalRowDeterminantComplementComponents_lt_q_div_eight
      target hq
  let width : ℕ → ℕ := fun t ↦ t + 2
  have hwidth : Tendsto width atTop atTop := by
    simpa only [width] using (tendsto_add_atTop_nat 2)
  have hwidthReal : Tendsto (fun t : ℕ ↦ (width t : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hwidth
  have hlog : ∀ᶠ t : ℕ in atTop, 1 < Real.log (width t : ℝ) :=
    (Real.tendsto_log_atTop.comp hwidthReal).eventually (eventually_gt_atTop 1)
  have hlarge : ∀ᶠ t : ℕ in atTop, 12 / q ≤ (width t : ℝ) :=
    hwidthReal.eventually (eventually_ge_atTop (12 / q))
  have hsource : ∀ᶠ t : ℕ in atTop,
      logarithmicTailTolerance (width t)
          (initializationEntrySourceExponent (width t) (width t)
            (fullEntryGaussianOuterThreshold (width t) (width t) (q / 16)) q) ≤ q / 8 := by
    filter_upwards [hlog, hlarge] with t htlog htlarge
    exact logarithmicTailTolerance_entrySourceExponent_le_q_div_eight
      (n := width t) (r := width t)
      (W := fullEntryGaussianOuterThreshold (width t) (width t) (q / 16))
      (q := q) (by dsimp only [width]; omega) hq hq_le_one htlog htlarge
  refine ⟨d, sigma, hd, hsigma, hsigma_sq, ?_⟩
  filter_upwards [hcomponents, hlog, hsource] with t hcomponents htlog hsource
  rcases hcomponents with ⟨N, delta, eta, failureBudget, hrow, hthreshold, hdelta, hdet,
    hcomplement⟩
  let n : ℕ := width t
  let W : ℝ := fullEntryGaussianOuterThreshold n n (q / 16)
  have hn : n ≠ 0 := by
    dsimp only [n, width]
    omega
  have hradius : initializationEntryMarkovRadiusSharedQuantile n n W q ≤
      sourceOutputMarkovRadius n
        (initializationEntrySourceExponent n n W q) :=
    initializationEntryMarkovRadius_le_sourceOutputMarkovRadius_of_exponent
      (n := n) (r := n) (W := W) (q := q) hn hq htlog
  have hsource' : logarithmicTailTolerance n
      (initializationEntrySourceExponent n n W q) ≤ q / 8 := by
    simpa only [n, W, width] using hsource
  have hdet' :
      8 * Real.exp (-1 ^ 2 /
          (2 * ∑ _q : Fin (2 + t), boundedIntervalSubgaussianVariance
            (-target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope (2 + t))
            (target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope (2 + t)))) +
          (((N + 1 : ℕ) : ℝ) ^ 2 *
            initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
            (2 + t) (1 + (t + 1)) delta eta +
          2 * ((1 + (t + 1) : ℕ) : ℝ) * ((2 + t : ℕ) : ℝ) *
            Real.exp (-(3 * (n : ℝ) / 2))) ≤ q / 8 := by
    have hdet0 := hdet
    rw [hthreshold] at hdet0
    simpa [n, width, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hdet0.le
  have hcomplement' : 2 * delta + logarithmicTailTolerance (2 + t) 1 ≤ q / 8 := by
    simpa [n, width, Nat.add_comm] using hcomplement.le
  have hsource'' : logarithmicTailTolerance (2 + t)
      (initializationEntrySourceExponent n n W q) ≤ q / 8 := by
    simpa only [n, width, Nat.add_comm] using hsource'
  have hradius' : initializationEntryMarkovRadiusSharedQuantile (2 + t) (1 + (t + 1))
      (fullEntryGaussianOuterThreshold (2 + t) (1 + (t + 1)) (q / 16)) q ≤
      sourceOutputMarkovRadius (2 + t)
        (initializationEntrySourceExponent n n W q) := by
    simpa [n, W, width, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hradius
  have hcharge :=
      initializationPostKickStrictReferenceHilbertDeterminantHighShellCanonicalFailureCharge_le_of_sharedQuantile_components_of_largerEntryRadius
      target t (t + 1) N delta sigma (q / 8) eta ((n : ℝ)) 1
      (initializationEntrySourceExponent n n W q) 1 q hq hq_le_one hsigma
      le_rfl hsource'' hcomplement' hradius' hdet'
  refine ⟨N, delta, eta, hrow, ?_⟩
  simpa only [n, W, width, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hcharge

/-- The strict-complement logarithmic scale can be chosen from the actual
Hilbert--Schmidt budget, exactly as for the source-output radius. -/
noncomputable def initializationStrictComplementScaleExponent
    (n r : ℕ) (delta meshD tolerance tau : ℝ) : ℝ :=
  max 0 (Real.log (tolerance + tau * Real.sqrt (((r + 1) *
    (generalDeltaStrictTailDegree n r delta meshD tolerance + 1) : ℕ) : ℝ)) /
    Real.log (Real.log (n : ℝ)))

/-- The scale exponent makes the strict-complement `hscale` inequality true
whenever the logarithmic base is above one and the tolerance is positive. -/
theorem initializationStrictComplementScale_le_logPower
    {n r : ℕ} {delta meshD tolerance tau : ℝ}
    (hlog : 1 < Real.log (n : ℝ)) (htolerance : 0 < tolerance) (htau : 0 ≤ tau) :
    tolerance + tau * Real.sqrt (((r + 1) *
      (generalDeltaStrictTailDegree n r delta meshD tolerance + 1) : ℕ) : ℝ) ≤
      (Real.log (n : ℝ)) ^ initializationStrictComplementScaleExponent
        n r delta meshD tolerance tau := by
  let u : ℝ := Real.log (n : ℝ)
  let K : ℝ := tolerance + tau * Real.sqrt (((r + 1) *
    (generalDeltaStrictTailDegree n r delta meshD tolerance + 1) : ℕ) : ℝ)
  have hu : 1 < u := by simpa only [u] using hlog
  have hu_pos : 0 < u := zero_lt_one.trans hu
  have hlogu_pos : 0 < Real.log u := Real.log_pos hu
  have hK : 0 < K := by
    dsimp only [K]
    have hsqrt : 0 ≤ Real.sqrt (((r + 1) *
        (generalDeltaStrictTailDegree n r delta meshD tolerance + 1) : ℕ) : ℝ) :=
      Real.sqrt_nonneg _
    exact add_pos_of_pos_of_nonneg htolerance (mul_nonneg htau hsqrt)
  have hquot : Real.log K / Real.log u ≤
      max 0 (Real.log K / Real.log u) := le_max_right _ _
  have hlogK : Real.log K ≤
      max 0 (Real.log K / Real.log u) * Real.log u := by
    exact (div_le_iff₀ hlogu_pos).mp hquot
  have hpower : K ≤ u ^ (max 0 (Real.log K / Real.log u)) := by
    exact Real.le_rpow_of_log_le hu_pos hlogK
  have hdefinition : initializationStrictComplementScaleExponent
      n r delta meshD tolerance tau = max 0 (Real.log K / Real.log u) := by
    simp only [initializationStrictComplementScaleExponent, K, u]
  rw [hdefinition]
  simpa only [K] using hpower

/-- The trigonometric-five residual-shell tail, full-entry charge, and source
tail charges give the centered-energy synchronized high-shell probability.
The projected-high failure is generated internally from the row-Gram tail. -/
theorem measureReal_initializationPostKickStrictReferenceHilbertDeterminantHighShellGoodEvent_lower_of_centeredTargetEnergy_of_trigonometricFiveTail
    (target : RealTrigPolynomial) (m s M N : ℕ) (k : Fin (2 + m))
    (B A W H strictTau expansion fullRadius complementRadius : ℝ)
    (delta sourceTau amplitudeCap residualFloor rowDetThreshold sigma rowTail eta tau epsilon rho : ℝ)
    (henergy : 0 < target.centeredTargetL2Energy) (hN : 0 < N)
    (hfullRadius : 0 < fullRadius)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hdelta : 0 ≤ delta) (hdelta_lt_one : delta < 1)
    (hdelta_pos : 0 < delta) (hsourceTau : 0 < sourceTau)
    (hdelta_rank : 2 / (9 * ((1 + s : ℕ) : ℝ) + 2) ≤ delta)
    (heta : 0 ≤ eta) (htau : 0 ≤ tau) (hepsilon : 0 ≤ epsilon)
    (hsigma : 0 < sigma) (hsigma_lower : sigma ^ 2 ≤ rowDetThreshold / 1875)
    (hamplitudeCap : 0 ≤ amplitudeCap)
    (hbudget : target.centeredTargetL2BasisRepresentativeEnvelope ^ 2 *
      (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
          (2 + m) delta eta +
        initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
          (2 + m) (1 + s) N tau) ≤ rho)
    (hrowTail :
      ((initializationProbabilitySpace (2 + m) (1 + s) :
        Measure (InitializationCoordinate (2 + m) (1 + s) → ℝ)).map
        (nonAmplitudeEnvironmentTuple (2 + m) (1 + s))).real
        (sourceTrigonometricFiveOutputAnalysisRowGramDetEvent (n := 2 + m) (r := 1 + s)
          rowDetThreshold)ᶜ ≤ rowTail)
    {entryFailure fullFailure complementFailure : ℝ}
    (hentry : 1 - entryFailure ≤
      (initializationProbabilitySpace (2 + m) (1 + s) :
        Measure (InitializationCoordinate (2 + m) (1 + s) → ℝ)).real
        (fullEntryEvent (2 + m) (1 + s) B A W H))
    (hfull :
      (initializationProbabilitySpace (2 + m) (1 + s) :
        Measure (InitializationCoordinate (2 + m) (1 + s) → ℝ)).real
        (initializationSourceInitialAmplitudeOutputL2NormTailEvent (2 + m) (1 + s)
          fullRadius) ≤ fullFailure)
    (hcomplement :
      (initializationProbabilitySpace (2 + m) (1 + s) :
        Measure (InitializationCoordinate (2 + m) (1 + s) → ℝ)).real
        (initializationActualStrictComplementSourceTailEvent (2 + m) (1 + s) M strictTau
          complementRadius) ≤ complementFailure) :
    1 - (fullEntryGaussianFailureBudget (2 + m) (1 + s) B A W H + rowTail +
      ((ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
        ENNReal.ofReal (2 * residualFloor)) ^ 5).toReal +
      ∑ _k : Fin (2 + m), 2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ))) +
      fullFailure + complementFailure +
      (entryFailure + (1 / 3 : ℝ) *
        (Real.sqrt (1 + ((1 + s : ℕ) : ℝ) * W ^ 2) *
          Real.sqrt ((2 + m : ℕ) : ℝ)) ^ 2 / fullRadius ^ 2) +
      (8 * Real.exp (-epsilon ^ 2 /
        (2 * ∑ _q : Fin (2 + m), boundedIntervalSubgaussianVariance
          (-target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope (2 + m))
          (target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope (2 + m)))) +
        (((N + 1 : ℕ) : ℝ) ^ 2 *
          initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
            (2 + m) (1 + s) delta eta +
          2 * ((1 + s : ℕ) : ℝ) * ((2 + m : ℕ) : ℝ) *
            Real.exp (-(3 * tau / 2))))) ≤
      (initializationProbabilitySpace (2 + m) (1 + s) :
        Measure (InitializationCoordinate (2 + m) (1 + s) → ℝ)).real
        (initializationPostKickStrictReferenceHilbertDeterminantHighShellGoodEvent target
          (2 + m) (1 + s) M B A W H strictTau fullRadius complementRadius delta sourceTau
            ((1 + delta + sourceTau) * (Real.sqrt ((2 + m : ℕ) : ℝ) * amplitudeCap))
            (Real.sqrt ((2 + m : ℕ) : ℝ) * amplitudeCap) residualFloor
            ((initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
              target (2 + m) (1 + s)).det / 2 -
              finiteTwoDeterminantEntrywiseLoss
                (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
                  target (2 + m) (1 + s)) (epsilon + rho))) := by
  have hhigh := fullEntryDirectTaylorHighShell_prob_lower_of_trigonometricFiveTail
    target B A W H rowDetThreshold delta sourceTau amplitudeCap residualFloor sigma rowTail
    hB hA hW hH (by omega : 2 + m ≠ 0) hdelta_pos hsourceTau hsigma hsigma_lower
    hamplitudeCap hrowTail
  simpa only [Nat.cast_add, Nat.cast_one] using
    measureReal_initializationPostKickStrictReferenceHilbertDeterminantHighShellGoodEvent_lower_of_centeredTargetEnergy_of_fullEntryCharge
      target m s M N k B A W H strictTau expansion fullRadius complementRadius delta sourceTau
      ((1 + delta + sourceTau) * (Real.sqrt ((2 + m : ℕ) : ℝ) * amplitudeCap))
      (Real.sqrt ((2 + m : ℕ) : ℝ) * amplitudeCap) residualFloor henergy hN hfullRadius hB hA hW hH
      hdelta hdelta_lt_one hdelta_rank heta htau hepsilon hbudget hhigh hentry hfull hcomplement

/-- The trigonometric-five ledger with the standard inverse-logarithmic source
and strict-complement radii filled in.  This removes the two ordinary tail
probability hypotheses from the caller; mesh, logarithmic, and determinant
calibration conditions remain explicit. -/
theorem measureReal_initializationPostKickStrictReferenceHilbertDeterminantHighShellGoodEvent_lower_of_centeredTargetEnergy_of_trigonometricFiveTail_canonicalSourceTails
    (target : RealTrigPolynomial) (m s N : ℕ) (k : Fin (2 + m))
    (B A W H expansion : ℝ)
    (delta sourceTau amplitudeCap residualFloor rowDetThreshold sigma rowTail eta tau epsilon rho : ℝ)
    (meshD tolerance scaleA sourceD tailD : ℝ)
    (henergy : 0 < target.centeredTargetL2Energy) (hN : 0 < N)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hdelta : 0 ≤ delta) (hdelta_lt_one : delta < 1)
    (hdelta_pos : 0 < delta) (hsourceTau : 0 < sourceTau)
    (hdelta_rank : 2 / (9 * ((1 + s : ℕ) : ℝ) + 2) ≤ delta)
    (heta : 0 ≤ eta) (htau : 0 ≤ tau) (hepsilon : 0 ≤ epsilon)
    (hsigma : 0 < sigma) (hsigma_lower : sigma ^ 2 ≤ rowDetThreshold / 1875)
    (hamplitudeCap : 0 ≤ amplitudeCap)
    (hbudget : target.centeredTargetL2BasisRepresentativeEnvelope ^ 2 *
      (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
          (2 + m) delta eta +
        initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
          (2 + m) (1 + s) N tau) ≤ rho)
    (hrowTail :
      ((initializationProbabilitySpace (2 + m) (1 + s) :
        Measure (InitializationCoordinate (2 + m) (1 + s) → ℝ)).map
        (nonAmplitudeEnvironmentTuple (2 + m) (1 + s))).real
        (sourceTrigonometricFiveOutputAnalysisRowGramDetEvent (n := 2 + m) (r := 1 + s)
          rowDetThreshold)ᶜ ≤ rowTail)
    (hsourceD : 0 ≤ sourceD) (htailD : 0 ≤ tailD)
    (hlog : 1 < Real.log ((2 + m : ℕ) : ℝ))
    (hmeshD : 0 < meshD) (htolerance : 0 < tolerance)
    (hrho : 0 ≤ tolerance + tau * Real.sqrt (((1 + s + 1) *
      (generalDeltaStrictTailDegree (2 + m) (1 + s) delta meshD tolerance + 1) : ℕ) : ℝ))
    (hscale : tolerance + tau * Real.sqrt (((1 + s + 1) *
      (generalDeltaStrictTailDegree (2 + m) (1 + s) delta meshD tolerance + 1) : ℕ) : ℝ) ≤
        (Real.log ((2 + m : ℕ) : ℝ)) ^ scaleA) :
    1 - initializationPostKickStrictReferenceHilbertDeterminantHighShellCanonicalFailureCharge
      target m s N B A W H delta amplitudeCap residualFloor sigma rowTail eta tau epsilon
        sourceD tailD ≤
      (initializationProbabilitySpace (2 + m) (1 + s) :
        Measure (InitializationCoordinate (2 + m) (1 + s) → ℝ)).real
        (initializationPostKickStrictReferenceHilbertDeterminantHighShellGoodEvent target
          (2 + m) (1 + s)
          (generalDeltaStrictTailDegree (2 + m) (1 + s) delta meshD tolerance)
          B A W H tau (sourceOutputMarkovRadius (2 + m) sourceD)
          (strictComplementMarkovRadius (2 + m) scaleA tailD) delta sourceTau
          ((1 + delta + sourceTau) * (Real.sqrt ((2 + m : ℕ) : ℝ) * amplitudeCap))
          (Real.sqrt ((2 + m : ℕ) : ℝ) * amplitudeCap) residualFloor
          ((initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
            target (2 + m) (1 + s)).det / 2 -
            finiteTwoDeterminantEntrywiseLoss
              (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
                target (2 + m) (1 + s)) (epsilon + rho))) := by
  have hn : 2 + m ≠ 0 := by omega
  have hr : 1 + s ≠ 0 := by omega
  have hfullRadius : 0 < sourceOutputMarkovRadius (2 + m) sourceD :=
    sourceOutputMarkovRadius_pos hlog
  have hentry :
      1 - fullEntryGaussianFailureBudget (2 + m) (1 + s) B A W H ≤
        (initializationProbabilitySpace (2 + m) (1 + s) :
          Measure (InitializationCoordinate (2 + m) (1 + s) → ℝ)).real
          (fullEntryEvent (2 + m) (1 + s) B A W H) :=
    initialization_fullEntry_measure_lower_bound_calibrated (2 + m) (1 + s) hB hA hW hH
  have hfull :
      (initializationProbabilitySpace (2 + m) (1 + s) :
        Measure (InitializationCoordinate (2 + m) (1 + s) → ℝ)).real
        (initializationSourceInitialAmplitudeOutputL2NormTailEvent (2 + m) (1 + s)
          (sourceOutputMarkovRadius (2 + m) sourceD)) ≤
      logarithmicTailTolerance (2 + m) sourceD :=
    measureReal_initializationSourceInitialAmplitudeOutputL2NormTailEvent_le_logarithmic
      (2 + m) (1 + s) sourceD hsourceD hn hlog
      measurable_uncurry_sourceInitialAmplitudeOutputL2Norm
  have hcomplementENN := generalDelta_logDegree_strictComplement_globalLogarithmicTail
    (2 + m) (1 + s) hn hr hdelta_pos hdelta_lt_one.le hmeshD htolerance htau htailD hlog hrho hscale
  have hdelta_nonneg : 0 ≤ 2 * delta := mul_nonneg (by norm_num) hdelta
  have htail_nonneg : 0 ≤ (Real.log ((2 + m : ℕ) : ℝ)) ^ (-tailD) :=
    Real.rpow_nonneg (le_trans (by norm_num) hlog.le) _
  have hcomplement :
      (initializationProbabilitySpace (2 + m) (1 + s) :
        Measure (InitializationCoordinate (2 + m) (1 + s) → ℝ)).real
        (initializationActualStrictComplementSourceTailEvent (2 + m) (1 + s)
          (generalDeltaStrictTailDegree (2 + m) (1 + s) delta meshD tolerance) tau
          (strictComplementMarkovRadius (2 + m) scaleA tailD)) ≤
      2 * delta + logarithmicTailTolerance (2 + m) tailD := by
    change ((initializationProbabilitySpace (2 + m) (1 + s) :
      Measure (InitializationCoordinate (2 + m) (1 + s) → ℝ))
        (initializationActualStrictComplementSourceTailEvent (2 + m) (1 + s)
          (generalDeltaStrictTailDegree (2 + m) (1 + s) delta meshD tolerance) tau
          (strictComplementMarkovRadius (2 + m) scaleA tailD))).toReal ≤ _
    calc
      ((initializationProbabilitySpace (2 + m) (1 + s) :
          Measure (InitializationCoordinate (2 + m) (1 + s) → ℝ))
          (initializationActualStrictComplementSourceTailEvent (2 + m) (1 + s)
            (generalDeltaStrictTailDegree (2 + m) (1 + s) delta meshD tolerance) tau
            (strictComplementMarkovRadius (2 + m) scaleA tailD))).toReal ≤
          (ENNReal.ofReal (2 * delta) +
            ENNReal.ofReal ((Real.log ((2 + m : ℕ) : ℝ)) ^ (-tailD))).toReal :=
        (ENNReal.toReal_le_toReal (measure_ne_top _ _)
          ((ENNReal.add_ne_top).2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩)).mpr
          hcomplementENN
      _ = 2 * delta + logarithmicTailTolerance (2 + m) tailD := by
        rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal hdelta_nonneg, ENNReal.toReal_ofReal htail_nonneg]
        rfl
  simpa only [Nat.cast_add, Nat.cast_one,
    initializationPostKickStrictReferenceHilbertDeterminantHighShellCanonicalFailureCharge] using
    measureReal_initializationPostKickStrictReferenceHilbertDeterminantHighShellGoodEvent_lower_of_centeredTargetEnergy_of_trigonometricFiveTail
      target m s (generalDeltaStrictTailDegree (2 + m) (1 + s) delta meshD tolerance) N k B A W H
      tau expansion (sourceOutputMarkovRadius (2 + m) sourceD)
      (strictComplementMarkovRadius (2 + m) scaleA tailD) delta sourceTau amplitudeCap
      residualFloor rowDetThreshold sigma rowTail eta tau epsilon rho henergy hN hfullRadius hB hA hW hH
      hdelta hdelta_lt_one hdelta_pos hsourceTau hdelta_rank heta htau hepsilon hsigma hsigma_lower
      hamplitudeCap hbudget hrowTail hentry hfull hcomplement

/-- The mesh ledger now supplies an actual eventual high-shell probability
bound, with the source and strict-complement radii chosen constructively.
This is the probability-level bridge for the synchronized scalar schedule;
the stopped-trajectory hypotheses are intentionally still separate. -/
theorem exists_pos_eventually_measureReal_initializationPostKickStrictReferenceHilbertDeterminantHighShellGoodEvent_lower_one_sub_q_of_mesh_components
    (target : RealTrigPolynomial) {q : ℝ} (hq : 0 < q) (hq_le_one : q ≤ 1)
    (henergy : 0 < target.centeredTargetL2Energy) :
    ∃ d sigma : ℝ, 0 < d ∧ 0 < sigma ∧
      sigma ^ 2 ≤ (d / 2500) ^ 5 / 1875 ∧
      ∀ᶠ t : ℕ in atTop, ∃ delta tau amplitudeCap residualFloor rho scaleA : ℝ,
        1 - q ≤
          (initializationProbabilitySpace (t + 2) (t + 2) :
            Measure (InitializationCoordinate (t + 2) (t + 2) → ℝ)).real
            (initializationPostKickStrictReferenceHilbertDeterminantHighShellGoodEvent
              target (t + 2) (t + 2)
              (generalDeltaStrictTailDegree (t + 2) (t + 2) delta 1 1)
              (fullEntryGaussianTrainableThreshold (t + 2) (t + 2) (q / 16))
              (fullEntryGaussianTrainableThreshold (t + 2) (t + 2) (q / 16))
              (fullEntryGaussianOuterThreshold (t + 2) (t + 2) (q / 16))
              (fullEntryGaussianTrainableThreshold (t + 2) (t + 2) (q / 16))
              tau
              (sourceOutputMarkovRadius (t + 2)
                (initializationEntrySourceExponent (t + 2) (t + 2)
                  (fullEntryGaussianOuterThreshold (t + 2) (t + 2) (q / 16)) q))
              (strictComplementMarkovRadius (t + 2) scaleA 1) delta 1
              ((1 + delta + 1) * ((Real.sqrt ((t + 2 : ℕ) : ℝ)) * amplitudeCap))
              (Real.sqrt ((t + 2 : ℕ) : ℝ) * amplitudeCap)
              residualFloor
              ((initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
                target (t + 2) (t + 2)).det / 2 -
                finiteTwoDeterminantEntrywiseLoss
                  (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
                  target (t + 2) (t + 2)) (1 + rho))) := by
  obtain ⟨d, sigma, hd, hsigma, hsigma_sq, hcomponents⟩ :=
    exists_pos_eventually_sourceTrigonometricFiveRowGramDetEvent_compl_le_q_div_eight_diagonal_with_sigma
      target hq
  have hmesh := eventually_diagonalMesh_hiddenEnergyDeterminant_component_lt_q_div_eight
    target hq
  have hmesh_shift : ∀ᶠ t : ℕ in atTop, ∃ N : ℕ, ∃ delta eta failureBudget : ℝ,
      5 ≤ t + 2 ∧ 0 < N ∧ 0 < delta ∧ delta < 1 ∧
      2 / (9 * ((t + 2 : ℕ) : ℝ) + 2) ≤ delta ∧ 0 ≤ eta ∧
      0 < failureBudget ∧ failureBudget ≤ 4 * ((t + 2 : ℕ) : ℝ) * ((t + 2 : ℕ) : ℝ) ∧
      initializationAllHiddenWeightRowEnergyThreshold (t + 2) (t + 2) failureBudget =
        ((t + 2 : ℕ) : ℝ) ∧
      target.centeredTargetL2BasisRepresentativeEnvelope ^ 2 *
        (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
          (t + 2) delta eta +
        initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
          (t + 2) (t + 2) N
          (initializationAllHiddenWeightRowEnergyThreshold (t + 2) (t + 2) failureBudget)) ≤
        (q / 8) * target.centeredTargetL2BasisRepresentativeEnvelope ^ 2 / 288 ∧
      delta ≤ q / 64 ∧
      8 * Real.exp (-1 ^ 2 /
          (2 * ∑ _q : Fin (t + 2), boundedIntervalSubgaussianVariance
            (-target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope (t + 2))
            (target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope (t + 2)))) +
        (((N + 1 : ℕ) : ℝ) ^ 2 *
          initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
            (t + 2) (t + 2) delta eta +
          2 * ((t + 2 : ℕ) : ℝ) * ((t + 2 : ℕ) : ℝ) *
            Real.exp (-(3 * initializationAllHiddenWeightRowEnergyThreshold
              (t + 2) (t + 2) failureBudget / 2))) < q / 8 := by
    simpa only [Function.comp_apply] using
      (tendsto_add_atTop_nat 2).eventually hmesh
  have hlog : ∀ᶠ t : ℕ in atTop, 1 < Real.log ((t + 2 : ℕ) : ℝ) := by
    have hwidth : Tendsto (fun t : ℕ ↦ ((t + 2 : ℕ) : ℝ)) atTop atTop := by
      exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
    exact (Real.tendsto_log_atTop.comp hwidth).eventually (eventually_gt_atTop 1)
  have hlarge : ∀ᶠ t : ℕ in atTop, 12 / q ≤ ((t + 2 : ℕ) : ℝ) := by
    have hwidth : Tendsto (fun t : ℕ ↦ ((t + 2 : ℕ) : ℝ)) atTop atTop := by
      exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
    exact hwidth.eventually (eventually_ge_atTop (12 / q))
  have hsource : ∀ᶠ t : ℕ in atTop,
      logarithmicTailTolerance (t + 2)
          (initializationEntrySourceExponent (t + 2) (t + 2)
            (fullEntryGaussianOuterThreshold (t + 2) (t + 2) (q / 16)) q) ≤ q / 8 := by
    filter_upwards [hlog, hlarge] with t htlog htlarge
    exact logarithmicTailTolerance_entrySourceExponent_le_q_div_eight
      (n := t + 2) (r := t + 2)
      (W := fullEntryGaussianOuterThreshold (t + 2) (t + 2) (q / 16))
      (q := q) (by omega) hq hq_le_one htlog htlarge
  have htail : ∀ᶠ t : ℕ in atTop,
      logarithmicTailTolerance (t + 2) 1 < q / 16 := by
    have h := eventually_logarithmicTailTolerance_lt
      (zeta := (1 : ℝ)) (q := q / 16) (by norm_num) (by positivity)
    simpa only [Function.comp_apply] using (tendsto_add_atTop_nat 2).eventually h
  refine ⟨d, sigma, hd, hsigma, hsigma_sq, ?_⟩
  filter_upwards [hcomponents, hmesh_shift, hlog, hsource, htail] with t hrow hmesh
    htlog hsource htail
  rcases hmesh with ⟨N, delta, eta, failureBudget, ht, hN, hdelta, hdelta_lt_one,
    hdelta_rank, heta, hfailureBudget, hfailureBudget_le, hthreshold, hbudget,
    hdelta_small, hdet⟩
  let n : ℕ := t + 2
  let r : ℕ := t + 2
  let B : ℝ := fullEntryGaussianTrainableThreshold n r (q / 16)
  let A : ℝ := fullEntryGaussianTrainableThreshold n r (q / 16)
  let W : ℝ := fullEntryGaussianOuterThreshold n r (q / 16)
  let H : ℝ := fullEntryGaussianTrainableThreshold n r (q / 16)
  let sourceD : ℝ := initializationEntrySourceExponent n r W q
  let tau : ℝ := initializationAllHiddenWeightRowEnergyThreshold n r failureBudget
  let amplitudeCap : ℝ := initializationAmplitudeCapSharedQuantile n q
  let residualFloor : ℝ := initializationResidualFloorSharedQuantile sigma q
  let rho : ℝ := target.centeredTargetL2BasisRepresentativeEnvelope ^ 2 *
    (q / 8) / 288
  let scaleA : ℝ := initializationStrictComplementScaleExponent n r delta 1 1 tau
  have hn : n ≠ 0 := by dsimp only [n]; omega
  have hr : r ≠ 0 := by dsimp only [r]; omega
  have htau : 0 ≤ tau := by
    dsimp only [tau]
    exact (initializationAllHiddenWeight_rowEnergyThreshold_nonneg n r hn hr
      hfailureBudget hfailureBudget_le)
  have htau_eq : tau = (n : ℝ) := by
    dsimp only [tau, n, r]
    exact hthreshold
  have hsourceD : 0 ≤ sourceD := by
    dsimp only [sourceD, initializationEntrySourceExponent]
    exact le_max_left _ _
  have hB : 0 ≤ B := by dsimp only [B]; exact Real.sqrt_nonneg _
  have hA : 0 ≤ A := by dsimp only [A]; exact Real.sqrt_nonneg _
  have hW : 0 ≤ W := by dsimp only [W]; exact Real.sqrt_nonneg _
  have hH : 0 ≤ H := by dsimp only [H]; exact Real.sqrt_nonneg _
  have hamplitudeCap : 0 ≤ amplitudeCap := by
    dsimp only [amplitudeCap]
    exact Real.sqrt_nonneg _
  have hrowTail :
      ((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r)).real
        (sourceTrigonometricFiveOutputAnalysisRowGramDetEvent (n := n) (r := r)
          ((d / 2500) ^ 5))ᶜ ≤ q / 8 := by
    simpa only [n, r] using hrow
  have hbudget' : target.centeredTargetL2BasisRepresentativeEnvelope ^ 2 *
      (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
          n delta eta +
        initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
          n r N tau) ≤ rho := by
    simpa only [n, r, rho, tau] using (hbudget.trans_eq (by ring))
  have hbudget'' : target.centeredTargetL2BasisRepresentativeEnvelope ^ 2 *
      (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
          (2 + t) delta eta +
        initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
          (2 + t) (1 + (t + 1)) N tau) ≤ rho := by
    simpa [n, r, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hbudget'
  have hradius : initializationEntryMarkovRadiusSharedQuantile n r W q ≤
      sourceOutputMarkovRadius n sourceD := by
    exact initializationEntryMarkovRadius_le_sourceOutputMarkovRadius_of_exponent
      hn hq htlog
  have hsource' : logarithmicTailTolerance n sourceD ≤ q / 8 := by
    simpa only [n, r, W, sourceD] using hsource
  have hsource'' : logarithmicTailTolerance (2 + t) sourceD ≤ q / 8 := by
    have h2 : 2 + t = t + 2 := by omega
    simpa only [h2] using hsource'
  have hrowTail'' :
      ((initializationProbabilitySpace (2 + t) (1 + (t + 1)) :
        Measure (InitializationCoordinate (2 + t) (1 + (t + 1)) → ℝ)).map
        (nonAmplitudeEnvironmentTuple (2 + t) (1 + (t + 1)))).real
        (sourceTrigonometricFiveOutputAnalysisRowGramDetEvent (n := 2 + t)
          (r := 1 + (t + 1)) ((d / 2500) ^ 5))ᶜ ≤ q / 8 := by
    rw [show 2 + t = t + 2 by omega, show 1 + (t + 1) = t + 2 by omega]
    exact hrowTail
  have hcomplement : 2 * delta + logarithmicTailTolerance n 1 ≤ q / 8 := by
    have hcomp : 2 * delta + logarithmicTailTolerance (t + 2) 1 < q / 8 := by
      nlinarith [hdelta_small, htail]
    exact hcomp.le
  have hcomplement'' : 2 * delta + logarithmicTailTolerance (2 + t) 1 ≤ q / 8 := by
    have h2 : 2 + t = t + 2 := by omega
    simpa only [h2] using hcomplement
  have hdet' :
      8 * Real.exp (-1 ^ 2 /
          (2 * ∑ _q : Fin (2 + t), boundedIntervalSubgaussianVariance
            (-target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope (2 + t))
            (target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope (2 + t)))) +
        (((N + 1 : ℕ) : ℝ) ^ 2 *
          initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
            (2 + t) (1 + (t + 1)) delta eta +
          2 * ((1 + (t + 1) : ℕ) : ℝ) * ((2 + t : ℕ) : ℝ) *
            Real.exp (-(3 * tau / 2))) ≤ q / 8 := by
    have hdet0 := hdet
    rw [hthreshold] at hdet0
    rw [show 2 + t = t + 2 by omega, show 1 + (t + 1) = t + 2 by omega]
    simpa only [n, r, tau, hthreshold] using hdet0.le
  have hscale : 1 + tau * Real.sqrt (((1 + (t + 1) + 1) *
      (generalDeltaStrictTailDegree (2 + t) (1 + (t + 1)) delta 1 1 + 1) : ℕ) : ℝ) ≤
      (Real.log ((2 + t : ℕ) : ℝ)) ^ scaleA := by
    have hscale0 := initializationStrictComplementScale_le_logPower
      (n := n) (r := r) (delta := delta) (meshD := (1 : ℝ))
      (tolerance := (1 : ℝ)) (tau := tau) htlog (by norm_num) htau
    simpa [n, r, scaleA, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hscale0
  have hrho : 0 ≤ 1 + tau * Real.sqrt (((1 + (t + 1) + 1) *
      (generalDeltaStrictTailDegree (2 + t) (1 + (t + 1)) delta 1 1 + 1) : ℕ) : ℝ) := by
    have hsqrt : 0 ≤ Real.sqrt (((1 + (t + 1) + 1) *
        (generalDeltaStrictTailDegree (2 + t) (1 + (t + 1)) delta 1 1 + 1) : ℕ) : ℝ) :=
      Real.sqrt_nonneg _
    nlinarith [mul_nonneg htau hsqrt]
  have hfullRadius : 0 < sourceOutputMarkovRadius n sourceD :=
    sourceOutputMarkovRadius_pos htlog
  have htlog' : 1 < Real.log ((2 + t : ℕ) : ℝ) := by
    have h2 : 2 + t = t + 2 := by omega
    simpa only [h2] using htlog
  have hdelta_rank' : 2 / (9 * ((1 + (t + 1) : ℕ) : ℝ) + 2) ≤ delta := by
    simpa only [n, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hdelta_rank
  have hsigma_lower : sigma ^ 2 ≤ ((d / 2500) ^ 5) / 1875 := hsigma_sq
  have hradius'' :
      initializationEntryMarkovRadiusSharedQuantile (2 + t) (1 + (t + 1))
          (fullEntryGaussianOuterThreshold (2 + t) (1 + (t + 1)) (q / 16)) q ≤
        sourceOutputMarkovRadius (2 + t) sourceD := by
    have hrad := initializationEntryMarkovRadius_le_sourceOutputMarkovRadius_of_exponent
      (n := 2 + t) (r := 1 + (t + 1))
      (W := fullEntryGaussianOuterThreshold (2 + t) (1 + (t + 1)) (q / 16))
      (q := q) (by omega) hq htlog'
    simpa [n, r, W, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hrad
  have hprob :=
    measureReal_initializationPostKickStrictReferenceHilbertDeterminantHighShellGoodEvent_lower_of_centeredTargetEnergy_of_trigonometricFiveTail_canonicalSourceTails
      target t (t + 1) N ⟨0, by omega⟩ B A W H 1
      delta 1 amplitudeCap residualFloor ((d / 2500) ^ 5) sigma (q / 8) eta tau 1 rho
      1 1 scaleA sourceD 1 henergy hN hB hA hW hH hdelta.le hdelta_lt_one
      hdelta (by norm_num) hdelta_rank' heta htau (by norm_num) hsigma
      hsigma_lower hamplitudeCap hbudget'' hrowTail'' hsourceD (by norm_num)
      htlog' (by norm_num) (by norm_num) hrho hscale
  have hcharge :=
    initializationPostKickStrictReferenceHilbertDeterminantHighShellCanonicalFailureCharge_le_of_sharedQuantile_components_of_largerEntryRadius
      target t (t + 1) N delta sigma (q / 8) eta tau 1 sourceD 1 q hq hq_le_one hsigma
      (by exact le_rfl) hsource'' hcomplement'' hradius'' hdet'
  have hcharge' :
      initializationPostKickStrictReferenceHilbertDeterminantHighShellCanonicalFailureCharge
        target t (t + 1) N B A W H delta amplitudeCap residualFloor sigma (q / 8) eta tau 1
          sourceD 1 ≤ q := by
    simpa only [B, A, W, H, n, r, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hcharge
  have hlower : 1 - q ≤
      (initializationProbabilitySpace (2 + t) (1 + (t + 1)) :
        Measure (InitializationCoordinate (2 + t) (1 + (t + 1)) → ℝ)).real
        (initializationPostKickStrictReferenceHilbertDeterminantHighShellGoodEvent
          target (2 + t) (1 + (t + 1))
          (generalDeltaStrictTailDegree (2 + t) (1 + (t + 1)) delta 1 1)
          B A W H tau (sourceOutputMarkovRadius (2 + t) sourceD)
          (strictComplementMarkovRadius (2 + t) scaleA 1) delta 1
          ((1 + delta + 1) * (Real.sqrt ((2 + t : ℕ) : ℝ) * amplitudeCap))
          (Real.sqrt ((2 + t : ℕ) : ℝ) * amplitudeCap) residualFloor
          ((initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
            target (2 + t) (1 + (t + 1))).det / 2 -
            finiteTwoDeterminantEntrywiseLoss
              (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
                target (2 + t) (1 + (t + 1))) (1 + rho))) := by
    calc
      1 - q ≤ 1 - initializationPostKickStrictReferenceHilbertDeterminantHighShellCanonicalFailureCharge
        target t (t + 1) N B A W H delta amplitudeCap residualFloor sigma (q / 8) eta tau 1
          sourceD 1 := by linarith [hcharge']
      _ ≤ _ := hprob
  refine ⟨delta, tau, amplitudeCap, residualFloor, rho, scaleA, ?_⟩
  have h2 : 2 + t = t + 2 := by omega
  have h1 : 1 + (t + 1) = t + 2 := by omega
  rw [h2, h1] at hlower
  simpa only [n, r, B, A, W, H, sourceD, amplitudeCap, residualFloor, rho, scaleA,
    Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hlower

end RealTrigPolynomial

end

end MMNNTrain
