import MMNNTrain.Initialization.EntryKick.Fields.InitializationPostKickAnalyticCurveNetCoreGoodEvent
import MMNNTrain.Initialization.EntryKick.Fields.InitializationPostKickAnalyticCurveNetFailureCalibration
import MMNNTrain.Initialization.Reference.InitializationReferenceCosineKernelAdaptedGeneralWidthScoreEnvironmentFiniteNetTail
import MMNNTrain.Initialization.Schedules.InitializationLogarithmicRankSourceFiveExplicitTail
import MMNNTrain.Initialization.ProbabilityBounds.InitializationSmallBallBudgetCalibration
import MMNNTrain.Initialization.Covariance.InitializationTrigonometricFiveCovarianceConditional

/-!
# Literal general-width score probability for the analytic-net core event

This adapter inserts the measurable actual-section score environment and its
explicit common-energy upper tail into the analytic-curve-net core ledger.
At the logarithmic-rank manuscript schedule, the score input is therefore no
longer an abstract probability hypothesis.
-/

namespace MMNNTrain

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

namespace RealTrigPolynomial

/-- The literal score charge at the manuscript endpoint grid, inverse-log
score radius and inverse-log common-energy floor. -/
def initializationGeneralWidthLogarithmicRankScoreCharge
    (target : RealTrigPolynomial) (n M : ℕ) (rankExponent : ℝ)
    (B A W H determinantFloor covarianceRadius biasCap envelopeRadius
      amplitudeCap radius energyExponent scoreExponent : ℝ) : ℝ≥0∞ :=
  let r := logarithmicHiddenRank rankExponent n
  let N := n - 1
  let energyFloor := logarithmicTailTolerance n energyExponent
  let scoreRadius := logarithmicTailTolerance n scoreExponent
  (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (fullEntryEvent n r B A W H)ᶜ +
    ∑ p : {q : ℝ × ℝ // q ∈ compactifiedChordEndpointGrid N},
      kernelAdaptedCommonEnergyNodeFailureCharge B A W H M target
        (generalWidthActualSectionAdaptedScoreEnvironment
          n r M p.1.1 p.1.2 determinantFloor biasCap)
        covarianceRadius envelopeRadius
        (kernelAdaptedCommonEnergyCanonicalSigma r determinantFloor energyFloor
          (amplitudeCap ^ 2 * (biasCap + target.coefficientSum + radius) ^ 2))
        (kernelAdaptedCommonEnergyCanonicalCoefficientRadius energyFloor covarianceRadius
          biasCap target.coefficientSum envelopeRadius)
        (kernelAdaptedCommonEnergyFiniteNetRadius (n := n) (r := r)
          N B A W target scoreRadius)
        (kernelAdaptedCommonEnergyUpperFailureCharge n amplitudeCap biasCap radius)

/-- The literal logarithmic-rank score charge is finite, so its `toReal` is a
valid real-valued entry in the core probability ledger. -/
theorem initializationGeneralWidthLogarithmicRankScoreCharge_ne_top
    (target : RealTrigPolynomial) (n M : ℕ) (rankExponent : ℝ)
    (B A W H determinantFloor covarianceRadius biasCap envelopeRadius
      amplitudeCap radius energyExponent scoreExponent : ℝ) :
    target.initializationGeneralWidthLogarithmicRankScoreCharge n M rankExponent
      B A W H determinantFloor covarianceRadius biasCap envelopeRadius
        amplitudeCap radius energyExponent scoreExponent ≠ ∞ := by
  unfold initializationGeneralWidthLogarithmicRankScoreCharge
    kernelAdaptedCommonEnergyNodeFailureCharge
  simp [measure_ne_top, kernelAdaptedCommonEnergyUpperFailureCharge]
  intro x y hxy
  constructor
  · constructor
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top)
    constructor
    · exact ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top
    · exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
        (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top)
  · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top (by norm_num)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))

/-- Real-valued form of the literal score estimate consumed directly by all
core stopped-region certificate constructors. -/
theorem
    eventually_measureReal_compactifiedExactScoreEndpointSmallEvent_le_generalWidthLogarithmicRankScoreCharge
    (target : RealTrigPolynomial) (M : ℕ)
    {rankExponent : ℝ} (hrankExponent : 0 < rankExponent) (B A W H : ℝ)
    (determinantFloor covarianceRadius biasCap envelopeRadius amplitudeCap radius : ℝ)
    (energyExponent scoreExponent : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 < H)
    (hdeterminantFloor : 0 < determinantFloor)
    (hcovarianceRadius : 0 < covarianceRadius) (hbiasCap : 0 ≤ biasCap)
    (henvelopeRadius : 0 < envelopeRadius)
    (hamplitudeCap : 0 < amplitudeCap) (hradius : 0 < radius) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank rankExponent n
      let scoreRadius := logarithmicTailTolerance n scoreExponent
      let scoreCharge := target.initializationGeneralWidthLogarithmicRankScoreCharge
        n M rankExponent B A W H determinantFloor covarianceRadius biasCap envelopeRadius
          amplitudeCap radius energyExponent scoreExponent
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
          (compactifiedExactScoreEndpointSmallEvent target scoreRadius) ≤
        scoreCharge.toReal := by
  have hscore :=
    eventually_measure_compactifiedExactScoreEndpointSmallEvent_le_of_generalWidthScoreEnvironment_logarithmicRank
      M hrankExponent B A W H target determinantFloor covarianceRadius biasCap
        envelopeRadius amplitudeCap radius energyExponent scoreExponent hB hA hW hH
        hdeterminantFloor hcovarianceRadius hbiasCap henvelopeRadius hamplitudeCap hradius
  filter_upwards [hscore] with n hscore
  dsimp only
  let r := logarithmicHiddenRank rankExponent n
  let scoreRadius := logarithmicTailTolerance n scoreExponent
  let scoreCharge := target.initializationGeneralWidthLogarithmicRankScoreCharge
    n M rankExponent B A W H determinantFloor covarianceRadius biasCap envelopeRadius
      amplitudeCap radius energyExponent scoreExponent
  have hscoreENN :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (compactifiedExactScoreEndpointSmallEvent target scoreRadius) ≤ scoreCharge := by
    simpa only [r, scoreRadius, scoreCharge,
      initializationGeneralWidthLogarithmicRankScoreCharge] using hscore
  have hscoreTop : scoreCharge ≠ ∞ := by
    simpa only [scoreCharge] using
      target.initializationGeneralWidthLogarithmicRankScoreCharge_ne_top
        n M rankExponent B A W H determinantFloor covarianceRadius biasCap envelopeRadius
          amplitudeCap radius energyExponent scoreExponent
  exact ENNReal.toReal_mono hscoreTop hscoreENN

/-- At logarithmic rank, the literal full-entry lower-residual shell has an
inverse-logarithmic failure charge.  The residual radius is the shared
quantile calibrated to the same inverse-log budget. -/
theorem
    eventually_measureReal_compl_initializationFullEntryResidualL2LowerShellEvent_le_logarithmicRank_of_rowGramDetTail
    (target : RealTrigPolynomial) {rankExponent shellExponent : ℝ}
    (hshellExponent : 0 < shellExponent) (B A W H determinantScale shellSigma : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hdeterminantScale : 0 < determinantScale) (hshellSigma : 0 < shellSigma)
    (hshellSigmaSq : shellSigma ^ 2 ≤ (determinantScale / 2500) ^ 5 / 1875)
    (hrow : ∀ᶠ n : ℕ in atTop,
      ((initializationProbabilitySpace n (logarithmicHiddenRank rankExponent n) :
        Measure (InitializationCoordinate n (logarithmicHiddenRank rankExponent n) → ℝ)).map
          (nonAmplitudeEnvironmentTuple n (logarithmicHiddenRank rankExponent n))).real
          (sourceTrigonometricFiveOutputAnalysisRowGramDetEvent (n := n)
            (r := logarithmicHiddenRank rankExponent n) ((determinantScale / 2500) ^ 5))ᶜ <
        logarithmicTailTolerance n shellExponent) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank rankExponent n
      let q := logarithmicTailTolerance n shellExponent
      let residualFloor := initializationResidualFloorSharedQuantile shellSigma q
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
          (initializationFullEntryResidualL2LowerShellEvent
            target B A W H residualFloor)ᶜ ≤
        fullEntryGaussianFailureBudget n r B A W H + 2 * q := by
  let determinantFloor : ℝ := (determinantScale / 2500) ^ 5
  have hdeterminantFloor : 0 < determinantFloor := by
    dsimp only [determinantFloor]
    positivity
  have hshellSigmaSq' : shellSigma ^ 2 ≤ determinantFloor / 1875 := by
    simpa only [determinantFloor] using hshellSigmaSq
  have hq_lt_one := eventually_logarithmicTailTolerance_lt
    hshellExponent zero_lt_one
  filter_upwards [eventually_gt_atTop 1, hrow, hq_lt_one] with n hn hrow hq_lt_one
  dsimp only
  let r := logarithmicHiddenRank rankExponent n
  let q := logarithmicTailTolerance n shellExponent
  let residualFloor := initializationResidualFloorSharedQuantile shellSigma q
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let rowEvent := sourceTrigonometricFiveOutputAnalysisRowGramDetEvent
    (n := n) (r := r) determinantFloor
  let rowTail : ℝ≥0∞ := μ.map (nonAmplitudeEnvironmentTuple n r) rowEventᶜ
  let smallBall : ℝ≥0∞ :=
    (ENNReal.ofReal ((√(2 * Real.pi) * shellSigma)⁻¹) *
      ENNReal.ofReal (2 * residualFloor)) ^ 5
  have hq : 0 < q := logarithmicTailTolerance_pos hn shellExponent
  have hrow' : rowTail.toReal < q := by
    simpa only [r, q, rowTail, rowEvent, μ, determinantFloor, Measure.real] using hrow
  have hsmall : smallBall.toReal ≤ q / 8 := by
    simpa only [smallBall, residualFloor] using
      initializationSmallBallFailureBudget_le_q_div_eight
        hshellSigma hq hq_lt_one.le
  have hresidualENN : μ
      (initializationResidualL2LowerShellEvent target (n := n) (r := r) residualFloor)ᶜ ≤
      rowTail + smallBall := by
    simpa only [μ, rowTail, rowEvent, smallBall] using
      target.measure_compl_initializationResidualL2LowerShellEvent_le_of_trigonometricFiveRowGramDetLower
        (Nat.ne_of_gt (Nat.zero_lt_of_lt hn)) rowEvent
        (measurableSet_sourceTrigonometricFiveOutputAnalysisRowGramDetEvent determinantFloor)
        (measurable_uncurry_sourceInitialResidualL2FiniteTestNorm_trigonometricFiveTests target)
        hshellSigma hshellSigmaSq' (by
          intro e he
          exact he)
  have hchargeTop : rowTail + smallBall ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,
      ENNReal.pow_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)⟩
  have hresidualReal : μ.real
      (initializationResidualL2LowerShellEvent target (n := n) (r := r) residualFloor)ᶜ ≤
      2 * q := by
    have hmono := ENNReal.toReal_mono hchargeTop hresidualENN
    rw [ENNReal.toReal_add (measure_ne_top _ _)
      (ENNReal.pow_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))] at hmono
    have hsum : rowTail.toReal + smallBall.toReal ≤ q + q / 8 :=
      add_le_add hrow'.le hsmall
    exact hmono.trans (hsum.trans (by nlinarith))
  have hentry : μ.real (fullEntryEvent n r B A W H)ᶜ ≤
      fullEntryGaussianFailureBudget n r B A W H := by
    have hgood := initialization_fullEntry_measure_lower_bound_calibrated
      n r hB hA hW hH
    have hsum : μ.real (fullEntryEvent n r B A W H) +
        μ.real (fullEntryEvent n r B A W H)ᶜ = 1 :=
      probReal_add_probReal_compl (measurableSet_fullEntryEvent n r B A W H)
    dsimp only [μ] at hgood hsum ⊢
    linarith
  rw [initializationFullEntryResidualL2LowerShellEvent, compl_inter]
  exact (measureReal_union_le _ _).trans (add_le_add hentry hresidualReal)

/-- The existing logarithmic-rank five-row determinant tail discharges the
only analytic premise of the preceding residual-shell adapter. -/
theorem
    exists_pos_eventually_measureReal_compl_initializationFullEntryResidualL2LowerShellEvent_le_logarithmicRank
    (target : RealTrigPolynomial) {rankExponent shellExponent : ℝ}
    (hrankExponent : 2 ≤ rankExponent) (hshellExponent : 0 < shellExponent)
    (B A W H : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H) :
    ∃ determinantScale shellSigma : ℝ,
      0 < determinantScale ∧ 0 < shellSigma ∧
      shellSigma ^ 2 ≤ (determinantScale / 2500) ^ 5 / 1875 ∧
      ∀ᶠ n : ℕ in atTop,
        let r := logarithmicHiddenRank rankExponent n
        let q := logarithmicTailTolerance n shellExponent
        let residualFloor := initializationResidualFloorSharedQuantile shellSigma q
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real
            (initializationFullEntryResidualL2LowerShellEvent
              target B A W H residualFloor)ᶜ ≤
          fullEntryGaussianFailureBudget n r B A W H + 2 * q := by
  obtain ⟨determinantScale, hdeterminantScale, hrow⟩ :=
    exists_pos_eventually_sourceTrigonometricFiveRowGramDetEvent_compl_lt_logarithmicRank
      hrankExponent hshellExponent.le
  let determinantFloor : ℝ := (determinantScale / 2500) ^ 5
  let shellSigma : ℝ := Real.sqrt (determinantFloor / 1875) / 2
  have hdeterminantFloor : 0 < determinantFloor := by
    dsimp only [determinantFloor]
    positivity
  have hshellSigma : 0 < shellSigma := by
    dsimp only [shellSigma]
    positivity
  have hshellSigmaSq : shellSigma ^ 2 ≤ determinantFloor / 1875 := by
    have hnonneg : 0 ≤ determinantFloor / 1875 := by positivity
    have hsqrt : (Real.sqrt (determinantFloor / 1875)) ^ 2 =
        determinantFloor / 1875 := Real.sq_sqrt hnonneg
    dsimp only [shellSigma]
    nlinarith
  refine ⟨determinantScale, shellSigma, hdeterminantScale, hshellSigma, ?_, ?_⟩
  · simpa only [determinantFloor] using hshellSigmaSq
  exact target.eventually_measureReal_compl_initializationFullEntryResidualL2LowerShellEvent_le_logarithmicRank_of_rowGramDetTail
    hshellExponent B A W H determinantScale shellSigma hB hA hW hH
      hdeterminantScale hshellSigma (by simpa only [determinantFloor] using hshellSigmaSq) hrow

/-- The analytic-net core ledger with both independent probability inputs
made literal: the adapted general-width score charge and the logarithmic-rank
lower-residual-shell charge.  Its sole source-side premise is the exact
five-row determinant-event tail consumed by the Gaussian small-ball lemma. -/
theorem
    eventually_measureReal_initializationPostKickAnalyticCurveNetCoreGoodEvent_lower_of_generalWidthScore_and_rowGramDetTail
    (target : RealTrigPolynomial) (K M N₀ Dnet : ℕ)
    {rankExponent : ℝ} (hrankExponent : 0 < rankExponent)
    (B A W H step sourceRadius : ℝ) (curveRadius : ℕ → ℝ)
    (determinantFloor covarianceRadius biasCap envelopeRadius amplitudeCap radius : ℝ)
    (energyExponent scoreExponent shellExponent determinantScale shellSigma : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 < H)
    (hsourceRadius : 0 < sourceRadius)
    (hdeterminantFloor : 0 < determinantFloor)
    (hcovarianceRadius : 0 < covarianceRadius) (hbiasCap : 0 ≤ biasCap)
    (henvelopeRadius : 0 < envelopeRadius)
    (hamplitudeCap : 0 < amplitudeCap) (hradius : 0 < radius)
    (hshellExponent : 0 < shellExponent)
    (hdeterminantScale : 0 < determinantScale) (hshellSigma : 0 < shellSigma)
    (hshellSigmaSq : shellSigma ^ 2 ≤ (determinantScale / 2500) ^ 5 / 1875)
    (hrow : ∀ᶠ n : ℕ in atTop,
      ((initializationProbabilitySpace n (logarithmicHiddenRank rankExponent n) :
        Measure (InitializationCoordinate n (logarithmicHiddenRank rankExponent n) → ℝ)).map
          (nonAmplitudeEnvironmentTuple n (logarithmicHiddenRank rankExponent n))).real
          (sourceTrigonometricFiveOutputAnalysisRowGramDetEvent (n := n)
            (r := logarithmicHiddenRank rankExponent n) ((determinantScale / 2500) ^ 5))ᶜ <
        logarithmicTailTolerance n shellExponent) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank rankExponent n
      let d := analyticCurveNetTaylorDegree (K + M + N₀ + Dnet + 2) n
      let L := analyticCurveNetPolynomialGridParameter (K + M + 2) n
      let N := n - 1
      let scoreRadius := logarithmicTailTolerance n scoreExponent
      let q := logarithmicTailTolerance n shellExponent
      let residualFloor := initializationResidualFloorSharedQuantile shellSigma q
      let scoreCharge := target.initializationGeneralWidthLogarithmicRankScoreCharge
        n M rankExponent B A W H determinantFloor covarianceRadius biasCap envelopeRadius
          amplitudeCap radius energyExponent scoreExponent
      1 - (fullEntryGaussianFailureBudget n r B A W H +
          postKickAnalyticCurveNetFailureBudget n r d L N 1 +
          scoreCharge.toReal +
          (fullEntryGaussianFailureBudget n r B A W H + 2 * q) +
          (1 / 3 : ℝ) / sourceRadius ^ 2) ≤
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real
          (target.initializationPostKickAnalyticCurveNetCoreGoodEvent
            n r d L N B A W H (curveRadius n) step 1 scoreRadius
              residualFloor sourceRadius) := by
  have hscore :=
    target.eventually_measureReal_compactifiedExactScoreEndpointSmallEvent_le_generalWidthLogarithmicRankScoreCharge
      M hrankExponent B A W H determinantFloor covarianceRadius biasCap envelopeRadius
        amplitudeCap radius energyExponent scoreExponent hB hA hW hH hdeterminantFloor
        hcovarianceRadius hbiasCap henvelopeRadius hamplitudeCap hradius
  have hshell :=
    target.eventually_measureReal_compl_initializationFullEntryResidualL2LowerShellEvent_le_logarithmicRank_of_rowGramDetTail
      hshellExponent B A W H determinantScale shellSigma hB hA hW hH.le
        hdeterminantScale hshellSigma hshellSigmaSq hrow
  have hrankPos : ∀ᶠ n : ℕ in atTop, 0 < logarithmicHiddenRank rankExponent n :=
    (tendsto_logarithmicHiddenRank_atTop hrankExponent).eventually (eventually_gt_atTop 0)
  filter_upwards [eventually_gt_atTop 1, hrankPos, hscore, hshell] with
      n hn hrankPos hscore hshell
  dsimp only
  let r := logarithmicHiddenRank rankExponent n
  let d := analyticCurveNetTaylorDegree (K + M + N₀ + Dnet + 2) n
  let L := analyticCurveNetPolynomialGridParameter (K + M + 2) n
  let N := n - 1
  let scoreRadius := logarithmicTailTolerance n scoreExponent
  let q := logarithmicTailTolerance n shellExponent
  let residualFloor := initializationResidualFloorSharedQuantile shellSigma q
  exact target.measureReal_initializationPostKickAnalyticCurveNetCoreGoodEvent_lower
    (Nat.ne_of_gt (Nat.zero_lt_of_lt hn)) (Nat.ne_of_gt hrankPos) (by omega)
      hB hA hW hH.le (by norm_num) hsourceRadius hscore
      (by simpa only [r, q, residualFloor] using hshell)

/-- Fully analytic logarithmic-rank core probability: the existing source
five-row determinant tail selects the determinant scale and Gaussian shell
scale, so neither `hscore` nor `hrow` remains as a caller hypothesis. -/
theorem
    exists_pos_eventually_measureReal_initializationPostKickAnalyticCurveNetCoreGoodEvent_lower_of_generalWidthScore
    (target : RealTrigPolynomial) (K M N₀ Dnet : ℕ)
    {rankExponent : ℝ} (hrankExponent : 2 ≤ rankExponent)
    (B A W H step sourceRadius : ℝ) (curveRadius : ℕ → ℝ)
    (determinantFloor covarianceRadius biasCap envelopeRadius amplitudeCap radius : ℝ)
    (energyExponent scoreExponent shellExponent : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 < H)
    (hsourceRadius : 0 < sourceRadius)
    (hdeterminantFloor : 0 < determinantFloor)
    (hcovarianceRadius : 0 < covarianceRadius) (hbiasCap : 0 ≤ biasCap)
    (henvelopeRadius : 0 < envelopeRadius)
    (hamplitudeCap : 0 < amplitudeCap) (hradius : 0 < radius)
    (hshellExponent : 0 < shellExponent) :
    ∃ determinantScale shellSigma : ℝ,
      0 < determinantScale ∧ 0 < shellSigma ∧
      shellSigma ^ 2 ≤ (determinantScale / 2500) ^ 5 / 1875 ∧
      ∀ᶠ n : ℕ in atTop,
        let r := logarithmicHiddenRank rankExponent n
        let d := analyticCurveNetTaylorDegree (K + M + N₀ + Dnet + 2) n
        let L := analyticCurveNetPolynomialGridParameter (K + M + 2) n
        let N := n - 1
        let scoreRadius := logarithmicTailTolerance n scoreExponent
        let q := logarithmicTailTolerance n shellExponent
        let residualFloor := initializationResidualFloorSharedQuantile shellSigma q
        let scoreCharge := target.initializationGeneralWidthLogarithmicRankScoreCharge
          n M rankExponent B A W H determinantFloor covarianceRadius biasCap envelopeRadius
            amplitudeCap radius energyExponent scoreExponent
        1 - (fullEntryGaussianFailureBudget n r B A W H +
            postKickAnalyticCurveNetFailureBudget n r d L N 1 +
            scoreCharge.toReal +
            (fullEntryGaussianFailureBudget n r B A W H + 2 * q) +
            (1 / 3 : ℝ) / sourceRadius ^ 2) ≤
          (initializationProbabilitySpace n r :
            Measure (InitializationCoordinate n r → ℝ)).real
            (target.initializationPostKickAnalyticCurveNetCoreGoodEvent
              n r d L N B A W H (curveRadius n) step 1 scoreRadius
                residualFloor sourceRadius) := by
  have hrankExponentPos : 0 < rankExponent :=
    lt_of_lt_of_le (by norm_num) hrankExponent
  obtain ⟨determinantScale, hdeterminantScale, hrow⟩ :=
    exists_pos_eventually_sourceTrigonometricFiveRowGramDetEvent_compl_lt_logarithmicRank
      hrankExponent hshellExponent.le
  let determinantShellFloor : ℝ := (determinantScale / 2500) ^ 5
  let shellSigma : ℝ := Real.sqrt (determinantShellFloor / 1875) / 2
  have hdeterminantShellFloor : 0 < determinantShellFloor := by
    dsimp only [determinantShellFloor]
    positivity
  have hshellSigma : 0 < shellSigma := by
    dsimp only [shellSigma]
    positivity
  have hshellSigmaSq : shellSigma ^ 2 ≤ determinantShellFloor / 1875 := by
    have hnonneg : 0 ≤ determinantShellFloor / 1875 := by positivity
    have hsqrt : (Real.sqrt (determinantShellFloor / 1875)) ^ 2 =
        determinantShellFloor / 1875 := Real.sq_sqrt hnonneg
    dsimp only [shellSigma]
    nlinarith
  refine ⟨determinantScale, shellSigma, hdeterminantScale, hshellSigma, ?_, ?_⟩
  · simpa only [determinantShellFloor] using hshellSigmaSq
  exact target.eventually_measureReal_initializationPostKickAnalyticCurveNetCoreGoodEvent_lower_of_generalWidthScore_and_rowGramDetTail
    K M N₀ Dnet hrankExponentPos B A W H step sourceRadius curveRadius determinantFloor
      covarianceRadius biasCap envelopeRadius amplitudeCap radius energyExponent scoreExponent
      shellExponent determinantScale shellSigma hB hA hW hH hsourceRadius hdeterminantFloor
      hcovarianceRadius hbiasCap henvelopeRadius hamplitudeCap hradius hshellExponent
      hdeterminantScale hshellSigma
      (by simpa only [determinantShellFloor] using hshellSigmaSq) hrow

/-- On the explicit degree, coefficient-grid, endpoint-grid, and logarithmic
rank schedules, the analytic-net core probability uses the literal adapted
score charge.  Only the independent lower-residual-shell estimate remains as
a probabilistic hypothesis. -/
theorem
    eventually_measureReal_initializationPostKickAnalyticCurveNetCoreGoodEvent_lower_of_generalWidthScore
    (target : RealTrigPolynomial) (K M N₀ Dnet : ℕ)
    {rankExponent : ℝ} (hrankExponent : 0 < rankExponent)
    (B A W H curveRadius step residualFloor sourceRadius : ℝ)
    (determinantFloor covarianceRadius biasCap envelopeRadius amplitudeCap radius : ℝ)
    (energyExponent scoreExponent : ℝ) (shellFailure : ℕ → ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 < H)
    (hsourceRadius : 0 < sourceRadius)
    (hdeterminantFloor : 0 < determinantFloor)
    (hcovarianceRadius : 0 < covarianceRadius) (hbiasCap : 0 ≤ biasCap)
    (henvelopeRadius : 0 < envelopeRadius)
    (hamplitudeCap : 0 < amplitudeCap) (hradius : 0 < radius)
    (hshell : ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank rankExponent n
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializationFullEntryResidualL2LowerShellEvent
          target B A W H residualFloor)ᶜ ≤ shellFailure n) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank rankExponent n
      let d := analyticCurveNetTaylorDegree (K + M + N₀ + Dnet + 2) n
      let L := analyticCurveNetPolynomialGridParameter (K + M + 2) n
      let N := n - 1
      let scoreRadius := logarithmicTailTolerance n scoreExponent
      let scoreCharge := target.initializationGeneralWidthLogarithmicRankScoreCharge
        n M rankExponent B A W H determinantFloor covarianceRadius biasCap envelopeRadius
          amplitudeCap radius energyExponent scoreExponent
      1 - (fullEntryGaussianFailureBudget n r B A W H +
          postKickAnalyticCurveNetFailureBudget n r d L N 1 +
          scoreCharge.toReal + shellFailure n + (1 / 3 : ℝ) / sourceRadius ^ 2) ≤
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real
          (target.initializationPostKickAnalyticCurveNetCoreGoodEvent
            n r d L N B A W H curveRadius step 1 scoreRadius
              residualFloor sourceRadius) := by
  have hscoreRealSchedule :=
    target.eventually_measureReal_compactifiedExactScoreEndpointSmallEvent_le_generalWidthLogarithmicRankScoreCharge
      M hrankExponent B A W H determinantFloor covarianceRadius biasCap envelopeRadius
        amplitudeCap radius energyExponent scoreExponent hB hA hW hH hdeterminantFloor
        hcovarianceRadius hbiasCap henvelopeRadius hamplitudeCap hradius
  have hrankPos : ∀ᶠ n : ℕ in atTop, 0 < logarithmicHiddenRank rankExponent n :=
    (tendsto_logarithmicHiddenRank_atTop hrankExponent).eventually (eventually_gt_atTop 0)
  filter_upwards [eventually_gt_atTop 1, hrankPos, hscoreRealSchedule, hshell] with
      n hn hrankPos hscoreReal hshell
  dsimp only
  let r := logarithmicHiddenRank rankExponent n
  let d := analyticCurveNetTaylorDegree (K + M + N₀ + Dnet + 2) n
  let L := analyticCurveNetPolynomialGridParameter (K + M + 2) n
  let N := n - 1
  let scoreRadius := logarithmicTailTolerance n scoreExponent
  let scoreCharge := target.initializationGeneralWidthLogarithmicRankScoreCharge
    n M rankExponent B A W H determinantFloor covarianceRadius biasCap envelopeRadius
      amplitudeCap radius energyExponent scoreExponent
  exact target.measureReal_initializationPostKickAnalyticCurveNetCoreGoodEvent_lower
    (Nat.ne_of_gt (Nat.zero_lt_of_lt hn)) (Nat.ne_of_gt hrankPos) (by omega)
      hB hA hW hH.le (by norm_num) hsourceRadius hscoreReal
      (by simpa only [r] using hshell)

end RealTrigPolynomial

end

end MMNNTrain
