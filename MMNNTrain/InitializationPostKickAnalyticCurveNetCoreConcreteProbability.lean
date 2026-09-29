import MMNNTrain.InitializationPostKickAnalyticCurveNetCoreGoodEvent
import MMNNTrain.InitializationPostKickAnalyticCurveNetCoreGeneralWidthScoreProbability
import MMNNTrain.InitializationReferenceCosineKernelAdaptedCommonEnergyFiniteNetTail
import MMNNTrain.InitializationTrigonometricFiveFiniteMargin
import MMNNTrain.InitializationPostKickAnalyticCurveNetCoreChordJetProbability
import MMNNTrain.InitializationPostKickCombinedFieldGoodEvent
import MMNNTrain.MeasureRealIntersectionTailLowerBound

/-!
# Concrete probability ledger for the analytic-net core event

This module eliminates the abstract score and shell failure variables from
the core-event ledger.  The score charge is the existing kernel-adapted
finite-net small-ball charge, while the residual charge is the existing
trigonometric-five singular-margin tail.
-/

namespace MMNNTrain

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

namespace RealTrigPolynomial

/-- Intersecting with the sharp entry event reuses the full-entry part already
contained in `good`; only the new initialized-field tail is charged. -/
theorem measureReal_inter_sharpEntry_lower_of_subset_fullEntry
    {n r : ℕ} {μ : Measure (InitializationCoordinate n r → ℝ)}
    [IsFiniteMeasure μ]
    (good fullEntry fieldTail : Set (InitializationCoordinate n r → ℝ))
    {goodFailure fieldFailure : ℝ}
    (hgood : 1 - goodFailure ≤ μ.real good)
    (hgoodEntry : good ⊆ fullEntry)
    (hfieldTail : μ.real fieldTail ≤ fieldFailure) :
    1 - (goodFailure + fieldFailure) ≤
      μ.real (good ∩ (fullEntry ∩ fieldTailᶜ)) := by
  have hgoodTail := measureReal_inter_compl_lower_of_measure_le μ good fieldTail
    hgood hfieldTail
  calc
    1 - (goodFailure + fieldFailure) = (1 - goodFailure) - fieldFailure := by ring
    _ ≤ μ.real (good ∩ fieldTailᶜ) := hgoodTail
    _ ≤ μ.real (good ∩ (fullEntry ∩ fieldTailᶜ)) := measureReal_mono (by
      intro z hz
      exact ⟨hz.1, hgoodEntry hz.1, hz.2⟩)

/-- Fully scheduled probability bound for the analytic-net core event using
the canonical uniform chord-jet score tail and the scheduled source-five-row
residual-shell tail.  Neither score nor shell failure is a caller-supplied
probability input; only the deterministic parameters of the core event and a
positive shell exponent remain explicit.
-/
theorem
    exists_pos_eventually_measureReal_initializationPostKickAnalyticCurveNetCoreGoodEvent_lower_of_chordJetScore_and_sourceFiveShell
    (target : RealTrigPolynomial) (K M N₀ Dnet : ℕ)
    {rankExponent D shellExponent : ℝ} (hrankExponent : 2 ≤ rankExponent)
    (hD : 0 < D) (hshellExponent : 0 < shellExponent)
    (B A W H step sourceRadius : ℝ) (curveRadius : ℕ → ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 < H)
    (hsourceRadius : 0 < sourceRadius) :
    ∃ determinantScale shellSigma : ℝ,
      0 < determinantScale ∧ 0 < shellSigma ∧
      shellSigma ^ 2 ≤ (determinantScale / 2500) ^ 5 / 1875 ∧
      ∀ᶠ n : ℕ in atTop,
        let r := logarithmicHiddenRank rankExponent n
        let d := analyticCurveNetTaylorDegree (K + M + N₀ + Dnet + 2) n
        let L := analyticCurveNetPolynomialGridParameter (K + M + 2) n
        let N := n - 1
        let scoreRadius := logarithmicTailTolerance n (D + 4)
        let q := logarithmicTailTolerance n shellExponent
        let residualFloor := initializationResidualFloorSharedQuantile shellSigma q
        1 - (fullEntryGaussianFailureBudget n r B A W H +
            postKickAnalyticCurveNetFailureBudget n r d L N 1 +
            9 * logarithmicTailTolerance n D +
            (fullEntryGaussianFailureBudget n r B A W H + 2 * q) +
            (1 / 3 : ℝ) / sourceRadius ^ 2) ≤
          (initializationProbabilitySpace n r :
            Measure (InitializationCoordinate n r → ℝ)).real
            (target.initializationPostKickAnalyticCurveNetCoreGoodEvent
              n r d L N B A W H (curveRadius n) step 1 scoreRadius
                residualFloor sourceRadius) := by
  obtain ⟨determinantScale, shellSigma, hdeterminantScale, hshellSigma,
    hshellSigmaSq, hresidual⟩ :=
      target.exists_pos_eventually_measureReal_compl_initializationFullEntryResidualL2LowerShellEvent_le_logarithmicRank
        (rankExponent := rankExponent) (shellExponent := shellExponent)
        hrankExponent hshellExponent B A W H hB hA hW hH.le
  let shellFailure : ℕ → ℝ := fun n ↦
    fullEntryGaussianFailureBudget n (logarithmicHiddenRank rankExponent n) B A W H +
      2 * logarithmicTailTolerance n shellExponent
  have hshell : ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank rankExponent n
      let q := logarithmicTailTolerance n shellExponent
      let residualFloor := initializationResidualFloorSharedQuantile shellSigma q
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializationFullEntryResidualL2LowerShellEvent
          target B A W H residualFloor)ᶜ ≤ shellFailure n := by
    simpa only [shellFailure] using hresidual
  have hcore :=
    target.eventually_measureReal_initializationPostKickAnalyticCurveNetCoreGoodEvent_lower_of_chordJetScore
      K M N₀ Dnet hrankExponent hD B A W H step sourceRadius curveRadius shellSigma
      shellExponent shellFailure hB hA hW hH hsourceRadius hshell
  refine ⟨determinantScale, shellSigma, hdeterminantScale, hshellSigma,
    hshellSigmaSq, ?_⟩
  simpa only [shellFailure] using hcore

/-- Concrete combination of the analytic-net, kernel-adapted score, and
trigonometric residual-shell ledgers. -/
theorem measureReal_initializationPostKickAnalyticCurveNetCoreGoodEvent_lower_concrete
    (target : RealTrigPolynomial) {n r d L N M : ℕ}
    (E : {q : ℝ × ℝ // q ∈ compactifiedChordEndpointGrid N} →
      Set (NonAmplitudeEnvironment n r))
    (energyUpperFailure : {q : ℝ × ℝ // q ∈ compactifiedChordEndpointGrid N} → ℝ≥0∞)
    (shellE : Set (NonAmplitudeEnvironment n r))
    {B A W H R step epsilon scoreRadius residualFloor sourceRadius
      covarianceRadius biasCap envelopeRadius energyFloor energyCeiling sigma
      coefficientRadius shellSigma : ℝ}
    (hn : 0 < n) (hr : 0 < r) (hN : 0 < N)
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hepsilon : 0 ≤ epsilon) (hsourceRadius : 0 < sourceRadius)
    (hrank : 2 * (M + 3) < r) (henergyFloor : 0 ≤ energyFloor)
    (hsigmaSq : sigma ^ 2 ≤
      ((outerWeightVariance r : ℝ) * energyFloor) ^ 5 * (1 / 32 : ℝ) /
        (5 * (outerWeightVariance r : ℝ) * energyCeiling) ^ 4)
    (hT : 0 < 5 * (outerWeightVariance r : ℝ) * energyCeiling)
    (hscoreRadius : 0 ≤ scoreRadius)
    (hthreshold : 0 ≤
      kernelAdaptedCommonEnergyFiniteNetRadius (n := n) (r := r)
          N B A W target scoreRadius +
        initializationFullEntryHiddenTaylorScoreComparisonEnvelope n r M A W H
          (B + target.coefficientSum) 1)
    (hE : ∀ p, MeasurableSet (E p))
    (hfrequency : ∀ p, ∀ e ∈ E p,
      e ∈ nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r)
    (hcovarianceRadius : 0 < covarianceRadius) (hbiasCap : 0 ≤ biasCap)
    (hbias : ∀ p, ∀ e ∈ E p, |outerWeightMatrixEnvironmentOutputBias n r
      (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))| ≤ biasCap)
    (henvelopeRadius : 0 < envelopeRadius)
    (hcoefficientRadius : 0 ≤ coefficientRadius) (hsigma : 0 < sigma)
    (hbudget : energyFloor + covarianceRadius *
      (biasCap + target.coefficientSum + envelopeRadius) ^ 2 ≤ coefficientRadius ^ 2 / 3)
    (hsingular : ∀ p, ∀ e ∈ E p, sigma ≤ LinearMap.singularValues
      (frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMap
        (n := n) (r := r) (M := M) e
        (nonAmplitudeEnvironmentCompactifiedChordSection n r p.1.1 p.1.2 e)
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r p.1.1 p.1.2 e)
        trigonometricFiveTests) 4)
    (hupper : ∀ p,
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | energyCeiling <
          initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy n r M
            target.eval (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily
              n r 5 p.1.1 p.1.2)
            (outerWeightMatrixEnvironmentTuple n r z,
              (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
                n r M z).fst)} ≤ energyUpperFailure p)
    (henergyUpperFailure : ∀ p, energyUpperFailure p ≠ ∞)
    (hshellE : MeasurableSet shellE) (hshellSigma : 0 < shellSigma)
    (hshellSingular : ∀ e ∈ shellE, shellSigma ≤ LinearMap.singularValues
      (scaledSourceTrigonometricFiveOutputAnalysisEuclideanLinearMap e) 4) :
    let scoreCharge : ℝ≥0∞ :=
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (fullEntryEvent n r B A W H)ᶜ +
        ∑ p, kernelAdaptedCommonEnergyNodeFailureCharge B A W H M target (E p)
          covarianceRadius envelopeRadius sigma coefficientRadius
          (kernelAdaptedCommonEnergyFiniteNetRadius (n := n) (r := r)
            N B A W target scoreRadius) (energyUpperFailure p)
    let residualCharge : ℝ≥0∞ :=
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
          (nonAmplitudeEnvironmentTuple n r) shellEᶜ +
        (ENNReal.ofReal ((√(2 * Real.pi) * shellSigma)⁻¹) *
          ENNReal.ofReal (2 * residualFloor)) ^ 5
    1 - (fullEntryGaussianFailureBudget n r B A W H +
        postKickAnalyticCurveNetFailureBudget n r d L N epsilon +
        scoreCharge.toReal +
        (fullEntryGaussianFailureBudget n r B A W H + residualCharge.toReal) +
        (1 / 3 : ℝ) / sourceRadius ^ 2) ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (target.initializationPostKickAnalyticCurveNetCoreGoodEvent
          n r d L N B A W H R step epsilon scoreRadius residualFloor sourceRadius) := by
  dsimp only
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let scoreCharge : ℝ≥0∞ := μ (fullEntryEvent n r B A W H)ᶜ +
    ∑ p, kernelAdaptedCommonEnergyNodeFailureCharge B A W H M target (E p)
      covarianceRadius envelopeRadius sigma coefficientRadius
      (kernelAdaptedCommonEnergyFiniteNetRadius (n := n) (r := r)
        N B A W target scoreRadius) (energyUpperFailure p)
  let residualCharge : ℝ≥0∞ := μ.map (nonAmplitudeEnvironmentTuple n r) shellEᶜ +
    (ENNReal.ofReal ((√(2 * Real.pi) * shellSigma)⁻¹) *
      ENNReal.ofReal (2 * residualFloor)) ^ 5
  have hscoreENN : μ (compactifiedExactScoreEndpointSmallEvent target scoreRadius) ≤
      scoreCharge := by
    simpa only [μ, scoreCharge] using
      measure_compactifiedExactScoreEndpointSmallEvent_le_of_kernelAdaptedCommonEnergy_grid
        B A W H M target E energyUpperFailure hn hN hcenter hB hA hW hH hrank
        henergyFloor hsigmaSq hT hscoreRadius hthreshold hE hfrequency
        hcovarianceRadius hbiasCap hbias henvelopeRadius hcoefficientRadius hsigma
        hbudget hsingular hupper
  have hscoreTop : scoreCharge ≠ ∞ := by
    dsimp only [scoreCharge, kernelAdaptedCommonEnergyNodeFailureCharge]
    simp [measure_ne_top, henergyUpperFailure]
    intro x y hxy
    constructor
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top)
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top (by norm_num)
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))
  have hscoreReal : μ.real (compactifiedExactScoreEndpointSmallEvent target scoreRadius) ≤
      scoreCharge.toReal := ENNReal.toReal_mono hscoreTop hscoreENN
  have hresidualENN : μ
      (initializationResidualL2LowerShellEvent target (n := n) (r := r) residualFloor)ᶜ ≤
      residualCharge := by
    simpa only [μ, residualCharge] using
      target.measure_compl_initializationResidualL2LowerShellEvent_le_of_trigonometricFiveFiniteMargin
        (Nat.ne_of_gt hn) shellE hshellE hshellSigma hshellSingular
  have hresidualTop : residualCharge ≠ ∞ := by
    dsimp only [residualCharge]
    exact ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,
      ENNReal.pow_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)⟩
  have hresidualReal : μ.real
      (initializationResidualL2LowerShellEvent target (n := n) (r := r) residualFloor)ᶜ ≤
      residualCharge.toReal := ENNReal.toReal_mono hresidualTop hresidualENN
  have hentry : μ.real (fullEntryEvent n r B A W H)ᶜ ≤
      fullEntryGaussianFailureBudget n r B A W H := by
    have hgood := initialization_fullEntry_measure_lower_bound_calibrated
      n r hB hA hW hH
    have hsum : μ.real (fullEntryEvent n r B A W H) +
        μ.real (fullEntryEvent n r B A W H)ᶜ = 1 :=
      probReal_add_probReal_compl (measurableSet_fullEntryEvent n r B A W H)
    dsimp only [μ] at hgood hsum ⊢
    linarith
  have hshellReal : μ.real
      (initializationFullEntryResidualL2LowerShellEvent target B A W H residualFloor)ᶜ ≤
      fullEntryGaussianFailureBudget n r B A W H + residualCharge.toReal := by
    rw [initializationFullEntryResidualL2LowerShellEvent, compl_inter]
    exact (measureReal_union_le _ _).trans (add_le_add hentry hresidualReal)
  exact target.measureReal_initializationPostKickAnalyticCurveNetCoreGoodEvent_lower
    (Nat.ne_of_gt hn) (Nat.ne_of_gt hr) hN hB hA hW hH hepsilon hsourceRadius
      hscoreReal hshellReal

/-- The exact-score analytic-core event and the paper's TA1 input event hold
simultaneously with the sum of their already established failure charges.
This is the common initialization event consumed by the entry/capture stage;
no independence between its two components is assumed. -/
theorem
    exists_pos_eventually_measureReal_initializationPostKickCoreAndTA1GoodEvent_lower
    (target : RealTrigPolynomial) (K M N₀ Dnet : ℕ)
    {rankExponent D shellExponent : ℝ} (hrankExponent : 2 ≤ rankExponent)
    (hD : 0 < D) (hshellExponent : 0 < shellExponent)
    (B A W H step sourceRadius : ℝ) (curveRadius : ℕ → ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 < H)
    (hsourceRadius : 0 < sourceRadius) :
    ∃ determinantScale shellSigma : ℝ,
      0 < determinantScale ∧ 0 < shellSigma ∧
      shellSigma ^ 2 ≤ (determinantScale / 2500) ^ 5 / 1875 ∧
      ∀ᶠ n : ℕ in atTop,
        let r := logarithmicHiddenRank rankExponent n
        let d := analyticCurveNetTaylorDegree (K + M + N₀ + Dnet + 2) n
        let L := analyticCurveNetPolynomialGridParameter (K + M + 2) n
        let N := n - 1
        let scoreRadius := logarithmicTailTolerance n (D + 4)
        let q := logarithmicTailTolerance n shellExponent
        let residualFloor := initializationResidualFloorSharedQuantile shellSigma q
        1 - (fullEntryGaussianFailureBudget n r B A W H +
            postKickAnalyticCurveNetFailureBudget n r d L N 1 +
            9 * logarithmicTailTolerance n D +
            (fullEntryGaussianFailureBudget n r B A W H + 2 * q) +
            (1 / 3 : ℝ) / sourceRadius ^ 2 +
            16 * logarithmicTailTolerance n D) ≤
          (initializationProbabilitySpace n r :
            Measure (InitializationCoordinate n r → ℝ)).real
            (target.initializationPostKickAnalyticCurveNetCoreGoodEvent
                n r d L N B A W H (curveRadius n) step 1 scoreRadius
                  residualFloor sourceRadius ∩
              initializationPostKickTA1InputGoodEvent rankExponent D target n) := by
  obtain ⟨determinantScale, shellSigma, hdeterminantScale, hshellSigma,
      hshellSigmaSq, hcore⟩ :=
    target.exists_pos_eventually_measureReal_initializationPostKickAnalyticCurveNetCoreGoodEvent_lower_of_chordJetScore_and_sourceFiveShell
      K M N₀ Dnet hrankExponent hD hshellExponent B A W H step sourceRadius curveRadius
      hB hA hW hH hsourceRadius
  have hTA1 := eventually_initializationPostKickTA1InputGoodEvent_failure_le
    (target := target) hrankExponent hD
  refine ⟨determinantScale, shellSigma, hdeterminantScale, hshellSigma,
    hshellSigmaSq, ?_⟩
  filter_upwards [hcore, hTA1] with n hcore hTA1
  dsimp only at hcore hTA1 ⊢
  let r := logarithmicHiddenRank rankExponent n
  let d := analyticCurveNetTaylorDegree (K + M + N₀ + Dnet + 2) n
  let L := analyticCurveNetPolynomialGridParameter (K + M + 2) n
  let N := n - 1
  let scoreRadius := logarithmicTailTolerance n (D + 4)
  let q := logarithmicTailTolerance n shellExponent
  let residualFloor := initializationResidualFloorSharedQuantile shellSigma q
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let core := target.initializationPostKickAnalyticCurveNetCoreGoodEvent
    n r d L N B A W H (curveRadius n) step 1 scoreRadius residualFloor sourceRadius
  let ta1 := initializationPostKickTA1InputGoodEvent rankExponent D target n
  have hta1 : μ.real ta1ᶜ ≤ 16 * logarithmicTailTolerance n D := by
    simpa only [μ, r, logarithmicTailTolerance] using hTA1
  have hcore' :
      1 - (fullEntryGaussianFailureBudget n r B A W H +
          postKickAnalyticCurveNetFailureBudget n r d L N 1 +
          9 * logarithmicTailTolerance n D +
          (fullEntryGaussianFailureBudget n r B A W H + 2 * q) +
      (1 / 3 : ℝ) / sourceRadius ^ 2) ≤ μ.real core := by
    simpa only [μ, core, r, d, L, N, scoreRadius, q, residualFloor,
      logarithmicTailTolerance] using hcore
  have hjoint := measureReal_inter_compl_lower_of_measure_le μ core ta1ᶜ hcore' hta1
  calc
    1 - (fullEntryGaussianFailureBudget n r B A W H +
        postKickAnalyticCurveNetFailureBudget n r d L N 1 +
        9 * logarithmicTailTolerance n D +
        (fullEntryGaussianFailureBudget n r B A W H + 2 * q) +
        (1 / 3 : ℝ) / sourceRadius ^ 2 +
        16 * logarithmicTailTolerance n D) =
      (1 - (fullEntryGaussianFailureBudget n r B A W H +
        postKickAnalyticCurveNetFailureBudget n r d L N 1 +
        9 * logarithmicTailTolerance n D +
        (fullEntryGaussianFailureBudget n r B A W H + 2 * q) +
        (1 / 3 : ℝ) / sourceRadius ^ 2)) -
          16 * logarithmicTailTolerance n D := by ring
    _ ≤ μ.real (core ∩ ta1) := by
      simpa only [compl_compl] using hjoint

/-- The core/TA1 event intersects the sharp entry event without paying the
full-entry probability twice.  The only additional charge is the tail of the
initialized post-kick amplitude field. -/
theorem
    exists_pos_eventually_measureReal_initializationPostKickCoreTA1SharpEntryGoodEvent_lower
    (target : RealTrigPolynomial) (K M N₀ Dnet : ℕ)
    {rankExponent D shellExponent : ℝ} (hrankExponent : 2 ≤ rankExponent)
    (hD : 0 < D) (hshellExponent : 0 < shellExponent)
    (B A W H step sourceRadius : ℝ) (curveRadius : ℕ → ℝ)
    (etaKick fieldFailure : ℕ → ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 < H)
    (hsourceRadius : 0 < sourceRadius)
    (hfieldTail : ∀ᶠ n : ℕ in atTop,
      (initializationProbabilitySpace n (logarithmicHiddenRank rankExponent n) :
        Measure (InitializationCoordinate n (logarithmicHiddenRank rankExponent n) → ℝ)).real
        (initializationPostFirstKickOutputInitialAmplitudeFieldTailEvent
          target n (logarithmicHiddenRank rankExponent n) (etaKick n) (3 / 4)) ≤
        fieldFailure n) :
    ∃ determinantScale shellSigma : ℝ,
      0 < determinantScale ∧ 0 < shellSigma ∧
      shellSigma ^ 2 ≤ (determinantScale / 2500) ^ 5 / 1875 ∧
      ∀ᶠ n : ℕ in atTop,
        let r := logarithmicHiddenRank rankExponent n
        let d := analyticCurveNetTaylorDegree (K + M + N₀ + Dnet + 2) n
        let L := analyticCurveNetPolynomialGridParameter (K + M + 2) n
        let N := n - 1
        let scoreRadius := logarithmicTailTolerance n (D + 4)
        let q := logarithmicTailTolerance n shellExponent
        let residualFloor := initializationResidualFloorSharedQuantile shellSigma q
        let core := target.initializationPostKickAnalyticCurveNetCoreGoodEvent
          n r d L N B A W H (curveRadius n) step 1 scoreRadius residualFloor sourceRadius
        let ta1 := initializationPostKickTA1InputGoodEvent rankExponent D target n
        let sharpEntry := initializationPostKickSharpEntryEnergyGoodEvent
          target n r B A W H (etaKick n)
        1 - (fullEntryGaussianFailureBudget n r B A W H +
            postKickAnalyticCurveNetFailureBudget n r d L N 1 +
            9 * logarithmicTailTolerance n D +
            (fullEntryGaussianFailureBudget n r B A W H + 2 * q) +
            (1 / 3 : ℝ) / sourceRadius ^ 2 +
            16 * logarithmicTailTolerance n D + fieldFailure n) ≤
          (initializationProbabilitySpace n r :
            Measure (InitializationCoordinate n r → ℝ)).real
            ((core ∩ ta1) ∩ sharpEntry) := by
  obtain ⟨determinantScale, shellSigma, hdeterminantScale, hshellSigma,
      hshellSigmaSq, hcoreTA1⟩ :=
    target.exists_pos_eventually_measureReal_initializationPostKickCoreAndTA1GoodEvent_lower
      K M N₀ Dnet hrankExponent hD hshellExponent B A W H step sourceRadius curveRadius
      hB hA hW hH hsourceRadius
  refine ⟨determinantScale, shellSigma, hdeterminantScale, hshellSigma,
    hshellSigmaSq, ?_⟩
  filter_upwards [hcoreTA1, hfieldTail] with n hcoreTA1 hfieldTail
  dsimp only at hcoreTA1 hfieldTail ⊢
  let r := logarithmicHiddenRank rankExponent n
  let d := analyticCurveNetTaylorDegree (K + M + N₀ + Dnet + 2) n
  let L := analyticCurveNetPolynomialGridParameter (K + M + 2) n
  let N := n - 1
  let scoreRadius := logarithmicTailTolerance n (D + 4)
  let q := logarithmicTailTolerance n shellExponent
  let residualFloor := initializationResidualFloorSharedQuantile shellSigma q
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let core := target.initializationPostKickAnalyticCurveNetCoreGoodEvent
    n r d L N B A W H (curveRadius n) step 1 scoreRadius residualFloor sourceRadius
  let ta1 := initializationPostKickTA1InputGoodEvent rankExponent D target n
  let good := core ∩ ta1
  let fieldTail := initializationPostFirstKickOutputInitialAmplitudeFieldTailEvent
    target n r (etaKick n) (3 / 4)
  let sharpEntry := initializationPostKickSharpEntryEnergyGoodEvent
    target n r B A W H (etaKick n)
  let goodFailure := fullEntryGaussianFailureBudget n r B A W H +
    postKickAnalyticCurveNetFailureBudget n r d L N 1 +
      9 * logarithmicTailTolerance n D +
      (fullEntryGaussianFailureBudget n r B A W H + 2 * q) +
      (1 / 3 : ℝ) / sourceRadius ^ 2 + 16 * logarithmicTailTolerance n D
  have hgood : 1 - goodFailure ≤ μ.real good := by
    simpa only [goodFailure, μ, good, core, ta1, r, d, L, N, scoreRadius,
      q, residualFloor, logarithmicTailTolerance] using hcoreTA1
  have hfield : μ.real fieldTail ≤ fieldFailure n := by
    simpa only [μ, fieldTail, r] using hfieldTail
  have hfullEntry : good ⊆ fullEntryEvent n r B A W H := by
    intro z hz
    change z ∈ core ∧ z ∈ ta1 at hz
    have hcoreEvent := hz.1
    change z ∈ initializationPostKickAnalyticCurveNetChordGoodEvent
        target n r d L N B A W H (curveRadius n) step 1 scoreRadius ∧ _ at hcoreEvent
    have hchord := hcoreEvent.1
    change z ∈ initializationPostKickAnalyticCurveNetGoodEvent
        n r d L N B A W H (curveRadius n) step 1 ∧ _ at hchord
    exact (mem_initializationPostKickAnalyticCurveNetGoodEvent hchord.1).1
  have hcombined := measureReal_inter_sharpEntry_lower_of_subset_fullEntry
    good (fullEntryEvent n r B A W H) fieldTail hgood hfullEntry hfield
  simpa only [goodFailure, μ, good, sharpEntry, core, ta1, fieldTail, r, d, L,
    N, scoreRadius, q, residualFloor, logarithmicTailTolerance,
    initializationPostKickSharpEntryEnergyGoodEvent] using hcombined

end RealTrigPolynomial

end

end MMNNTrain
