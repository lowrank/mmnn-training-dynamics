import MMNNTrain.InitializationPostKickAnalyticCurveNetCoreGoodEvent
import MMNNTrain.InitializationReferenceCosineKernelAdaptedCommonEnergyFiniteNetTail
import MMNNTrain.InitializationTrigonometricFiveFiniteMargin

/-!
# Concrete probability ledger for the analytic-net core event

This module eliminates the abstract score and shell failure variables from
the core-event ledger.  The score charge is the existing kernel-adapted
finite-net small-ball charge, while the residual charge is the existing
trigonometric-five singular-margin tail.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

namespace RealTrigPolynomial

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

end RealTrigPolynomial

end

end MMNNTrain
