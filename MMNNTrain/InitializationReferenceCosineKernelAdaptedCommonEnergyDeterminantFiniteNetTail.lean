import MMNNTrain.InitializationReferenceCosineKernelAdaptedCommonEnergyFiniteNetTail
import MMNNTrain.InitializationFrozenHiddenTaylorCosineKernelAdaptedCompactifiedGramMeasurability
import MMNNTrain.InitializationFrozenHiddenTaylorCosineKernelAdaptedQuantitativeMargin

/-!
# Determinant-event specialization of the kernel-adapted finite-net tail

At each endpoint-grid node, the abstract measurable environment event is
replaced by the literal compactified adapted-Gram determinant threshold.
Membership in this event and the frequency-unit condition imply the required
fifth singular-value margin.  Only the independent common-energy upper-tail
charge remains an external probabilistic input.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- The finite-net common-energy tail with its environment event specialized
to the literal compactified adapted-Gram determinant threshold. -/
theorem
    measure_compactifiedExactScoreEndpointSmallEvent_le_of_kernelAdaptedDeterminant_grid
    {n r N : ℕ} (B A W H : ℝ) (M : ℕ) (target : RealTrigPolynomial)
    (d : {q : ℝ × ℝ // q ∈ compactifiedChordEndpointGrid N} → ℝ≥0∞)
    (determinantFloor : ℝ)
    {covarianceRadius biasCap envelopeRadius energyFloor energyCeiling sigma
      scoreRadius coefficientRadius : ℝ}
    (hn : 0 < n) (hN : 0 < N)
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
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
    (hdeterminantFloor : 0 < determinantFloor)
    (hfrequency : ∀ p : {q : ℝ × ℝ // q ∈ compactifiedChordEndpointGrid N}, ∀ e ∈
      frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGramCompactifiedDetEvent
        (n := n) (r := r) (M := M) p.1.1 p.1.2 determinantFloor
          trigonometricFiveTests,
      e ∈ nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r)
    (hcovarianceRadius : 0 < covarianceRadius) (hbiasCap : 0 ≤ biasCap)
    (hbias : ∀ p : {q : ℝ × ℝ // q ∈ compactifiedChordEndpointGrid N}, ∀ e ∈
      frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGramCompactifiedDetEvent
        (n := n) (r := r) (M := M) p.1.1 p.1.2 determinantFloor
          trigonometricFiveTests,
      |outerWeightMatrixEnvironmentOutputBias n r
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))| ≤
          biasCap)
    (henvelopeRadius : 0 < envelopeRadius)
    (hcoefficientRadius : 0 ≤ coefficientRadius) (hsigma : 0 < sigma)
    (hsigmaDet : sigma ^ 2 ≤ determinantFloor / 5 ^ 4)
    (hbudget : energyFloor + covarianceRadius *
      (biasCap + target.coefficientSum + envelopeRadius) ^ 2 ≤ coefficientRadius ^ 2 / 3)
    (hupper : ∀ p,
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | energyCeiling <
          initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy n r M
            target.eval (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily
              n r 5 p.1.1 p.1.2)
            (outerWeightMatrixEnvironmentTuple n r z,
              (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
                n r M z).fst)} ≤ d p) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (compactifiedExactScoreEndpointSmallEvent target scoreRadius) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (fullEntryEvent n r B A W H)ᶜ +
        ∑ p, kernelAdaptedCommonEnergyNodeFailureCharge B A W H M target
          (frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGramCompactifiedDetEvent
            (n := n) (r := r) (M := M) p.1.1 p.1.2 determinantFloor
              trigonometricFiveTests)
          covarianceRadius envelopeRadius sigma coefficientRadius
          (kernelAdaptedCommonEnergyFiniteNetRadius (n := n) (r := r)
            N B A W target scoreRadius) (d p) := by
  let E : {q : ℝ × ℝ // q ∈ compactifiedChordEndpointGrid N} →
      Set (NonAmplitudeEnvironment n r) := fun p ↦
    frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGramCompactifiedDetEvent
      (n := n) (r := r) (M := M) p.1.1 p.1.2 determinantFloor
        trigonometricFiveTests
  apply measure_compactifiedExactScoreEndpointSmallEvent_le_of_kernelAdaptedCommonEnergy_grid
    B A W H M target E d hn hN hcenter hB hA hW hH hrank henergyFloor hsigmaSq hT
      hscoreRadius hthreshold
  · intro p
    dsimp only [E]
    exact
      measurableSet_frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGramCompactifiedDetEvent
        p.1.1 p.1.2 determinantFloor trigonometricFiveTests
  · intro p e he
    exact hfrequency p e (by simpa only [E] using he)
  · exact hcovarianceRadius
  · exact hbiasCap
  · intro p e he
    exact hbias p e (by simpa only [E] using he)
  · exact henvelopeRadius
  · exact hcoefficientRadius
  · exact hsigma
  · exact hbudget
  · intro p e he
    have he' : e ∈
        frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGramCompactifiedDetEvent
          (n := n) (r := r) (M := M) p.1.1 p.1.2 determinantFloor
            trigonometricFiveTests := by
      simpa only [E] using he
    have hfreq := hfrequency p e he'
    have hsectionUnit : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
        |nonAmplitudeEnvironmentCompactifiedChordSection n r p.1.1 p.1.2 e s| ≤ 1 := by
      intro s _hs
      exact abs_nonAmplitudeEnvironmentCompactifiedChordSection_le_one_of_mem
        (Nat.ne_of_gt hn) e hfreq p.1.1 p.1.2 s
    apply
      frozenHiddenTaylorConditionalCosineKernelAdaptedFiveAnalysisMap_singularValue_four_lower_of_det
        (Nat.ne_of_gt hn) e
        (nonAmplitudeEnvironmentCompactifiedChordSection n r p.1.1 p.1.2 e)
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r p.1.1 p.1.2 e)
        hsectionUnit hdeterminantFloor
    · exact he'
    · exact hsigma
    · exact hsigmaDet
  · exact hupper

end

end MMNNTrain
