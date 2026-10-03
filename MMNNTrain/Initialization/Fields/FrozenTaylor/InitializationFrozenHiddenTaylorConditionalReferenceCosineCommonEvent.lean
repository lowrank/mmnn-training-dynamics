import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorConditionalReferenceCosineSmallBall
import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationNonAmplitudeFrequencySupport

/-!
The common-environment wrapper for the reference-cosine Markov small ball.

It collects the literal finite-row contraction, fifth singular margin, and
ordinary bias/section envelopes on one measurable environment event.  No
selection or probability estimate for that event is asserted here.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- On one measurable environment event, row-combination tests and the
deterministic offset envelope give the compactified common-energy tail. -/
theorem
    measure_compactifiedChordConditionalCoefficientEnergy_le_of_rowCombination_zeroBounds_on
    {m n r M : ℕ} (hn : n ≠ 0) (target : RealTrigPolynomial) (x y : ℝ)
    (E : Set (NonAmplitudeEnvironment n r)) (hE : MeasurableSet E)
    (P : NonAmplitudeEnvironment n r → Matrix (Fin m) (Fin n) ℝ)
    {covarianceRadius biasCap targetCap sectionCap envelopeRadius q sigma u : ℝ}
    (hcovarianceRadius : 0 < covarianceRadius) (hbiasCap : 0 ≤ biasCap)
    (htargetCap : 0 ≤ targetCap) (hsectionCap : 0 ≤ sectionCap)
    (hrowContraction : ∀ e ∈ E, ∀ a : Fin n → ℝ,
      ∑ i, (∑ k, P e i k * a k) ^ 2 ≤ ∑ k, a k ^ 2)
    (hbias : ∀ e ∈ E, |outerWeightMatrixEnvironmentOutputBias n r
      (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))| ≤ biasCap)
    (htarget : ∀ s ∈ Set.Icc (-1 : ℝ) 1, |target.eval s| ≤ targetCap)
    (hsection : ∀ e ∈ E, ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      |nonAmplitudeEnvironmentCompactifiedChordSection n r x y e s| ≤ sectionCap)
    (henvelopeRadius : 0 < envelopeRadius) (hu : 0 ≤ u) (hsigma : 0 < sigma)
    (hbudget : q + covarianceRadius *
      ((biasCap + targetCap) * sectionCap + envelopeRadius) ^ 2 ≤ u ^ 2 / 3)
    (hsingular : ∀ e ∈ E, sigma ≤ LinearMap.singularValues
      ((Real.sqrt (1 / 3 : ℝ) •
        (RealTrigPolynomial.sourceInitialAmplitudeOutputFiniteTestPostcompose
          (frozenHiddenTaylorConditionalReferenceCosineRowCombinationTests
            (n := n) (r := r) (M := M) e (P e))).comp
          (frozenHiddenTaylorConditionalResidualSectionAmplitudeLinearMap n r M e
            (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
            (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e))).toLinearMap)
        4) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | compactifiedChordConditionalCoefficientEnergy n r M target x y
        (nonAmplitudeEnvironmentTuple n r z)
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤ q} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r) Eᶜ +
        (ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / covarianceRadius ^ 2) +
          ENNReal.ofReal (((1 / 3 : ℝ) * sectionCap ^ 2) / envelopeRadius ^ 2) +
          (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5) := by
  apply measure_compactifiedChordConditionalCoefficientEnergy_le_of_on target n r M x y E hE
  intro e he
  let v : ℝ → ℝ := nonAmplitudeEnvironmentCompactifiedChordSection n r x y e
  have hv : Continuous v := by
    simpa only [v] using continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e
  let : FiniteDimensional ℝ
      (frozenHiddenTaylorCosineFeatureSpan n r M
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
        (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e))) :=
    finiteDimensional_frozenHiddenTaylorCosineFeatureSpan n r M
      (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
      (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e))
  exact measure_frozenConditionalEnergy_le_of_markov_finiteTests_zeroBounds
    hn e target.eval v target.continuous_eval hv
    (frozenHiddenTaylorConditionalReferenceCosineRowCombinationTests
      (n := n) (r := r) (M := M) e (P e))
    (frozenHiddenTaylorConditionalReferenceCosineFiniteTestDomination_of_rowContraction
      e (P e) (hrowContraction e he))
    hcovarianceRadius hbiasCap htargetCap hsectionCap (hbias e he) htarget
    (by simpa only [v] using hsection e he) henvelopeRadius hu hsigma hbudget
    (by simpa only [v] using hsingular e he)

/-- On a frequency-supported event, the compactified section has unit cap and
a trigonometric target has the canonical coefficient-sum target cap. -/
theorem
    measure_compactifiedChordConditionalCoefficientEnergy_le_of_rowCombination_frequencyUnit_on
    {m n r M : ℕ} (hn : n ≠ 0) (target : RealTrigPolynomial) (x y : ℝ)
    (E : Set (NonAmplitudeEnvironment n r)) (hE : MeasurableSet E)
    (hfrequency : ∀ e ∈ E, e ∈ nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r)
    (P : NonAmplitudeEnvironment n r → Matrix (Fin m) (Fin n) ℝ)
    {covarianceRadius biasCap envelopeRadius q sigma u : ℝ}
    (hcovarianceRadius : 0 < covarianceRadius) (hbiasCap : 0 ≤ biasCap)
    (hrowContraction : ∀ e ∈ E, ∀ a : Fin n → ℝ,
      ∑ i, (∑ k, P e i k * a k) ^ 2 ≤ ∑ k, a k ^ 2)
    (hbias : ∀ e ∈ E, |outerWeightMatrixEnvironmentOutputBias n r
      (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))| ≤ biasCap)
    (henvelopeRadius : 0 < envelopeRadius) (hu : 0 ≤ u) (hsigma : 0 < sigma)
    (hbudget : q + covarianceRadius *
      (biasCap + target.coefficientSum + envelopeRadius) ^ 2 ≤ u ^ 2 / 3)
    (hsingular : ∀ e ∈ E, sigma ≤ LinearMap.singularValues
      ((Real.sqrt (1 / 3 : ℝ) •
        (RealTrigPolynomial.sourceInitialAmplitudeOutputFiniteTestPostcompose
          (frozenHiddenTaylorConditionalReferenceCosineRowCombinationTests
            (n := n) (r := r) (M := M) e (P e))).comp
          (frozenHiddenTaylorConditionalResidualSectionAmplitudeLinearMap n r M e
            (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
            (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e))).toLinearMap)
        4) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | compactifiedChordConditionalCoefficientEnergy n r M target x y
        (nonAmplitudeEnvironmentTuple n r z)
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤ q} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r) Eᶜ +
        (ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / covarianceRadius ^ 2) +
          ENNReal.ofReal ((1 / 3 : ℝ) / envelopeRadius ^ 2) +
          (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5) := by
  simpa only [mul_one, one_pow] using
    measure_compactifiedChordConditionalCoefficientEnergy_le_of_rowCombination_zeroBounds_on
      hn target x y E hE P hcovarianceRadius hbiasCap target.coefficientSum_nonneg (by norm_num)
      hrowContraction hbias
      (fun s _ ↦ by
        simpa only [Real.norm_eq_abs, RealTrigPolynomial.coefficientSum] using
          target.norm_eval_le_coefficient_sum s)
      (fun e he s _ ↦
        abs_nonAmplitudeEnvironmentCompactifiedChordSection_le_one_of_mem
          hn e (hfrequency e he) x y s)
      henvelopeRadius hu hsigma (by simpa only [mul_one] using hbudget) hsingular

/-- The full normalized cosine family removes the row-selection condition from
the common-event wrapper.  Only its fifth singular margin remains analytic. -/
theorem
    measure_compactifiedChordConditionalCoefficientEnergy_le_of_allCosine_frequencyUnit_on
    {n r M : ℕ} (hn : n ≠ 0) (target : RealTrigPolynomial) (x y : ℝ)
    (E : Set (NonAmplitudeEnvironment n r)) (hE : MeasurableSet E)
    (hfrequency : ∀ e ∈ E, e ∈ nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r)
    {covarianceRadius biasCap envelopeRadius q sigma u : ℝ}
    (hcovarianceRadius : 0 < covarianceRadius) (hbiasCap : 0 ≤ biasCap)
    (hbias : ∀ e ∈ E, |outerWeightMatrixEnvironmentOutputBias n r
      (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))| ≤ biasCap)
    (henvelopeRadius : 0 < envelopeRadius) (hu : 0 ≤ u) (hsigma : 0 < sigma)
    (hbudget : q + covarianceRadius *
      (biasCap + target.coefficientSum + envelopeRadius) ^ 2 ≤ u ^ 2 / 3)
    (hsingular : ∀ e ∈ E, sigma ≤ LinearMap.singularValues
      ((Real.sqrt (1 / 3 : ℝ) •
        (RealTrigPolynomial.sourceInitialAmplitudeOutputFiniteTestPostcompose
          (frozenHiddenTaylorConditionalReferenceCosineAllTests
            (n := n) (r := r) (M := M) e)).comp
          (frozenHiddenTaylorConditionalResidualSectionAmplitudeLinearMap n r M e
            (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
            (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e))).toLinearMap)
        4) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | compactifiedChordConditionalCoefficientEnergy n r M target x y
        (nonAmplitudeEnvironmentTuple n r z)
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤ q} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r) Eᶜ +
        (ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / covarianceRadius ^ 2) +
          ENNReal.ofReal ((1 / 3 : ℝ) / envelopeRadius ^ 2) +
          (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5) := by
  exact measure_compactifiedChordConditionalCoefficientEnergy_le_of_rowCombination_frequencyUnit_on
    hn target x y E hE hfrequency (fun _ ↦ 1) hcovarianceRadius hbiasCap
    (fun _ _ a ↦ frozenHiddenTaylorConditionalReferenceCosine_identity_rowContraction a)
    hbias henvelopeRadius hu hsigma hbudget (by
      intro e he
      simpa only [frozenHiddenTaylorConditionalReferenceCosineAllTests] using hsingular e he)

end

end MMNNTrain
