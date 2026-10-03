import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorKernelAdaptedPointChartMargin
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorConditionalCosineKernelAdaptedDomination
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorConditionalReferenceCosineSmallBall

/-!
# The literal point-kernel section in the conditional coefficient-energy tail

The point-chart reference-cosine margin can be fed into the existing
amplitude-weighted coefficient-energy argument.  The resulting event concerns
the actual coefficients `a k * ∫ residual * pointSection * cosine_k`; the
reference-cosine map is used only in the Markov/small-ball reduction, not as a
replacement for the weighted score Gram.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- On a fixed non-amplitude fibre and at one point, the adapted reference-cosine
margin gives a lower-tail bound for the literal amplitude-weighted frozen
point-kernel coefficient energy.  The bias, residual-envelope, and fifth
small-ball costs are displayed separately. -/
theorem measure_frozenPointKernelConditionalCoefficientEnergy_le_of_adaptedPointMargin
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (target : RealTrigPolynomial) (x : ℝ)
    {covarianceRadius biasCap envelopeRadius q sigma u : ℝ}
    (hcovarianceRadius : 0 < covarianceRadius) (hbiasCap : 0 ≤ biasCap)
    (hbias : |outerWeightMatrixEnvironmentOutputBias n r
      (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))| ≤ biasCap)
    (henvelopeRadius : 0 < envelopeRadius) (hu : 0 ≤ u) (hsigma : 0 < sigma)
    (hbudget : q + covarianceRadius *
      ((biasCap + target.coefficientSum) * 2 + envelopeRadius) ^ 2 ≤ u ^ 2 / 3)
    (hmargin : sigma ≤ LinearMap.singularValues
      (initializationFrozenHiddenTaylorPointKernelAdaptedAnalysisMap n r M e x) 4) :
    ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (initializationStandardizedOutputAmplitudeEuclideanVector n r))
      {xi | frozenHiddenTaylorConditionalCoefficientEnergy n r M e
        (physicalInitialAmplitudeOfEuclidean xi) target.eval
          (uniformSineFeatureCompactDensityExtension
            (nonAmplitudeEnvironmentPointKernelCompactSection n r x e)) ≤ q} ≤
      ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / covarianceRadius ^ 2) +
        ENNReal.ofReal (((1 / 3 : ℝ) * 2 ^ 2) / envelopeRadius ^ 2) +
        (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5 := by
  let v : ℝ → ℝ := uniformSineFeatureCompactDensityExtension
    (nonAmplitudeEnvironmentPointKernelCompactSection n r x e)
  let hv : Continuous v := continuous_uniformSineFeatureCompactDensityExtension
    (nonAmplitudeEnvironmentPointKernelCompactSection n r x e)
  let tests := frozenHiddenTaylorConditionalReferenceCosineRowCombinationTests
    (n := n) (r := r) (M := M) e
    (frozenHiddenTaylorConditionalCosineKernelAdaptedRowMatrix
      (n := n) (r := r) (M := M) e trigonometricFiveTests)
  have hdomination : frozenHiddenTaylorConditionalReferenceCosineFiniteTestDomination
      (n := n) (r := r) (M := M) e tests := by
    simpa only [tests] using
      frozenHiddenTaylorConditionalCosineKernelAdaptedFiveTests_domination hn e
  have hsingular : sigma ≤ LinearMap.singularValues
      ((Real.sqrt (1 / 3 : ℝ) •
        (RealTrigPolynomial.sourceInitialAmplitudeOutputFiniteTestPostcompose tests).comp
          (frozenHiddenTaylorConditionalResidualSectionAmplitudeLinearMap
            n r M e v hv)).toLinearMap) 4 := by
    have h := hmargin
    change sigma ≤ LinearMap.singularValues
      (frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMap
        (n := n) (r := r) (M := M) e v hv trigonometricFiveTests) 4 at h
    rw [frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMap_eq_exact] at h
    exact h
  have hsection : ∀ s ∈ Set.Icc (-1 : ℝ) 1, |v s| ≤ 2 := by
    intro s hs
    exact (abs_uniformSineFeatureCompactDensityExtension_le_norm
      (nonAmplitudeEnvironmentPointKernelCompactSection n r x e) s).trans
        (norm_nonAmplitudeEnvironmentPointKernelCompactSection_le_two hn e x)
  letI : FiniteDimensional ℝ
      (frozenHiddenTaylorCosineFeatureSpan n r M
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
        (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e))) :=
    finiteDimensional_frozenHiddenTaylorCosineFeatureSpan n r M
      (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
      (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e))
  simpa only [v, hv, mul_one, one_pow] using
    (measure_frozenConditionalEnergy_le_of_markov_finiteTests_zeroBounds
      hn e target.eval v target.continuous_eval hv tests hdomination
      hcovarianceRadius hbiasCap target.coefficientSum_nonneg (by norm_num : 0 ≤ (2 : ℝ))
      hbias
      (fun s _ ↦ by
        simpa only [Real.norm_eq_abs, RealTrigPolynomial.coefficientSum] using
          target.norm_eval_le_coefficient_sum s)
      hsection henvelopeRadius hu hsigma hbudget hsingular)

end

end MMNNTrain
