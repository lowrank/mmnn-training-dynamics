import MMNNTrain.Initialization.SourceOutput.InitializationSourceL2Multiplication
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureGenericStrictQuadratic

/-!
Continuous compact source densities as injective `L²` multipliers.

This connects the continuous point/chord sections used by the analytic
argument to the `L∞` multiplication operator in the limiting composition.
The only remaining section-specific input is that the zero set is null.
-/

namespace MMNNTrain

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- The clamped extension of a continuous compact density belongs to source
`L∞`. -/
theorem uniformSineFeatureCompactDensityExtension_memLpTop
    (h : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    MemLp (uniformSineFeatureCompactDensityExtension h) ∞
      normalizedIntervalMeasure := by
  refine memLp_top_of_bound
    (continuous_uniformSineFeatureCompactDensityExtension h).aestronglyMeasurable ‖h‖ ?_
  exact Filter.Eventually.of_forall fun x ↦ by
    simpa only [Real.norm_eq_abs] using
      abs_uniformSineFeatureCompactDensityExtension_le_norm h x

/-- A continuous compact density, represented in normalized source `L∞`. -/
def uniformSineFeatureCompactDensityLInf
    (h : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    Lp ℝ ∞ normalizedIntervalMeasure :=
  (uniformSineFeatureCompactDensityExtension_memLpTop h).toLp
    (uniformSineFeatureCompactDensityExtension h)

/-- The `L∞` representative agrees almost everywhere with the clamped
continuous extension. -/
theorem uniformSineFeatureCompactDensityLInf_coeFn_ae
    (h : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    uniformSineFeatureCompactDensityLInf h =ᵐ[normalizedIntervalMeasure]
      uniformSineFeatureCompactDensityExtension h :=
  (uniformSineFeatureCompactDensityExtension_memLpTop h).coeFn_toLp

/-- The `L∞` norm of the compact-density representative is controlled by the
uniform norm of the original continuous section. -/
theorem norm_uniformSineFeatureCompactDensityLInf_le
    (h : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    ‖uniformSineFeatureCompactDensityLInf h‖ ≤ ‖h‖ := by
  rw [uniformSineFeatureCompactDensityLInf, Lp.norm_toLp, eLpNorm_exponent_top]
  have hess : eLpNormEssSup (uniformSineFeatureCompactDensityExtension h)
      normalizedIntervalMeasure ≤ ENNReal.ofReal ‖h‖ :=
    eLpNormEssSup_le_of_ae_bound <| Filter.Eventually.of_forall fun x ↦ by
      simpa only [Real.norm_eq_abs] using
        abs_uniformSineFeatureCompactDensityExtension_le_norm h x
  calc
    ENNReal.toReal
        (eLpNormEssSup (uniformSineFeatureCompactDensityExtension h)
          normalizedIntervalMeasure) ≤ ENNReal.toReal (ENNReal.ofReal ‖h‖) :=
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hess
    _ = ‖h‖ := ENNReal.toReal_ofReal (norm_nonneg h)

/-- A continuous compact density whose zero set is null induces an injective
multiplication operator on normalized source `L²`. -/
theorem sourceL2Multiplication_compactDensity_injective_of_ae_ne_zero
    (h : C(Set.Icc (-1 : ℝ) 1, ℝ))
    (hne : ∀ᵐ x ∂normalizedIntervalMeasure,
      uniformSineFeatureCompactDensityExtension h x ≠ 0) :
    Function.Injective
      (sourceL2Multiplication (uniformSineFeatureCompactDensityLInf h)) := by
  apply sourceL2Multiplication_injective_of_ae_ne_zero
  filter_upwards [uniformSineFeatureCompactDensityLInf_coeFn_ae h, hne] with x hx hne'
  simpa only [hx] using hne'

end

end MMNNTrain
