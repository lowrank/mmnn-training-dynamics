import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureTensorMoment

/-!
Generic nonnegativity of the limiting sine-feature Gaussian quadratic form.

The tensor expansion already identifies the form with a convergent sum of
nonnegative squared tensor moments.  This module exposes that conclusion for
an arbitrary bounded measurable source density, independently of any fixed
finite family of test functions.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The radial-free limiting Gaussian quadratic form of a source density. -/
def uniformSineFeatureExponentialQuadratic (h : ℝ → ℝ) : ℝ :=
  ∫ p : ℝ × ℝ,
    Real.exp (uniformSineFeatureInner p.1 p.2 / 9) * h p.1 * h p.2
    ∂(normalizedIntervalMeasure.prod normalizedIntervalMeasure)

/-- Every bounded measurable source density has nonnegative limiting
Gaussian quadratic form. -/
theorem uniformSineFeatureExponentialQuadratic_nonneg
    (h : ℝ → ℝ) {B : ℝ} (hh : Measurable h) (hB : 0 ≤ B)
    (hbound : ∀ x, |h x| ≤ B) :
    0 ≤ uniformSineFeatureExponentialQuadratic h := by
  let c : ℕ → ℝ := fun m ↦ ∫ p : ℝ × ℝ,
    uniformSineFeatureExponentialTerm m p.1 p.2 * h p.1 * h p.2
    ∂(normalizedIntervalMeasure.prod normalizedIntervalMeasure)
  have hsum : HasSum c (uniformSineFeatureExponentialQuadratic h) := by
    simpa only [c, uniformSineFeatureExponentialQuadratic] using
      hasSum_integral_uniformSineFeatureExponentialTerm_mul h hh hB hbound
  rw [← hsum.tsum_eq]
  exact tsum_nonneg fun m ↦
    integral_uniformSineFeatureExponentialTerm_mul_nonneg h m hh hB hbound

end

end MMNNTrain
