import MMNNTrain.Model.Initialization.InitializationNormalizedCosineSinc
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureHilbertIdentity
import MMNNTrain.Scaffold.Analysis.Analytic.RealSincAnalytic
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Closed form and analyticity of the uniform sine-feature inner product

The two uniform initialization coordinates can be integrated successively.  The phase average
reduces the sine product to two cosine modes, whose normalized interval transforms are sinc.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

private theorem integrable_cos_mul_normalizedIntervalMeasure (t : ℝ) :
    Integrable (fun w : ℝ ↦ Real.cos (w * t)) normalizedIntervalMeasure := by
  refine Integrable.of_bound
    (by fun_prop : Measurable (fun w : ℝ ↦ Real.cos (w * t))).aestronglyMeasurable 1 ?_
  filter_upwards with w
  simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one (w * t)

/-- Exact sinc formula for the inner product of two uniform sine features. -/
theorem uniformSineFeatureInner_eq_sinc (x z : ℝ) :
    uniformSineFeatureInner x z =
      (1 / 2 : ℝ) * Real.sinc (x - z) -
        (Real.sin 2 / 4) * Real.sinc (x + z) := by
  let ν : Measure ℝ := normalizedIntervalMeasure
  let F : ℝ × ℝ → ℝ := fun p ↦
    Real.sin (p.1 * x + p.2) * Real.sin (p.1 * z + p.2)
  have hF : Integrable F (ν.prod ν) := by
    refine Integrable.of_bound (by fun_prop : Measurable F).aestronglyMeasurable 1 ?_
    filter_upwards with p
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_one₀ (Real.abs_sin_le_one _) (abs_nonneg _) (Real.abs_sin_le_one _)
  have hminus : Integrable (fun w : ℝ ↦ Real.cos (w * (x - z))) ν := by
    simpa only [ν] using integrable_cos_mul_normalizedIntervalMeasure (x - z)
  have hplus : Integrable (fun w : ℝ ↦ Real.cos (w * (x + z))) ν := by
    simpa only [ν] using integrable_cos_mul_normalizedIntervalMeasure (x + z)
  calc
    uniformSineFeatureInner x z = ∫ p, F p ∂ν.prod ν := by
      unfold uniformSineFeatureInner
      exact (measurePreserving_finTwoArrow ν).integral_comp' F
    _ = ∫ w, ∫ b, F (w, b) ∂ν ∂ν := integral_prod F hF
    _ = ∫ w, (1 / 2 : ℝ) * Real.cos (w * (x - z)) -
        (Real.sin 2 / 4) * Real.cos (w * (x + z)) ∂ν := by
      apply integral_congr_ae
      filter_upwards with w
      change (∫ b, Real.sin (w * x + b) * Real.sin (w * z + b)
        ∂normalizedIntervalMeasure) = _
      rw [integral_sin_add_mul_sin_add_normalizedIntervalMeasure]
      congr 1 <;> ring_nf
    _ = (1 / 2 : ℝ) * (∫ w, Real.cos (w * (x - z)) ∂ν) -
        (Real.sin 2 / 4) * (∫ w, Real.cos (w * (x + z)) ∂ν) := by
      rw [integral_sub (hminus.const_mul _) (hplus.const_mul _),
        integral_const_mul, integral_const_mul]
    _ = (1 / 2 : ℝ) * Real.sinc (x - z) -
        (Real.sin 2 / 4) * Real.sinc (x + z) := by
      rw [integral_cos_mul_normalizedIntervalMeasure,
        integral_cos_mul_normalizedIntervalMeasure]

/-- For fixed first argument, the uniform sine-feature inner product is analytic everywhere in
its second argument. -/
@[fun_prop]
theorem analyticAt_uniformSineFeatureInner_right (x z : ℝ) :
    AnalyticAt ℝ (fun y : ℝ ↦ uniformSineFeatureInner x y) z := by
  rw [show (fun y : ℝ ↦ uniformSineFeatureInner x y) =
      fun y ↦ (1 / 2 : ℝ) * Real.sinc (x - y) -
        (Real.sin 2 / 4) * Real.sinc (x + y) by
    funext y
    exact uniformSineFeatureInner_eq_sinc x y]
  fun_prop

/-- For fixed first argument, the uniform sine-feature inner product is globally real analytic. -/
@[fun_prop]
theorem analyticOnNhd_uniformSineFeatureInner_right (x : ℝ) :
    AnalyticOnNhd ℝ (fun z : ℝ ↦ uniformSineFeatureInner x z) univ :=
  fun z _ ↦ analyticAt_uniformSineFeatureInner_right x z

end

end MMNNTrain
