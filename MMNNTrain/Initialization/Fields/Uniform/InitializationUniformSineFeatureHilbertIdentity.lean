import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformFixedBlockGaussianChordReferenceLimit
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineChordSeparation

/-!
The Hilbert-space algebra behind the explicit limiting Gaussian-chord kernel.

The common chord square is expanded into the squared norms and inner product
of the two uniform sine features.  This makes the Gaussian radial
factorization exact before the later tensor-series argument is introduced.
-/

namespace MMNNTrain

open Filter MeasureTheory

noncomputable section

/-- The squared `L²` norm of one sine feature under the two-coordinate
uniform initialization law. -/
def uniformSineFeatureNormSq (x : ℝ) : ℝ :=
  ∫ u : Fin 2 → ℝ, Real.sin (u 0 * x + u 1) ^ 2
    ∂Measure.pi (fun _ : Fin 2 ↦ normalizedIntervalMeasure)

/-- The `L²` inner product of two sine features under the two-coordinate
uniform initialization law. -/
def uniformSineFeatureInner (x y : ℝ) : ℝ :=
  ∫ u : Fin 2 → ℝ,
    Real.sin (u 0 * x + u 1) * Real.sin (u 0 * y + u 1)
    ∂Measure.pi (fun _ : Fin 2 ↦ normalizedIntervalMeasure)

private theorem integrable_uniformSineFeatureNormSq_integrand (x : ℝ) :
    Integrable (fun u : Fin 2 → ℝ ↦ Real.sin (u 0 * x + u 1) ^ 2)
      (Measure.pi (fun _ : Fin 2 ↦ normalizedIntervalMeasure)) := by
  let μ : Measure (Fin 2 → ℝ) := Measure.pi (fun _ : Fin 2 ↦ normalizedIntervalMeasure)
  let _ : IsFiniteMeasure μ := by
    dsimp only [μ]
    infer_instance
  have hmeas : Measurable (fun u : Fin 2 → ℝ ↦ Real.sin (u 0 * x + u 1) ^ 2) := by
    fun_prop
  change Integrable (fun u : Fin 2 → ℝ ↦ Real.sin (u 0 * x + u 1) ^ 2) μ
  refine Integrable.of_bound hmeas.aestronglyMeasurable 1 ?_
  filter_upwards with u
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
  simpa only [one_pow] using
    (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr (Real.abs_sin_le_one _)

private theorem integrable_uniformSineFeatureInner_integrand (x y : ℝ) :
    Integrable (fun u : Fin 2 → ℝ ↦
      Real.sin (u 0 * x + u 1) * Real.sin (u 0 * y + u 1))
      (Measure.pi (fun _ : Fin 2 ↦ normalizedIntervalMeasure)) := by
  let μ : Measure (Fin 2 → ℝ) := Measure.pi (fun _ : Fin 2 ↦ normalizedIntervalMeasure)
  let _ : IsFiniteMeasure μ := by
    dsimp only [μ]
    infer_instance
  have hmeas : Measurable (fun u : Fin 2 → ℝ ↦
      Real.sin (u 0 * x + u 1) * Real.sin (u 0 * y + u 1)) := by
    fun_prop
  change Integrable (fun u : Fin 2 → ℝ ↦
    Real.sin (u 0 * x + u 1) * Real.sin (u 0 * y + u 1)) μ
  refine Integrable.of_bound hmeas.aestronglyMeasurable 1 ?_
  filter_upwards with u
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_one₀ (Real.abs_sin_le_one _) (abs_nonneg _) (Real.abs_sin_le_one _)

/-- The squared sine-chord mean is its exact Hilbert-space polarization
identity. -/
theorem uniformSineChordSqMean_eq_normSq_add_normSq_sub_two_inner (x y : ℝ) :
    uniformSineChordSqMean x y =
      uniformSineFeatureNormSq x + uniformSineFeatureNormSq y -
        2 * uniformSineFeatureInner x y := by
  let μ : Measure (Fin 2 → ℝ) := Measure.pi (fun _ : Fin 2 ↦ normalizedIntervalMeasure)
  let fx : (Fin 2 → ℝ) → ℝ := fun u ↦ Real.sin (u 0 * x + u 1)
  let fy : (Fin 2 → ℝ) → ℝ := fun u ↦ Real.sin (u 0 * y + u 1)
  have hxx : Integrable (fun u ↦ fx u ^ 2) μ := by
    simpa only [μ, fx] using integrable_uniformSineFeatureNormSq_integrand x
  have hyy : Integrable (fun u ↦ fy u ^ 2) μ := by
    simpa only [μ, fy] using integrable_uniformSineFeatureNormSq_integrand y
  have hxy : Integrable (fun u ↦ fx u * fy u) μ := by
    simpa only [μ, fx, fy] using integrable_uniformSineFeatureInner_integrand x y
  calc
    uniformSineChordSqMean x y =
        ∫ u, fx u ^ 2 + fy u ^ 2 - 2 * (fx u * fy u) ∂μ := by
          unfold uniformSineChordSqMean
          apply integral_congr_ae
          filter_upwards with u
          dsimp only [fx, fy]
          ring
    _ = (∫ u, fx u ^ 2 ∂μ) + (∫ u, fy u ^ 2 ∂μ) -
          2 * (∫ u, fx u * fy u ∂μ) := by
            calc
              _ = (∫ u, fx u ^ 2 + fy u ^ 2 ∂μ) -
                    ∫ u, 2 * (fx u * fy u) ∂μ := by
                      simpa only [Pi.add_apply, Pi.mul_apply] using
                        (integral_sub (hxx.add hyy) (hxy.const_mul 2))
              _ = (∫ u, fx u ^ 2 ∂μ) + (∫ u, fy u ^ 2 ∂μ) -
                    2 * (∫ u, fx u * fy u ∂μ) := by
                      rw [integral_add hxx hyy, integral_const_mul]
    _ = uniformSineFeatureNormSq x + uniformSineFeatureNormSq y -
          2 * uniformSineFeatureInner x y := by
            rfl

/-- The positive radial weight associated with one uniform sine feature. -/
def uniformSineFeatureGaussianWeight (x : ℝ) : ℝ :=
  Real.exp (-uniformSineFeatureNormSq x / 18)

/-- The limiting Gaussian-chord kernel factors into two positive radial
weights and the exponential inner-product series argument. -/
theorem diagonalGaussianChordReferenceLimitKernel_eq_radial_inner (x y : ℝ) :
    diagonalGaussianChordReferenceLimitKernel x y =
      uniformSineFeatureGaussianWeight x * uniformSineFeatureGaussianWeight y *
        Real.exp (uniformSineFeatureInner x y / 9) / 2 := by
  unfold diagonalGaussianChordReferenceLimitKernel uniformSineFeatureGaussianWeight
  rw [uniformSineChordSqMean_eq_normSq_add_normSq_sub_two_inner]
  have hexponent :
      -(uniformSineFeatureNormSq x + uniformSineFeatureNormSq y -
        2 * uniformSineFeatureInner x y) / 18 =
        -uniformSineFeatureNormSq x / 18 +
          (-uniformSineFeatureNormSq y / 18 + uniformSineFeatureInner x y / 9) := by
    ring
  rw [hexponent, Real.exp_add, Real.exp_add]
  ring

/-- The radial weights in the limiting-kernel factorization are strictly
positive. -/
theorem uniformSineFeatureGaussianWeight_pos (x : ℝ) :
    0 < uniformSineFeatureGaussianWeight x := Real.exp_pos _

end

end MMNNTrain
