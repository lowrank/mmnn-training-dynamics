import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureLimitDiagonalSectionNonzero
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureInnerSinc
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Analyticity of the limiting diagonal chord section

The diagonal section is the derivative, in the first training-point argument, of the uniform
sine-feature inner product.  Its sinc formula then makes analyticity in the source variable
immediate from analyticity of the derivative of sinc.
-/

namespace MMNNTrain

open Filter MeasureTheory Set

noncomputable section

private abbrev uniformTwoCoordinateMeasure : Measure (Fin 2 → ℝ) :=
  Measure.pi (fun _ : Fin 2 ↦ normalizedIntervalMeasure)

private instance : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
  rw [normalizedIntervalMeasure_univ]
  norm_num⟩

private instance : IsProbabilityMeasure normalizedIntervalMeasure := ⟨by
  rw [normalizedIntervalMeasure_univ]⟩

private theorem ae_uniformTwoCoordinate_frequency_mem_unitInterval :
    ∀ᵐ u ∂uniformTwoCoordinateMeasure, u 0 ∈ Set.Icc (-1 : ℝ) 1 := by
  have hsource :
      ∀ᵐ w ∂normalizedIntervalMeasure, w ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [normalizedIntervalMeasure]
    exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) (1 / 2 : ENNReal)
  exact Measure.tendsto_eval_ae_ae.eventually hsource

/-- The diagonal section is the first-argument derivative of the uniform sine-feature inner
product. -/
theorem hasDerivAt_uniformSineFeatureInner_left (x z : ℝ) :
    HasDerivAt (fun y : ℝ ↦ uniformSineFeatureInner y z)
      (uniformSineFeatureLimitDiagonalChordSection x z) x := by
  let F : ℝ → (Fin 2 → ℝ) → ℝ := fun y u ↦
    Real.sin (u 0 * y + u 1) * Real.sin (u 0 * z + u 1)
  let F' : ℝ → (Fin 2 → ℝ) → ℝ := fun y u ↦
    u 0 * Real.cos (u 0 * y + u 1) * Real.sin (u 0 * z + u 1)
  have hF_meas : ∀ᶠ y in nhds x, AEStronglyMeasurable (F y) uniformTwoCoordinateMeasure :=
    Filter.Eventually.of_forall fun y ↦ (by fun_prop : Continuous (F y)).aestronglyMeasurable
  have hF_int : Integrable (F x) uniformTwoCoordinateMeasure := by
    refine Integrable.of_bound (by fun_prop : Continuous (F x)).aestronglyMeasurable 1 ?_
    filter_upwards with u
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_one₀ (Real.abs_sin_le_one _) (abs_nonneg _) (Real.abs_sin_le_one _)
  have hF'_meas : AEStronglyMeasurable (F' x) uniformTwoCoordinateMeasure :=
    (by fun_prop : Continuous (F' x)).aestronglyMeasurable
  have hbound : ∀ᵐ u ∂uniformTwoCoordinateMeasure, ∀ y ∈ (Set.univ : Set ℝ),
      ‖F' y u‖ ≤ 1 := by
    filter_upwards [ae_uniformTwoCoordinate_frequency_mem_unitInterval] with u hu
    intro y _
    dsimp only [F']
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hw : |u 0| ≤ 1 := abs_le.mpr hu
    exact mul_le_one₀ (mul_le_one₀ hw (abs_nonneg _) (Real.abs_cos_le_one _))
      (abs_nonneg _) (Real.abs_sin_le_one _)
  have hdiff : ∀ᵐ u ∂uniformTwoCoordinateMeasure, ∀ y ∈ (Set.univ : Set ℝ),
      HasDerivAt (F · u) (F' y u) y :=
    Filter.Eventually.of_forall fun u y _ ↦ by
      dsimp only [F, F']
      exact (((((hasDerivAt_id y).const_mul (u 0)).add_const (u 1)).sin.mul_const
        (Real.sin (u 0 * z + u 1))).congr_deriv (by simp only [id_eq]; ring))
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (x₀ := x)
    (s := Set.univ) (F := F) (bound := fun _ ↦ (1 : ℝ)) (by simp) hF_meas hF_int
      hF'_meas hbound (integrable_const 1) hdiff).2
  change HasDerivAt (fun y : ℝ ↦ uniformSineFeatureInner y z)
    (uniformSineFeatureLimitDiagonalChordSection x z) x
  simpa only [uniformSineFeatureInner, uniformSineFeatureLimitDiagonalChordSection] using hderiv

/-- Explicit derivative-of-sinc formula for the diagonal limiting chord section. -/
theorem uniformSineFeatureLimitDiagonalChordSection_eq_deriv_sinc (x z : ℝ) :
    uniformSineFeatureLimitDiagonalChordSection x z =
      (1 / 2 : ℝ) * deriv Real.sinc (x - z) -
        (Real.sin 2 / 4) * deriv Real.sinc (x + z) := by
  have hsection := (hasDerivAt_uniformSineFeatureInner_left x z).deriv
  rw [show (fun y : ℝ ↦ uniformSineFeatureInner y z) = fun y ↦
      (1 / 2 : ℝ) * Real.sinc (y - z) -
        (Real.sin 2 / 4) * Real.sinc (y + z) by
    funext y
    exact uniformSineFeatureInner_eq_sinc y z] at hsection
  have hminus : DifferentiableAt ℝ (fun y : ℝ ↦ Real.sinc (y - z)) x := by
    fun_prop
  have hplus : DifferentiableAt ℝ (fun y : ℝ ↦ Real.sinc (y + z)) x := by
    fun_prop
  calc
    uniformSineFeatureLimitDiagonalChordSection x z =
        deriv (fun y : ℝ ↦ (1 / 2 : ℝ) * Real.sinc (y - z) -
          (Real.sin 2 / 4) * Real.sinc (y + z)) x := hsection.symm
    _ = (1 / 2 : ℝ) * deriv Real.sinc (x - z) -
        (Real.sin 2 / 4) * deriv Real.sinc (x + z) := by
      change deriv ((fun y : ℝ ↦ (1 / 2 : ℝ) * Real.sinc (y - z)) -
        (fun y : ℝ ↦ (Real.sin 2 / 4) * Real.sinc (y + z))) x = _
      rw [deriv_sub (hminus.const_mul _) (hplus.const_mul _),
        deriv_const_mul _ hminus, deriv_const_mul _ hplus,
        deriv_comp_sub_const, deriv_comp_add_const]

/-- For each base point, the limiting diagonal chord section is globally real analytic in its
source variable. -/
@[fun_prop]
theorem analyticOnNhd_uniformSineFeatureLimitDiagonalChordSection (x : ℝ) :
    AnalyticOnNhd ℝ (uniformSineFeatureLimitDiagonalChordSection x) univ := by
  rw [show uniformSineFeatureLimitDiagonalChordSection x = fun z : ℝ ↦
      (1 / 2 : ℝ) * deriv Real.sinc (x - z) -
        (Real.sin 2 / 4) * deriv Real.sinc (x + z) by
    funext z
    exact uniformSineFeatureLimitDiagonalChordSection_eq_deriv_sinc x z]
  have hsincDeriv : AnalyticOnNhd ℝ (deriv Real.sinc) (Set.univ : Set ℝ) :=
    Real.analyticOnNhd_sinc.deriv
  intro z _
  fun_prop

end

end MMNNTrain
