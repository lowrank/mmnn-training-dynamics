import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureLimitSectionNonzero
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
Nontriviality of the diagonal limiting divided-difference section.

The diagonal chord feature is the derivative, in its training-point argument,
of the limiting sine feature.  Dominated differentiation identifies its
derivative in the source variable at the diagonal with a strictly positive
square integral.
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

/-- The diagonal limiting divided-difference section based at `x`. -/
def uniformSineFeatureLimitDiagonalChordSection (x z : ℝ) : ℝ :=
  ∫ u : Fin 2 → ℝ,
    u 0 * Real.cos (u 0 * x + u 1) * Real.sin (u 0 * z + u 1)
    ∂uniformTwoCoordinateMeasure

private theorem ae_uniformTwoCoordinate_frequency_mem_unitInterval :
    ∀ᵐ u ∂uniformTwoCoordinateMeasure, u 0 ∈ Set.Icc (-1 : ℝ) 1 := by
  have hsource :
      ∀ᵐ w ∂normalizedIntervalMeasure, w ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [normalizedIntervalMeasure]
    exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) (1 / 2 : ENNReal)
  exact Measure.tendsto_eval_ae_ae.eventually hsource

/-- Differentiating the diagonal chord section in its source argument gives
the expected cosine-square integral at the base point. -/
theorem hasDerivAt_uniformSineFeatureLimitDiagonalChordSection (x : ℝ) :
    HasDerivAt (uniformSineFeatureLimitDiagonalChordSection x)
      (∫ u : Fin 2 → ℝ, (u 0) ^ 2 * Real.cos (u 0 * x + u 1) ^ 2
        ∂uniformTwoCoordinateMeasure) x := by
  let F : ℝ → (Fin 2 → ℝ) → ℝ := fun z u ↦
    u 0 * Real.cos (u 0 * x + u 1) * Real.sin (u 0 * z + u 1)
  let F' : ℝ → (Fin 2 → ℝ) → ℝ := fun z u ↦
    u 0 * Real.cos (u 0 * x + u 1) * (u 0 * Real.cos (u 0 * z + u 1))
  have hF_meas : ∀ᶠ z in nhds x, AEStronglyMeasurable (F z) uniformTwoCoordinateMeasure :=
    Filter.Eventually.of_forall fun z ↦ by
      exact (by fun_prop : Continuous (F z)).aestronglyMeasurable
  have hF_int : Integrable (F x) uniformTwoCoordinateMeasure := by
    refine Integrable.of_bound (by fun_prop : Continuous (F x)).aestronglyMeasurable 1 ?_
    filter_upwards [ae_uniformTwoCoordinate_frequency_mem_unitInterval] with u hu
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hw : |u 0| ≤ 1 := abs_le.mpr hu
    exact mul_le_one₀ (mul_le_one₀ hw (abs_nonneg _) (Real.abs_cos_le_one _))
      (abs_nonneg _) (Real.abs_sin_le_one _)
  have hF'_meas : AEStronglyMeasurable (F' x) uniformTwoCoordinateMeasure :=
    (by fun_prop : Continuous (F' x)).aestronglyMeasurable
  have hbound : ∀ᵐ u ∂uniformTwoCoordinateMeasure, ∀ z ∈ (Set.univ : Set ℝ),
      ‖F' z u‖ ≤ 1 := by
    filter_upwards [ae_uniformTwoCoordinate_frequency_mem_unitInterval] with u hu
    intro z _
    dsimp only [F']
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
    have hw : |u 0| ≤ 1 := abs_le.mpr hu
    have hleft : |u 0| * |Real.cos (u 0 * x + u 1)| ≤ 1 :=
      mul_le_one₀ hw (abs_nonneg _) (Real.abs_cos_le_one _)
    have hright : |u 0| * |Real.cos (u 0 * z + u 1)| ≤ 1 :=
      mul_le_one₀ hw (abs_nonneg _) (Real.abs_cos_le_one _)
    exact mul_le_one₀ hleft (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hright
  have hbound_int : Integrable (fun _ : Fin 2 → ℝ ↦ (1 : ℝ))
      uniformTwoCoordinateMeasure := integrable_const 1
  have hdiff : ∀ᵐ u ∂uniformTwoCoordinateMeasure, ∀ z ∈ (Set.univ : Set ℝ),
      HasDerivAt (F · u) (F' z u) z :=
    Filter.Eventually.of_forall fun u z _ ↦ by
      dsimp only [F, F']
      exact ((((hasDerivAt_id z).const_mul (u 0)).add_const (u 1)).sin.const_mul
        (u 0 * Real.cos (u 0 * x + u 1))).congr_deriv (by
          simp only [id_eq, mul_one]
          ring)
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le (x₀ := x)
    (s := Set.univ) (F := F) (bound := fun _ ↦ (1 : ℝ)) (by simp) hF_meas hF_int
      hF'_meas hbound hbound_int hdiff
  have hintegral :
      (∫ u : Fin 2 → ℝ, (u 0) ^ 2 * Real.cos (u 0 * x + u 1) ^ 2
        ∂uniformTwoCoordinateMeasure) = ∫ u, F' x u ∂uniformTwoCoordinateMeasure := by
    apply integral_congr_ae
    filter_upwards with u
    dsimp only [F']
    ring
  rw [hintegral]
  change HasDerivAt (fun z ↦ ∫ u, F z u ∂uniformTwoCoordinateMeasure)
    (∫ u, F' x u ∂uniformTwoCoordinateMeasure) x
  exact hderiv.2

/-- The derivative integral of the diagonal chord section is strictly
positive at every source point. -/
theorem uniformSineFeatureLimitDiagonalChordSection_derivative_pos
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    0 < ∫ u : Fin 2 → ℝ, (u 0) ^ 2 * Real.cos (u 0 * x + u 1) ^ 2
      ∂uniformTwoCoordinateMeasure := by
  let G : (Fin 2 → ℝ) → ℝ := fun u ↦
    (u 0) ^ 2 * Real.cos (u 0 * x + u 1) ^ 2
  let u₀ : Fin 2 → ℝ := fun q ↦ if q = 0 then 1 / 2 else -x / 2
  have hGcont : Continuous G := by
    dsimp only [G]
    fun_prop
  have hGint : Integrable G uniformTwoCoordinateMeasure := by
    refine Integrable.of_bound hGcont.aestronglyMeasurable 1 ?_
    filter_upwards [ae_uniformTwoCoordinate_frequency_mem_unitInterval] with u hu
    dsimp only [G]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    have hw : |u 0| ≤ 1 := abs_le.mpr hu
    have hwsq : (u 0) ^ 2 ≤ 1 := by
      simpa only [sq_abs, one_pow] using
        (sq_le_sq₀ (abs_nonneg (u 0)) (by norm_num)).mpr hw
    have hc := Real.abs_cos_le_one (u 0 * x + u 1)
    have hcsq : Real.cos (u 0 * x + u 1) ^ 2 ≤ 1 := by
      simpa only [sq_abs, one_pow] using
        (sq_le_sq₀ (abs_nonneg (Real.cos (u 0 * x + u 1))) (by norm_num)).mpr hc
    exact mul_le_one₀ hwsq (sq_nonneg _) hcsq
  have hu₀ : u₀ ∈ uniformTwoCoordinateMeasure.support := by
    apply mem_support_pi_of_mem_support
    intro q
    apply mem_support_normalizedIntervalMeasure
    fin_cases q
    · norm_num [u₀]
    · simp [u₀]
      constructor <;> linarith [hx.1, hx.2]
  have hGu₀ : G u₀ ≠ 0 := by
    change (1 / 2 : ℝ) ^ 2 * Real.cos ((1 / 2 : ℝ) * x + -x / 2) ^ 2 ≠ 0
    rw [show (1 / 2 : ℝ) * x + -x / 2 = 0 by ring]
    norm_num
  have hsupport : 0 < uniformTwoCoordinateMeasure (Function.support G) := by
    rw [Measure.support_eq_forall_isOpen] at hu₀
    exact hu₀ (Function.support G) (by simpa only [Function.mem_support] using hGu₀)
      hGcont.isOpen_support
  have hpositive : 0 < ∫ u, G u ∂uniformTwoCoordinateMeasure :=
    (integral_pos_iff_support_of_nonneg (fun u ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
      hGint).mpr hsupport
  simpa only [G] using hpositive

/-- The limiting diagonal divided-difference section is not the zero
function. -/
theorem uniformSineFeatureLimitDiagonalChordSection_ne_zero
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    uniformSineFeatureLimitDiagonalChordSection x ≠ 0 := by
  intro hzero
  have hderivZero :
      HasDerivAt (uniformSineFeatureLimitDiagonalChordSection x) 0 x := by
    rw [hzero]
    exact hasDerivAt_const x 0
  have hderiv := hasDerivAt_uniformSineFeatureLimitDiagonalChordSection x
  have heq := hderiv.unique hderivZero
  exact (uniformSineFeatureLimitDiagonalChordSection_derivative_pos hx).ne' heq

end

end MMNNTrain
