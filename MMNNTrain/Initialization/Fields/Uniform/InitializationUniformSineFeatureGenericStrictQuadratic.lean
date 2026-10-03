import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureCompactMomentTransport
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureGenericQuadraticNonnegative

/-!
# Generic strictness of the limiting sine-feature exponential form

The existing tensor-series and Stone--Weierstrass arguments already contain
all ingredients needed for a density-independent strictness statement.  This
module packages them for an arbitrary nonzero continuous density on the
compact source interval.  Clamping extends the density to the real line; the
normalized source law only sees the original compact values.
-/

namespace MMNNTrain

open Filter MeasureTheory Set

noncomputable section

private theorem sourceInterval_nonempty : (-1 : ℝ) ≤ 1 := by norm_num

/-- The clamped real-line extension of a continuous compact-source density. -/
def uniformSineFeatureCompactDensityExtension
    (h : C(Set.Icc (-1 : ℝ) 1, ℝ)) (x : ℝ) : ℝ :=
  Set.IccExtend sourceInterval_nonempty h x

/-- The clamped compact-density extension is continuous. -/
theorem continuous_uniformSineFeatureCompactDensityExtension
    (h : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    Continuous (uniformSineFeatureCompactDensityExtension h) := by
  exact h.continuous.Icc_extend'

/-- Clamping preserves the uniform bound of the original compact density. -/
theorem abs_uniformSineFeatureCompactDensityExtension_le_norm
    (h : C(Set.Icc (-1 : ℝ) 1, ℝ)) (x : ℝ) :
    |uniformSineFeatureCompactDensityExtension h x| ≤ ‖h‖ := by
  change ‖h (Set.projIcc (-1 : ℝ) 1 sourceInterval_nonempty x)‖ ≤ ‖h‖
  exact h.norm_coe_le_norm _

/-- On the source interval, the clamped extension is the original density. -/
@[simp]
theorem uniformSineFeatureCompactDensityExtension_of_mem
    (h : C(Set.Icc (-1 : ℝ) 1, ℝ)) (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    uniformSineFeatureCompactDensityExtension h x = h ⟨x, hx⟩ := by
  exact Set.IccExtend_of_mem sourceInterval_nonempty h hx

private theorem ae_mem_uniformSineFeatureSourceInterval :
    ∀ᵐ x ∂normalizedIntervalMeasure, x ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [normalizedIntervalMeasure]
  exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) (1 / 2 : ENNReal)

/-- Compact moments are the corresponding global moments of the clamped
extension under the interval-supported source law. -/
theorem uniformSineFeatureCompactFunctional_extension_coordinate_pow_eq_integral
    (h : C(Set.Icc (-1 : ℝ) 1, ℝ)) (m : ℕ) :
    uniformSineFeatureCompactFunctional h
        (uniformSineFeatureBoxCoordinateUnitInterval ^ m) =
      ∫ x, uniformSineFeatureCompactDensityExtension h x *
        uniformSineFeatureBoxCoordinate x ^ m ∂normalizedIntervalMeasure := by
  rw [uniformSineFeatureCompactFunctional_apply]
  change (∫ x : Set.Icc (-1 : ℝ) 1,
    h x * uniformSineFeatureBoxCoordinate x ^ m ∂uniformSineFeatureCompactMeasure) = _
  calc
    (∫ x : Set.Icc (-1 : ℝ) 1,
        h x * uniformSineFeatureBoxCoordinate x ^ m ∂uniformSineFeatureCompactMeasure) =
        ∫ x in Set.Icc (-1 : ℝ) 1,
          uniformSineFeatureCompactDensityExtension h x *
            uniformSineFeatureBoxCoordinate x ^ m ∂normalizedIntervalMeasure := by
          rw [show (fun x : Set.Icc (-1 : ℝ) 1 ↦
              h x * uniformSineFeatureBoxCoordinate x ^ m) =
              fun x : Set.Icc (-1 : ℝ) 1 ↦
                uniformSineFeatureCompactDensityExtension h (x : ℝ) *
                  uniformSineFeatureBoxCoordinate (x : ℝ) ^ m by
            funext x
            rw [uniformSineFeatureCompactDensityExtension_of_mem h x x.property]]
          exact integral_subtype_comap (μ := normalizedIntervalMeasure)
            measurableSet_Icc
            (fun x : ℝ ↦ uniformSineFeatureCompactDensityExtension h x *
              uniformSineFeatureBoxCoordinate x ^ m)
    _ = ∫ x, uniformSineFeatureCompactDensityExtension h x *
          uniformSineFeatureBoxCoordinate x ^ m ∂normalizedIntervalMeasure := by
          rw [Measure.restrict_eq_self_of_ae_mem ae_mem_uniformSineFeatureSourceInterval]

/-- Vanishing of the exponential quadratic form forces every continuous
compact-source density to vanish. -/
theorem uniformSineFeatureCompactDensity_eq_zero_of_expQuadratic_eq_zero
    (h : C(Set.Icc (-1 : ℝ) 1, ℝ))
    (hzero : ∫ p : ℝ × ℝ,
      Real.exp (uniformSineFeatureInner p.1 p.2 / 9) *
        uniformSineFeatureCompactDensityExtension h p.1 *
          uniformSineFeatureCompactDensityExtension h p.2
      ∂(normalizedIntervalMeasure.prod normalizedIntervalMeasure) = 0) :
    h = 0 := by
  apply uniformSineFeatureCompactDensity_eq_zero_of_coordinate_powers_unconditional
  intro m
  rw [uniformSineFeatureCompactFunctional_extension_coordinate_pow_eq_integral]
  exact integral_mul_uniformSineFeatureBoxCoordinate_pow_eq_zero_of_expQuadratic_eq_zero
    (uniformSineFeatureCompactDensityExtension h)
    (continuous_uniformSineFeatureCompactDensityExtension h).measurable
    (norm_nonneg h)
    (abs_uniformSineFeatureCompactDensityExtension_le_norm h) hzero m

/-- The exponential quadratic form of a nonzero continuous compact-source
density is strictly positive. -/
theorem integral_exp_uniformSineFeatureInner_mul_compactDensityExtension_pos
    (h : C(Set.Icc (-1 : ℝ) 1, ℝ)) (hne : h ≠ 0) :
    0 < ∫ p : ℝ × ℝ,
      Real.exp (uniformSineFeatureInner p.1 p.2 / 9) *
        uniformSineFeatureCompactDensityExtension h p.1 *
          uniformSineFeatureCompactDensityExtension h p.2
      ∂(normalizedIntervalMeasure.prod normalizedIntervalMeasure) := by
  have hnonneg : 0 ≤ uniformSineFeatureExponentialQuadratic
      (uniformSineFeatureCompactDensityExtension h) :=
    uniformSineFeatureExponentialQuadratic_nonneg
      (uniformSineFeatureCompactDensityExtension h)
      (continuous_uniformSineFeatureCompactDensityExtension h).measurable
      (norm_nonneg h)
      (abs_uniformSineFeatureCompactDensityExtension_le_norm h)
  apply lt_of_le_of_ne hnonneg
  intro hzero
  apply hne
  apply uniformSineFeatureCompactDensity_eq_zero_of_expQuadratic_eq_zero h
  simpa only [uniformSineFeatureExponentialQuadratic] using hzero.symm

end

end MMNNTrain
