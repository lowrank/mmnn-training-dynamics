import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureTensorCoordinate
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureStrictnessInterface

/-!
Transport of global sine-coordinate moments to the compact functional.

The normalized source law is supported on the training interval.  This file
uses that support exactly, so the global bounded-density tensor argument can
feed the compact Stone--Weierstrass strictness endpoint without an additional
support or extension hypothesis.
-/

namespace MMNNTrain

open Filter MeasureTheory Set

noncomputable section

private theorem ae_mem_uniformSineFeatureTrainingInterval :
    ∀ᵐ x ∂normalizedIntervalMeasure, x ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [normalizedIntervalMeasure]
  exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) (1 / 2 : ENNReal)

/-- The compact functional applied to a coordinate power is exactly the
global normalized source moment of the corresponding radial target density. -/
theorem uniformSineFeatureCompactFunctional_targetDensity_coordinate_pow_eq_integral
    (target : RealTrigPolynomial) (a : Fin 2 → ℝ) (m : ℕ) :
    uniformSineFeatureCompactFunctional (uniformSineFeatureCompactTargetDensity target a)
      (uniformSineFeatureBoxCoordinateUnitInterval ^ m) =
      ∫ x, uniformSineFeatureTargetDensity target a x *
        uniformSineFeatureBoxCoordinate x ^ m ∂normalizedIntervalMeasure := by
  rw [uniformSineFeatureCompactFunctional_apply]
  change (∫ x : Set.Icc (-1 : ℝ) 1,
    uniformSineFeatureTargetDensity target a x *
      uniformSineFeatureBoxCoordinate x ^ m ∂uniformSineFeatureCompactMeasure) = _
  calc
    (∫ x : Set.Icc (-1 : ℝ) 1,
      uniformSineFeatureTargetDensity target a x *
        uniformSineFeatureBoxCoordinate x ^ m ∂uniformSineFeatureCompactMeasure) =
        ∫ x in Set.Icc (-1 : ℝ) 1,
          uniformSineFeatureTargetDensity target a x *
            uniformSineFeatureBoxCoordinate x ^ m ∂normalizedIntervalMeasure := by
              exact integral_subtype_comap (μ := normalizedIntervalMeasure)
                measurableSet_Icc
                (fun x : ℝ ↦ uniformSineFeatureTargetDensity target a x *
                  uniformSineFeatureBoxCoordinate x ^ m)
    _ = ∫ x, uniformSineFeatureTargetDensity target a x *
          uniformSineFeatureBoxCoordinate x ^ m ∂normalizedIntervalMeasure := by
          rw [Measure.restrict_eq_self_of_ae_mem ae_mem_uniformSineFeatureTrainingInterval]

/-- A zero exponential-inner-product quadratic form gives all compact
coordinate-power moments of the literal radial target density. -/
theorem uniformSineFeatureCompactFunctional_targetDensity_coordinate_pow_eq_zero_of_expQuadratic
    (target : RealTrigPolynomial) (a : Fin 2 → ℝ)
    (hzero : ∫ p : ℝ × ℝ,
      Real.exp (uniformSineFeatureInner p.1 p.2 / 9) *
          uniformSineFeatureTargetDensity target a p.1 *
            uniformSineFeatureTargetDensity target a p.2
      ∂(normalizedIntervalMeasure.prod normalizedIntervalMeasure) = 0)
    (m : ℕ) :
    uniformSineFeatureCompactFunctional (uniformSineFeatureCompactTargetDensity target a)
      (uniformSineFeatureBoxCoordinateUnitInterval ^ m) = 0 := by
  rw [uniformSineFeatureCompactFunctional_targetDensity_coordinate_pow_eq_integral]
  exact integral_mul_uniformSineFeatureBoxCoordinate_pow_eq_zero_of_expQuadratic_eq_zero
    (uniformSineFeatureTargetDensity target a)
    (continuous_uniformSineFeatureTargetDensity target a).measurable
    (uniformSineFeatureTargetDensityBound_nonneg target a)
    (abs_uniformSineFeatureTargetDensity_le_bound target a) hzero m

/-- The compact radial target density must vanish if its global
exponential-inner-product quadratic form is zero. -/
theorem uniformSineFeatureCompactTargetDensity_eq_zero_of_expQuadratic_eq_zero
    (target : RealTrigPolynomial) (a : Fin 2 → ℝ)
    (hzero : ∫ p : ℝ × ℝ,
      Real.exp (uniformSineFeatureInner p.1 p.2 / 9) *
          uniformSineFeatureTargetDensity target a p.1 *
            uniformSineFeatureTargetDensity target a p.2
      ∂(normalizedIntervalMeasure.prod normalizedIntervalMeasure) = 0) :
    uniformSineFeatureCompactTargetDensity target a = 0 := by
  apply uniformSineFeatureCompactDensity_eq_zero_of_coordinate_powers_unconditional
  intro m
  exact uniformSineFeatureCompactFunctional_targetDensity_coordinate_pow_eq_zero_of_expQuadratic
    target a hzero m

end

end MMNNTrain
