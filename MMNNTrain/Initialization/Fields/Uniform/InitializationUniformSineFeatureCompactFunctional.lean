import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureMomentDensity
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.Topology.ContinuousMap.Compact

/-!
The concrete compact-source functional for the sine-feature moment argument.

The Stone--Weierstrass module is intentionally formulated for an arbitrary
continuous linear functional.  This file supplies the source integral that
will be used by the limiting Gaussian-chord form: a continuous density on the
training interval acts by integration against the literal normalized source
measure.  The remaining Gaussian-series calculation must still prove its
tensor-power hypotheses; no strict kernel conclusion is asserted here.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The normalized source measure, viewed on the compact subtype of the
training interval. -/
def uniformSineFeatureCompactMeasure : Measure (Set.Icc (-1 : ℝ) 1) :=
  Measure.comap Subtype.val normalizedIntervalMeasure

/-- Integration against a continuous signed source density is a continuous
linear functional on continuous functions on the compact training interval. -/
def uniformSineFeatureCompactFunctional (h : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    C(Set.Icc (-1 : ℝ) 1, ℝ) →L[ℝ] ℝ := by
  let μ : Measure (Set.Icc (-1 : ℝ) 1) := uniformSineFeatureCompactMeasure
  let _ : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
    rw [normalizedIntervalMeasure_univ]
    norm_num⟩
  let _ : IsFiniteMeasure μ := by
    dsimp only [μ, uniformSineFeatureCompactMeasure]
    infer_instance
  have hintegrable (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
      Integrable (fun x ↦ h x * f x) μ := by
    exact (BoundedContinuousFunction.mkOfCompact (h * f)).integrable μ
  refine LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ x, h x * f x ∂μ
      map_add' := fun f g ↦ by
        rw [show (fun x ↦ h x * (f + g) x) =
          fun x ↦ h x * f x + h x * g x by
            funext x
            simp only [ContinuousMap.add_apply, mul_add]]
        exact integral_add (hintegrable f) (hintegrable g)
      map_smul' := fun c f ↦ by
        rw [show (fun x ↦ h x * (c • f) x) = fun x ↦ c * (h x * f x) by
          funext x
          simp only [ContinuousMap.smul_apply, smul_eq_mul]
          ring]
        simpa only [RingHom.id_apply, smul_eq_mul] using
          integral_const_mul c (fun x ↦ h x * f x) }
    (μ.real Set.univ * ‖h‖) fun f ↦ by
      calc
        ‖∫ x, h x * f x ∂μ‖ ≤
            μ.real Set.univ * ‖BoundedContinuousFunction.mkOfCompact (h * f)‖ :=
          (BoundedContinuousFunction.mkOfCompact (h * f)).norm_integral_le_mul_norm μ
        _ ≤ μ.real Set.univ * (‖h‖ * ‖f‖) := by
          gcongr
          exact norm_mul_le h f
        _ = (μ.real Set.univ * ‖h‖) * ‖f‖ := by ring

/-- The compact functional is literally the normalized source integral after
passing to the interval subtype. -/
theorem uniformSineFeatureCompactFunctional_apply
    (h f : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    uniformSineFeatureCompactFunctional h f =
      ∫ x, h x * f x ∂uniformSineFeatureCompactMeasure := by
  rfl

/-- Tensor-power annihilation for the literal compact source integral
annihilates every continuous source test.  This is the exact interface used
by the later exponential-inner-product expansion. -/
theorem uniformSineFeatureCompactFunctional_apply_eq_zero_of_coordinate_powers
    (h f : C(Set.Icc (-1 : ℝ) 1, ℝ))
    (hpow : ∀ m : ℕ,
      uniformSineFeatureCompactFunctional h
        (uniformSineFeatureBoxCoordinateUnitInterval ^ m) = 0) :
    uniformSineFeatureCompactFunctional h f = 0 := by
  exact ContinuousLinearMap.apply_eq_zero_of_apply_pow_eq_zero_uniformSineFeatureBoxCoordinate
    (uniformSineFeatureCompactFunctional h) hpow f

end

end MMNNTrain
