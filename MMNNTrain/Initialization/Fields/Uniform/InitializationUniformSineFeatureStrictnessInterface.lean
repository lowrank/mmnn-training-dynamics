import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureCompactSupport
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
The final compact-functional step in the Gaussian-series strictness route.

The preceding files reduce strictness to vanishing of every power of one
separating sine-feature coordinate.  This module records the short final
argument: on a source measure positive on nonempty relative opens, those
moments force the continuous density itself to vanish.  Establishing this
open-positive property for the transported normalized source measure, and
deriving the moment hypotheses from the Gaussian series, remain separate
model-specific tasks.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- Under full relative support of the compact source law, a continuous
density whose sine-coordinate moments all vanish is identically zero. -/
theorem uniformSineFeatureCompactDensity_eq_zero_of_coordinate_powers
    [Measure.IsOpenPosMeasure uniformSineFeatureCompactMeasure]
    (h : C(Set.Icc (-1 : ℝ) 1, ℝ))
    (hpow : ∀ m : ℕ,
      uniformSineFeatureCompactFunctional h
        (uniformSineFeatureBoxCoordinateUnitInterval ^ m) = 0) :
    h = 0 := by
  let _ : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
    rw [normalizedIntervalMeasure_univ]
    norm_num⟩
  let _ : IsFiniteMeasure uniformSineFeatureCompactMeasure := by
    dsimp only [uniformSineFeatureCompactMeasure]
    infer_instance
  have hfunctional : uniformSineFeatureCompactFunctional h h = 0 :=
    uniformSineFeatureCompactFunctional_apply_eq_zero_of_coordinate_powers h h hpow
  have hsquare_zero : ∫ x, h x * h x ∂uniformSineFeatureCompactMeasure = 0 := by
    simpa only [uniformSineFeatureCompactFunctional_apply] using hfunctional
  by_contra hne
  obtain ⟨x, hx⟩ : ∃ x, h x ≠ 0 := by
    by_contra hzero
    push_neg at hzero
    apply hne
    ext y
    exact hzero y
  have hsquare_integrable :
      Integrable (fun y ↦ h y * h y) uniformSineFeatureCompactMeasure := by
    exact (BoundedContinuousFunction.mkOfCompact (h * h)).integrable
      uniformSineFeatureCompactMeasure
  have hsquare_pos : 0 < ∫ y, h y * h y ∂uniformSineFeatureCompactMeasure := by
    apply integral_pos_of_integrable_nonneg_nonzero
      (h.continuous.mul h.continuous) hsquare_integrable
    · intro y
      exact mul_self_nonneg (h y)
    · exact mul_self_ne_zero.mpr hx
  exact (ne_of_gt hsquare_pos) hsquare_zero

/-- The compact normalized source measure satisfies the relative full-support
condition required by the preceding strictness interface. -/
theorem uniformSineFeatureCompactDensity_eq_zero_of_coordinate_powers_unconditional
    (h : C(Set.Icc (-1 : ℝ) 1, ℝ))
    (hpow : ∀ m : ℕ,
      uniformSineFeatureCompactFunctional h
        (uniformSineFeatureBoxCoordinateUnitInterval ^ m) = 0) :
    h = 0 := by
  let _ : Measure.IsOpenPosMeasure uniformSineFeatureCompactMeasure :=
    isOpenPosMeasure_uniformSineFeatureCompactMeasure
  exact uniformSineFeatureCompactDensity_eq_zero_of_coordinate_powers h hpow

end

end MMNNTrain
