import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureSeriesControl
import Mathlib.MeasureTheory.Integral.Pi

/-!
Finite tensorization of the uniform sine-feature inner product.

The strictness argument needs the `m`-th exponential-series coefficient as a
square of an `m`-fold feature moment.  This module establishes the exact
finite-product identity behind that reduction.  The remaining step is Fubini
with the target density, which turns this identity into a squared moment.
-/

namespace MMNNTrain

open Filter MeasureTheory

noncomputable section

/-- The product of `m` sine features at one source point. -/
def uniformSineFeatureTensorProduct (m : ℕ) (u : Fin m → Fin 2 → ℝ) (x : ℝ) : ℝ :=
  ∏ q, Real.sin (u q 0 * x + u q 1)

/-- Every finite sine tensor is uniformly bounded by one. -/
theorem abs_uniformSineFeatureTensorProduct_le_one
    (m : ℕ) (u : Fin m → Fin 2 → ℝ) (x : ℝ) :
    |uniformSineFeatureTensorProduct m u x| ≤ 1 := by
  unfold uniformSineFeatureTensorProduct
  rw [Finset.abs_prod]
  exact Finset.prod_le_one (fun _ _ ↦ abs_nonneg _) (fun q _ ↦ Real.abs_sin_le_one _)

/-- Finite sine tensors vary continuously jointly in their feature tuple and source point. -/
theorem continuous_uniformSineFeatureTensorProduct (m : ℕ) :
    Continuous (fun p : (Fin m → Fin 2 → ℝ) × ℝ ↦
      uniformSineFeatureTensorProduct m p.1 p.2) := by
  unfold uniformSineFeatureTensorProduct
  apply continuous_finsetProd
  intro q _
  fun_prop

/-- An inner-product power is the product-measure integral of its two
corresponding finite sine tensors. -/
theorem uniformSineFeatureInner_pow_eq_integral_tensorProduct (m : ℕ) (x y : ℝ) :
    uniformSineFeatureInner x y ^ m =
      ∫ u : Fin m → Fin 2 → ℝ,
        uniformSineFeatureTensorProduct m u x * uniformSineFeatureTensorProduct m u y
      ∂Measure.pi (fun _ : Fin m ↦
        Measure.pi (fun _ : Fin 2 ↦ normalizedIntervalMeasure)) := by
  unfold uniformSineFeatureInner
  calc
    (∫ u : Fin 2 → ℝ,
      Real.sin (u 0 * x + u 1) * Real.sin (u 0 * y + u 1)
      ∂Measure.pi (fun _ : Fin 2 ↦ normalizedIntervalMeasure)) ^ m =
        ∫ u : Fin m → Fin 2 → ℝ,
          ∏ q, Real.sin (u q 0 * x + u q 1) * Real.sin (u q 0 * y + u q 1)
        ∂Measure.pi (fun _ : Fin m ↦
          Measure.pi (fun _ : Fin 2 ↦ normalizedIntervalMeasure)) := by
            simpa only [Fintype.card_fin] using
              (MeasureTheory.integral_fintype_prod_eq_pow (ι := Fin m)
                (μ := Measure.pi (fun _ : Fin 2 ↦ normalizedIntervalMeasure))
                (fun u ↦ Real.sin (u 0 * x + u 1) * Real.sin (u 0 * y + u 1))).symm
    _ = ∫ u : Fin m → Fin 2 → ℝ,
          uniformSineFeatureTensorProduct m u x * uniformSineFeatureTensorProduct m u y
        ∂Measure.pi (fun _ : Fin m ↦
          Measure.pi (fun _ : Fin 2 ↦ normalizedIntervalMeasure)) := by
            apply integral_congr_ae
            filter_upwards with u
            simp only [uniformSineFeatureTensorProduct, Finset.prod_mul_distrib]

end

end MMNNTrain
