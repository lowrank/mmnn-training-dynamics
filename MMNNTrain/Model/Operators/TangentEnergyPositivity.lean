import MMNNTrain.Model.Operators.TangentEnergyFubini

/-!
Positivity consequences of the concrete product-measure tangent energy.
These retain the exact MMNN kernel rather than replacing it by an abstract
positive operator.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The product-measure tangent-kernel quadratic energy of any continuous
residual is nonnegative. -/
theorem residualTangentKernel_product_integral_nonneg {n r : ℕ}
    (fixed : FixedParameters n r) (parameters : TrainableParameters n r)
    {target : ℝ → ℝ} (htarget : Continuous target) :
    0 ≤ ∫ p, residualTangentKernelIntegrand fixed parameters target p
      ∂(normalizedIntervalMeasure.prod normalizedIntervalMeasure) := by
  rw [← trainableNormSq_populationGradient_eq_product_tangentKernel_energy
    fixed parameters htarget]
  exact trainableNormSq_nonneg _

/-- The tangent kernel is nonnegative on the diagonal because it is the
squared trainable norm of one tangent feature. -/
theorem tangentKernel_self_nonneg {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) (x : ℝ) :
    0 ≤ tangentKernel fixed parameters x x := by
  change 0 ≤ trainableNormSq (networkTangentFeature fixed parameters x)
  exact trainableNormSq_nonneg _

end

end MMNNTrain
