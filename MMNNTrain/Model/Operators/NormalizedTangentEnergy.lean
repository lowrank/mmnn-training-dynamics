import MMNNTrain.Model.Operators.TangentEnergyFubini

/-!
The width-normalized tangent kernel and its exact population energy.

The manuscript's tangent operator is `n⁻¹ J J*`, whereas `tangentKernel`
is the unnormalized finite Gram kernel `J J*`.  This file records the
normalization algebraically, so later target-space coercivity statements can
be phrased at the manuscript scale without changing the concrete gradient.
No spectral lower bound is asserted here.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The manuscript-scale tangent kernel `n⁻¹ J J*`.  At zero width this is
defined using the standard real inverse; width-positive results below state
the required nonzero-width hypothesis explicitly. -/
def normalizedTangentKernel {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) (x y : ℝ) : ℝ :=
  (1 / (n : ℝ)) * tangentKernel fixed parameters x y

/-- The product-space residual--kernel integrand at the normalized tangent
scale. -/
def residualNormalizedTangentKernelIntegrand {n r : ℕ}
    (fixed : FixedParameters n r) (parameters : TrainableParameters n r)
    (target : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  residual fixed parameters target p.1 * residual fixed parameters target p.2 *
    normalizedTangentKernel fixed parameters p.1 p.2

/-- The concrete normalized tangent energy of a residual. -/
def normalizedTangentKernelEnergy {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) (target : ℝ → ℝ) : ℝ :=
  ∫ p, residualNormalizedTangentKernelIntegrand fixed parameters target p
    ∂(normalizedIntervalMeasure.prod normalizedIntervalMeasure)

/-- The normalized integrand is exactly `n⁻¹` times the existing concrete
unnormalized integrand. -/
theorem residualNormalizedTangentKernelIntegrand_eq_width_inv_mul
    {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) (target : ℝ → ℝ) (p : ℝ × ℝ) :
    residualNormalizedTangentKernelIntegrand fixed parameters target p =
      (1 / (n : ℝ)) * residualTangentKernelIntegrand fixed parameters target p := by
  unfold residualNormalizedTangentKernelIntegrand normalizedTangentKernel
    residualTangentKernelIntegrand
  ring

/-- Multiplying the normalized kernel by a nonzero width recovers the
concrete finite tangent Gram kernel. -/
theorem width_mul_normalizedTangentKernel_eq_tangentKernel
    {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) (hn : n ≠ 0) (x y : ℝ) :
    (n : ℝ) * normalizedTangentKernel fixed parameters x y =
      tangentKernel fixed parameters x y := by
  unfold normalizedTangentKernel
  have hnReal : (n : ℝ) ≠ 0 := by
    exact_mod_cast hn
  field_simp [hnReal]

/-- The normalized product tangent energy is `n⁻¹` times the squared norm of
the concrete population gradient. -/
theorem normalizedTangentKernelEnergy_eq_width_inv_mul_trainableNormSq
    {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) {target : ℝ → ℝ}
    (htarget : Continuous target) :
    normalizedTangentKernelEnergy fixed parameters target =
      (1 / (n : ℝ)) * trainableNormSq (populationGradient fixed parameters target) := by
  unfold normalizedTangentKernelEnergy
  rw [show residualNormalizedTangentKernelIntegrand fixed parameters target =
      fun p => (1 / (n : ℝ)) * residualTangentKernelIntegrand fixed parameters target p by
        funext p
        exact residualNormalizedTangentKernelIntegrand_eq_width_inv_mul
          fixed parameters target p,
    integral_const_mul,
    ← trainableNormSq_populationGradient_eq_product_tangentKernel_energy
      fixed parameters htarget]

/-- At nonzero width, the squared norm of the concrete population gradient
is width times the manuscript-scale normalized tangent energy. -/
theorem trainableNormSq_populationGradient_eq_width_mul_normalizedTangentKernelEnergy
    {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) {target : ℝ → ℝ}
    (htarget : Continuous target) (hn : n ≠ 0) :
    trainableNormSq (populationGradient fixed parameters target) =
      (n : ℝ) * normalizedTangentKernelEnergy fixed parameters target := by
  rw [normalizedTangentKernelEnergy_eq_width_inv_mul_trainableNormSq
    fixed parameters htarget]
  have hnReal : (n : ℝ) ≠ 0 := by
    exact_mod_cast hn
  field_simp [hnReal]

end

end MMNNTrain
