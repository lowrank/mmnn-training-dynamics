import MMNNTrain.Model.Operators.TangentEnergyPositivity

/-!
The exact bridge from a lower bound on the realized MMNN tangent energy to
the Polyak--Lojasiewicz field required by the descent certificate.  This does
not assert that lower bound; the target-parametrix and stopped-shell analysis
must still supply it.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The squared norm of the concrete population gradient is nonnegative. -/
theorem trainableNormSq_populationGradient_nonneg {n r : ℕ}
    (fixed : FixedParameters n r) (parameters : TrainableParameters n r)
    (target : ℝ → ℝ) :
    0 ≤ trainableNormSq (populationGradient fixed parameters target) :=
  trainableNormSq_nonneg _

/-- A lower bound on the exact product-measure tangent energy is precisely a
PL lower bound for the concrete population gradient. -/
theorem populationGradient_pl_of_product_tangentKernel_energy_lower
    {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) {target : ℝ → ℝ}
    (htarget : Continuous target) (nmu : ℝ)
    (hlower : nmu * populationLoss fixed parameters target ≤
      ∫ p, residualTangentKernelIntegrand fixed parameters target p
        ∂(normalizedIntervalMeasure.prod normalizedIntervalMeasure)) :
    nmu * populationLoss fixed parameters target ≤
      trainableNormSq (populationGradient fixed parameters target) := by
  rw [trainableNormSq_populationGradient_eq_product_tangentKernel_energy
    fixed parameters htarget]
  exact hlower

/-- The iterated-integral formulation of the same exact tangent-energy lower
bound also supplies the concrete population-gradient PL inequality. -/
theorem populationGradient_pl_of_iterated_tangentKernel_energy_lower
    {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) {target : ℝ → ℝ}
    (htarget : Continuous target) (nmu : ℝ)
    (hlower : nmu * populationLoss fixed parameters target ≤
      ∫ x, residual fixed parameters target x *
        (∫ y, residual fixed parameters target y * tangentKernel fixed parameters x y
          ∂normalizedIntervalMeasure) ∂normalizedIntervalMeasure) :
    nmu * populationLoss fixed parameters target ≤
      trainableNormSq (populationGradient fixed parameters target) := by
  rw [trainableNormSq_populationGradient_eq_iterated_tangentKernel_energy
    fixed parameters htarget]
  exact hlower

end

end MMNNTrain
