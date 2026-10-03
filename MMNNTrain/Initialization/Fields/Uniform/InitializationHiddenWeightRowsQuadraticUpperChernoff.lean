import MMNNTrain.Initialization.Fields.Uniform.InitializationHiddenWeightRowsQuadraticLaplace
import Mathlib.Probability.Moments.Basic

/-!
Chernoff upper tails for deterministic weighted initialized hidden-row energy.

This is the positive-Laplace companion to the existing lower-tail module.  It
is a fixed-coefficient result and does not yet condition on the random inner
block or give a source-uniform kernel tail.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- Below its exact one-row variance threshold, a deterministic weighted sum
of initialized hidden-row squares has the positive-Chernoff upper-tail bound. -/
theorem initialization_hiddenWeight_rows_weighted_sq_measureReal_ge_chernoff
    (n r : ℕ) (a : Fin n → ℝ) (threshold c : ℝ) (hc : 0 ≤ c)
    (hcv : c * (Real.toNNReal ((trainableVariance n : ℝ) * ∑ j, a j ^ 2) : ℝ) < 1) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      {z | threshold ≤ ∑ i, (∑ j, a j * z (.hiddenWeight i j)) ^ 2} ≤
      Real.exp (-(c * threshold / 2)) *
        ∏ _ : Fin r, (Real.sqrt (1 - c * (Real.toNNReal ((trainableVariance n : ℝ) *
          ∑ j, a j ^ 2) : ℝ)))⁻¹ := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  have hμprob : IsProbabilityMeasure μ := by
    dsimp [μ]
    infer_instance
  let _ : IsProbabilityMeasure μ := hμprob
  let energy : (InitializationCoordinate n r → ℝ) → ℝ := fun z =>
    ∑ i, (∑ j, a j * z (.hiddenWeight i j)) ^ 2
  let s : ℝ := c / 2
  have hs_nonneg : 0 ≤ s := by
    dsimp [s]
    positivity
  have hkernel_integrable : Integrable (fun z ↦ Real.exp (s * energy z)) μ := by
    have h := initialization_hiddenWeight_rows_weighted_integrable_exp_mul_sq_sum_div_two
      n r a c hc hcv
    convert h using 1
    funext z
    dsimp only [s, energy]
    rw [← Finset.sum_div]
    ring
  have hmgf : mgf energy μ s =
      ∏ _ : Fin r, (Real.sqrt (1 - c * (Real.toNNReal ((trainableVariance n : ℝ) *
        ∑ j, a j ^ 2) : ℝ)))⁻¹ := by
    unfold mgf
    calc
      ∫ z, Real.exp (s * energy z) ∂μ =
          ∫ z, Real.exp (c * ∑ i, (∑ j, a j * z (.hiddenWeight i j)) ^ 2 / 2) ∂μ := by
            apply integral_congr_ae
            filter_upwards with z
            dsimp only [s, energy]
            congr 1
            rw [← Finset.sum_div]
            ring
      _ = ∏ _ : Fin r, (Real.sqrt (1 - c *
          (Real.toNNReal ((trainableVariance n : ℝ) * ∑ j, a j ^ 2) : ℝ)))⁻¹ :=
        initialization_hiddenWeight_rows_weighted_integral_exp_mul_sq_sum_div_two n r a c hc hcv
  change μ.real {z | threshold ≤ energy z} ≤ _
  calc
    μ.real {z | threshold ≤ energy z} ≤ Real.exp (-s * threshold) * mgf energy μ s :=
      measure_ge_le_exp_mul_mgf threshold hs_nonneg hkernel_integrable
    _ = Real.exp (-(c * threshold / 2)) *
        ∏ _ : Fin r, (Real.sqrt (1 - c * (Real.toNNReal ((trainableVariance n : ℝ) *
          ∑ j, a j ^ 2) : ℝ)))⁻¹ := by
      rw [hmgf]
      congr 2
      dsimp [s]
      ring

end

end MMNNTrain
