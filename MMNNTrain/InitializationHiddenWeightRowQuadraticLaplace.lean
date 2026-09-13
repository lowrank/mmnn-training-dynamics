import MMNNTrain.GaussianQuadraticLaplace
import MMNNTrain.InitializationHiddenWeightRowInnerFeatureChordConditionalGaussian

/-!
The exact one-row Gaussian quadratic Laplace transform at initialization.

This is a deterministic coefficient identity for one hidden-weight row.  It
does not condition on other rows or assert any uniform, shell, or adaptive
property.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable section

/-- The quadratic Laplace transform of a deterministic linear functional of
one initialized hidden-weight row. -/
theorem initialization_hiddenWeight_row_weighted_integral_exp_neg_mul_sq_div_two
    (n r : ℕ) (i : Fin r) (a : Fin n → ℝ) (c : ℝ) (hc : 0 ≤ c) :
    ∫ z, Real.exp (-(c * (∑ j, a j * z (.hiddenWeight i j)) ^ 2 / 2))
      ∂(initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) =
      (Real.sqrt (1 + c * (Real.toNNReal ((trainableVariance n : ℝ) *
        ∑ j, a j ^ 2) : ℝ)))⁻¹ := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let L : (InitializationCoordinate n r → ℝ) → ℝ := fun z =>
    ∑ j, a j * z (.hiddenWeight i j)
  have hGaussian := initialization_hiddenWeight_row_weighted_hasGaussianLaw n r i a
  have hmean := initialization_hiddenWeight_row_weighted_mean n r i a
  have hvariance := initialization_hiddenWeight_row_weighted_variance n r i a
  have hLaw : HasLaw L (gaussianReal 0 (Real.toNNReal ((trainableVariance n : ℝ) *
      ∑ j, a j ^ 2))) μ := by
    refine ⟨hGaussian.aemeasurable, ?_⟩
    rw [hGaussian.map_eq_gaussianReal, hmean, hvariance]
  change ∫ z, Real.exp (-(c * (L z) ^ 2 / 2)) ∂μ = _
  have hmeas : AEStronglyMeasurable (fun x : ℝ => Real.exp (-(c * x ^ 2 / 2)))
      (gaussianReal 0 (Real.toNNReal ((trainableVariance n : ℝ) * ∑ j, a j ^ 2))) := by
    fun_prop
  calc
    ∫ z, Real.exp (-(c * (L z) ^ 2 / 2)) ∂μ =
        ∫ x, Real.exp (-(c * x ^ 2 / 2))
          ∂gaussianReal 0 (Real.toNNReal ((trainableVariance n : ℝ) * ∑ j, a j ^ 2)) :=
      by simpa only [Function.comp_apply] using hLaw.integral_comp hmeas
    _ = _ := integral_exp_neg_mul_sq_div_two_gaussianReal_zero c hc _

end

end MMNNTrain
