import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianCovarianceParametrix
import MMNNTrain.Model.Initialization.InitializationNormalizedCosineSinc

/-!
# Source-interval rescaling for the population Gaussian action

This module records the exact affine change of variables
`y = x + u / scale` in the normalized source integral.  The transformed
domain is the oriented interval
`[scale * (-1 - x), scale * (1 - x)]`, and normalization contributes the
factor `1 / (2 * scale)`.
-/

namespace MMNNTrain

open MeasureTheory
open scoped Interval

noncomputable section

/-- Exact affine rescaling of an arbitrary scalar integrand against the
normalized measure on `[-1,1]`. -/
theorem integral_normalizedIntervalMeasure_comp_add_div
    (h : ℝ → ℝ) (x scale : ℝ) (hscale : 0 < scale) :
    (∫ y, h y ∂normalizedIntervalMeasure) =
      (1 / (2 * scale) : ℝ) *
        ∫ u in scale * (-1 - x)..scale * (1 - x), h (x + u / scale) := by
  rw [integral_normalizedIntervalMeasure_eq_half_intervalIntegral]
  have hscale_ne : scale ≠ 0 := ne_of_gt hscale
  have hsubst := intervalIntegral.integral_comp_add_div
    (f := h) (a := scale * (-1 - x)) (b := scale * (1 - x)) hscale_ne x
  have hsubst' :
      (∫ u in scale * (-1 - x)..scale * (1 - x), h (x + u / scale)) =
        scale * ∫ y in (-1 : ℝ)..1, h y := by
    convert hsubst using 1 <;> field_simp [hscale_ne] <;> ring_nf
  rw [hsubst']
  field_simp [hscale_ne]

/-- The literal population Gaussian covariance action after the manuscript
rescaling `y = x + u / scale`. -/
theorem postKickPopulationGaussianCovarianceAction_rescale
    {r : ℕ} (Theta : ℝ → Fin r → ℝ) (h : ℝ → ℝ) (x scale : ℝ)
    (hscale : 0 < scale) :
    postKickPopulationGaussianCovarianceAction r Theta h x =
      (1 / (2 * scale) : ℝ) *
        ∫ u in scale * (-1 - x)..scale * (1 - x),
          postKickPopulationGaussianCovarianceKernel r Theta x (x + u / scale) *
            h (x + u / scale) := by
  unfold postKickPopulationGaussianCovarianceAction
  exact integral_normalizedIntervalMeasure_comp_add_div
    (fun y ↦ postKickPopulationGaussianCovarianceKernel r Theta x y * h y)
    x scale hscale

/-- At the fixed scale `2`, normalized source integration contributes the
frequently used factor `1/4`. -/
theorem postKickPopulationGaussianCovarianceAction_rescale_two
    {r : ℕ} (Theta : ℝ → Fin r → ℝ) (h : ℝ → ℝ) (x : ℝ) :
    postKickPopulationGaussianCovarianceAction r Theta h x =
      (1 / 4 : ℝ) *
        ∫ u in 2 * (-1 - x)..2 * (1 - x),
          postKickPopulationGaussianCovarianceKernel r Theta x (x + u / 2) *
            h (x + u / 2) := by
  convert postKickPopulationGaussianCovarianceAction_rescale Theta h x 2 (by norm_num) using 1 <;>
    norm_num

end

end MMNNTrain
