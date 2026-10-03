import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianHardCutoffAction
import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianInteriorWindow
import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianTailDecomposition

/-!
# Exact interior decompositions for the population Gaussian parametrix

This file puts the nonlinear rescaled action and the exactly normalized
tangent reference into the same local-window-plus-tail form.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped Interval

noncomputable section

/-- The hard-cutoff population action is exactly its local closed-window
integral plus its two oriented source-boundary tails, all with factor `1/4`.
The interval-integrability assumptions are discharged for the initialized
candidate by the measurability and boundedness module. -/
theorem postKickPopulationGaussianCovarianceAction_hardCutoff_eq_local_add_tails
    {r : ℕ} (Theta : ℝ → Fin r → ℝ)
    (tangent : ℝ → EuclideanSpace ℝ (Fin r)) (v : ℝ → ℝ)
    (d x scale U : ℝ) (hscale : 0 < scale) (hU : 0 ≤ U)
    (hleft : IntervalIntegrable
      (fun u ↦ (2 * postKickPopulationGaussianCovarianceKernel r Theta x
          (x + u / scale)) *
        postKickPopulationGaussianHardCutoffProfile d scale tangent v
          (x + u / scale)) volume (scale * (-1 - x)) (-U))
    (hwindow : IntervalIntegrable
      (fun u ↦ (2 * postKickPopulationGaussianCovarianceKernel r Theta x
          (x + u / scale)) *
        postKickPopulationGaussianHardCutoffProfile d scale tangent v
          (x + u / scale)) volume (-U) U)
    (hright : IntervalIntegrable
      (fun u ↦ (2 * postKickPopulationGaussianCovarianceKernel r Theta x
          (x + u / scale)) *
        postKickPopulationGaussianHardCutoffProfile d scale tangent v
          (x + u / scale)) volume U (scale * (1 - x))) :
    postKickPopulationGaussianCovarianceAction r Theta
        (postKickPopulationGaussianHardCutoffCandidate d scale tangent v) x =
      (1 / 4 : ℝ) *
        ((∫ u in Icc (-U) U,
            (2 * postKickPopulationGaussianCovarianceKernel r Theta x
              (x + u / scale)) *
              postKickPopulationGaussianHardCutoffProfile d scale tangent v
                (x + u / scale)) +
          ((∫ u in scale * (-1 - x)..(-U),
              (2 * postKickPopulationGaussianCovarianceKernel r Theta x
                (x + u / scale)) *
                postKickPopulationGaussianHardCutoffProfile d scale tangent v
                  (x + u / scale)) +
            ∫ u in U..scale * (1 - x),
              (2 * postKickPopulationGaussianCovarianceKernel r Theta x
                (x + u / scale)) *
                postKickPopulationGaussianHardCutoffProfile d scale tangent v
                  (x + u / scale))) := by
  rw [postKickPopulationGaussianCovarianceAction_hardCutoffCandidate_rescale
    Theta tangent v d x scale hscale]
  rw [intervalIntegral_postKick_rescaledSource_eq_window_add_tails
    _ x scale U hleft hwindow hright]
  rw [intervalIntegral.integral_of_le (neg_le_self hU),
    ← integral_Icc_eq_integral_Ioc]

/-- The affine target value is exactly the local tangent-Gaussian reference
plus its two-sided tail, with the same factor `1/4`. -/
theorem affineTarget_eq_one_fourth_tangentGaussian_local_add_tail
    {r : ℕ} (hr : r ≠ 0) {scale U x a b : ℝ}
    (hscale : scale ≠ 0) (hU : 0 ≤ U)
    (target : RealTrigPolynomial)
    (tangent : ℝ → EuclideanSpace ℝ (Fin r))
    (htangent : tangent x ≠ 0) :
    a + b * target.eval x =
      (1 / 4 : ℝ) *
        ((∫ u in Icc (-U) U,
            postKickPopulationTangentGaussianKernel scale (tangent x) u *
              postKickPopulationGaussianParametrixProfile scale tangent
                (fun y ↦ a + b * target.eval y) x) +
          ∫ u in gaussianTwoSidedTailSet U,
            postKickPopulationTangentGaussianKernel scale (tangent x) u *
              postKickPopulationGaussianParametrixProfile scale tangent
                (fun y ↦ a + b * target.eval y) x) := by
  let q := ‖tangent x‖ ^ 2 / (6 * (r : ℝ) * scale ^ 2)
  have hrPos : 0 < (r : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hr
  have hq : 0 < q := by
    dsimp only [q]
    exact div_pos (sq_pos_of_pos (norm_pos_iff.mpr htangent)) (by positivity)
  have hint : Integrable (fun u : ℝ ↦
      postKickPopulationTangentGaussianKernel scale (tangent x) u *
        postKickPopulationGaussianParametrixProfile scale tangent
          (fun y ↦ a + b * target.eval y) x) := by
    unfold postKickPopulationTangentGaussianKernel
    change Integrable (fun u : ℝ ↦ Real.exp (-q * u ^ 2) * _)
    exact (integrable_exp_neg_mul_sq hq).mul_const _
  calc
    a + b * target.eval x =
        (1 / 4 : ℝ) * ∫ u : ℝ,
          postKickPopulationTangentGaussianKernel scale (tangent x) u *
            postKickPopulationGaussianParametrixProfile scale tangent
              (fun y ↦ a + b * target.eval y) x :=
      (one_fourth_integral_tangentGaussian_mul_parametrixProfile_eq
        hr hscale tangent (fun y ↦ a + b * target.eval y) x htangent).symm
    _ = _ := by
      rw [← integral_Icc_add_gaussianTwoSidedTailSet _ hU hint]

end

end MMNNTrain
