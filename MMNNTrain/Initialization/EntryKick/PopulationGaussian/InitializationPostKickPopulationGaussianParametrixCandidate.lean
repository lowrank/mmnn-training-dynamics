import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianCovarianceRescaling
import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianCovarianceLocalMass

/-!
# Concrete population-parametrix candidate

The manuscript multiplies a target profile by the reciprocal mass of the
tangent Gaussian and by the large post-kick scale.  This file defines that
literal candidate and records the exact rescaled action and full-line tangent
normalization.  Cutoff and error estimates are kept in later modules.
-/

namespace MMNNTrain

open MeasureTheory
open scoped Interval

noncomputable section

/-- The reciprocal tangent-mass profile multiplying a target function. -/
def postKickPopulationGaussianParametrixProfile
    {r : ℕ} (scale : ℝ) (tangent : ℝ → EuclideanSpace ℝ (Fin r))
    (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  (postKickPopulationTangentGaussianLocalMass scale (tangent x))⁻¹ * v x

/-- The uncut concrete population-parametrix candidate. -/
def postKickPopulationGaussianParametrixCandidate
    {r : ℕ} (scale : ℝ) (tangent : ℝ → EuclideanSpace ℝ (Fin r))
    (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  scale * postKickPopulationGaussianParametrixProfile scale tangent v x

/-- After source rescaling, the exact covariance action on the candidate has
the manuscript factor `1/4` and the doubled covariance kernel is the
nonlinear Gaussian without its phase-average factor. -/
theorem postKickPopulationGaussianCovarianceAction_parametrixCandidate_rescale
    {r : ℕ} (Theta : ℝ → Fin r → ℝ)
    (tangent : ℝ → EuclideanSpace ℝ (Fin r)) (v : ℝ → ℝ)
    (x scale : ℝ) (hscale : 0 < scale) :
    postKickPopulationGaussianCovarianceAction r Theta
        (postKickPopulationGaussianParametrixCandidate scale tangent v) x =
      (1 / 4 : ℝ) *
        ∫ u in scale * (-1 - x)..scale * (1 - x),
          (2 * postKickPopulationGaussianCovarianceKernel r Theta x
              (x + u / scale)) *
            postKickPopulationGaussianParametrixProfile scale tangent v
              (x + u / scale) := by
  rw [postKickPopulationGaussianCovarianceAction_rescale
    Theta (postKickPopulationGaussianParametrixCandidate scale tangent v)
      x scale hscale]
  have hscale0 : scale ≠ 0 := ne_of_gt hscale
  let a := scale * (-1 - x)
  let b := scale * (1 - x)
  let F : ℝ → ℝ := fun u ↦
    postKickPopulationGaussianCovarianceKernel r Theta x (x + u / scale) *
      postKickPopulationGaussianParametrixProfile scale tangent v
        (x + u / scale)
  have hintegrand : (∫ u in a..b,
      postKickPopulationGaussianCovarianceKernel r Theta x (x + u / scale) *
        postKickPopulationGaussianParametrixCandidate scale tangent v
          (x + u / scale)) = scale * ∫ u in a..b, F u := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u _
    dsimp only [F, postKickPopulationGaussianParametrixCandidate]
    ring
  rw [hintegrand]
  have hdouble : (∫ u in a..b,
      (2 * postKickPopulationGaussianCovarianceKernel r Theta x
          (x + u / scale)) *
        postKickPopulationGaussianParametrixProfile scale tangent v
          (x + u / scale)) = 2 * ∫ u in a..b, F u := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u _
    dsimp only [F]
    ring
  rw [hdouble]
  dsimp only [a, b]
  field_simp [hscale0]
  <;> ring

/-- The full-line tangent Gaussian, multiplied by the reciprocal local mass,
reconstructs the target value exactly. -/
theorem one_fourth_integral_tangentGaussian_mul_parametrixProfile_eq
    {r : ℕ} (hr : r ≠ 0) {scale : ℝ} (hscale : scale ≠ 0)
    (tangent : ℝ → EuclideanSpace ℝ (Fin r)) (v : ℝ → ℝ)
    (x : ℝ) (htangent : tangent x ≠ 0) :
    (1 / 4 : ℝ) * ∫ u : ℝ,
        postKickPopulationTangentGaussianKernel scale (tangent x) u *
          postKickPopulationGaussianParametrixProfile scale tangent v x =
      v x := by
  rw [integral_mul_const]
  unfold postKickPopulationGaussianParametrixProfile
  have hnorm := postKickPopulationTangentGaussianLocalMass_inv_normalizes
    hr hscale htangent
  calc
    (1 / 4 : ℝ) *
        ((∫ u : ℝ, postKickPopulationTangentGaussianKernel scale (tangent x) u) *
          ((postKickPopulationTangentGaussianLocalMass scale (tangent x))⁻¹ * v x)) =
        ((postKickPopulationTangentGaussianLocalMass scale (tangent x))⁻¹ *
          ((1 / 4 : ℝ) *
            (∫ u : ℝ,
              postKickPopulationTangentGaussianKernel scale (tangent x) u))) * v x := by
      ring
    _ = v x := by rw [hnorm, one_mul]

end

end MMNNTrain
