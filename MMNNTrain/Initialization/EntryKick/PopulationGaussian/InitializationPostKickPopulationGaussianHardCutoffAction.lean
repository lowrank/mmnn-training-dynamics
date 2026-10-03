import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianHardCutoff

/-!
# Population Gaussian action on the hard-cutoff parametrix

This file packages the hard cutoff into the reciprocal-mass profile.  The
resulting candidate retains the manuscript's single large factor `scale`, so
the exact source rescaling again exposes the factor `1 / 4` multiplying the
doubled covariance kernel.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped Interval

noncomputable section

/-- Reciprocal tangent-mass profile with the closed interior hard cutoff. -/
def postKickPopulationGaussianHardCutoffProfile
    {r : ℕ} (d scale : ℝ) (tangent : ℝ → EuclideanSpace ℝ (Fin r))
    (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  postKickPopulationGaussianHardCutoff d x *
    postKickPopulationGaussianParametrixProfile scale tangent v x

/-- The cutoff candidate is `scale` times the cutoff reciprocal-mass profile. -/
theorem postKickPopulationGaussianHardCutoffCandidate_eq_scale_mul_profile
    {r : ℕ} (d scale : ℝ) (tangent : ℝ → EuclideanSpace ℝ (Fin r))
    (v : ℝ → ℝ) (x : ℝ) :
    postKickPopulationGaussianHardCutoffCandidate d scale tangent v x =
      scale * postKickPopulationGaussianHardCutoffProfile d scale tangent v x := by
  unfold postKickPopulationGaussianHardCutoffCandidate
    postKickPopulationGaussianParametrixCandidate
    postKickPopulationGaussianHardCutoffProfile
  ring

/-- Function-level form of the cutoff-candidate factorization. -/
theorem postKickPopulationGaussianHardCutoffCandidate_eq_scale_mul_profile_fun
    {r : ℕ} (d scale : ℝ) (tangent : ℝ → EuclideanSpace ℝ (Fin r))
    (v : ℝ → ℝ) :
    postKickPopulationGaussianHardCutoffCandidate d scale tangent v =
      fun x ↦ scale *
        postKickPopulationGaussianHardCutoffProfile d scale tangent v x := by
  funext x
  exact postKickPopulationGaussianHardCutoffCandidate_eq_scale_mul_profile
    d scale tangent v x

/-- Exact rescaled covariance action on the hard-cutoff candidate. -/
theorem postKickPopulationGaussianCovarianceAction_hardCutoffCandidate_rescale
    {r : ℕ} (Theta : ℝ → Fin r → ℝ)
    (tangent : ℝ → EuclideanSpace ℝ (Fin r)) (v : ℝ → ℝ)
    (d x scale : ℝ) (hscale : 0 < scale) :
    postKickPopulationGaussianCovarianceAction r Theta
        (postKickPopulationGaussianHardCutoffCandidate d scale tangent v) x =
      (1 / 4 : ℝ) *
        ∫ u in scale * (-1 - x)..scale * (1 - x),
          (2 * postKickPopulationGaussianCovarianceKernel r Theta x
              (x + u / scale)) *
            postKickPopulationGaussianHardCutoffProfile d scale tangent v
              (x + u / scale) := by
  rw [postKickPopulationGaussianCovarianceAction_rescale
    Theta (postKickPopulationGaussianHardCutoffCandidate d scale tangent v)
      x scale hscale]
  have hscale0 : scale ≠ 0 := ne_of_gt hscale
  let a := scale * (-1 - x)
  let b := scale * (1 - x)
  let F : ℝ → ℝ := fun u ↦
    postKickPopulationGaussianCovarianceKernel r Theta x (x + u / scale) *
      postKickPopulationGaussianHardCutoffProfile d scale tangent v
        (x + u / scale)
  have hintegrand : (∫ u in a..b,
      postKickPopulationGaussianCovarianceKernel r Theta x (x + u / scale) *
        postKickPopulationGaussianHardCutoffCandidate d scale tangent v
          (x + u / scale)) = scale * ∫ u in a..b, F u := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u _
    dsimp only [F]
    rw [postKickPopulationGaussianHardCutoffCandidate_eq_scale_mul_profile]
    ring
  rw [hintegrand]
  have hdouble : (∫ u in a..b,
      (2 * postKickPopulationGaussianCovarianceKernel r Theta x
          (x + u / scale)) *
        postKickPopulationGaussianHardCutoffProfile d scale tangent v
          (x + u / scale)) = 2 * ∫ u in a..b, F u := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u _
    dsimp only [F]
    ring
  rw [hdouble]
  dsimp only [a, b]
  field_simp [hscale0]
  ring

/-- On a rescaled local window that stays inside the cutoff, the cutoff profile
is literally the original reciprocal-mass profile. -/
theorem postKickPopulationGaussianHardCutoffProfile_add_div_eq
    {r : ℕ} {d scale U x u : ℝ}
    {tangent : ℝ → EuclideanSpace ℝ (Fin r)} {v : ℝ → ℝ}
    (hscale : 0 < scale)
    (hx : x ∈ Icc (-1 + 2 * d) (1 - 2 * d))
    (hu : |u| ≤ U) (hwindow : U / scale ≤ d) :
    postKickPopulationGaussianHardCutoffProfile d scale tangent v
        (x + u / scale) =
      postKickPopulationGaussianParametrixProfile scale tangent v
        (x + u / scale) := by
  unfold postKickPopulationGaussianHardCutoffProfile
  rw [postKickPopulationGaussianHardCutoff_eq_one
    (add_div_mem_postKickPopulationGaussianHardCutoffInterior
      hscale hx hu hwindow), one_mul]

end

end MMNNTrain
