import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianCovarianceLocalMass

/-!
# Explicit tangent-mass profile

The reciprocal local Gaussian mass is a fixed scalar multiple of the tangent
speed.  Making this identity literal is the economical route to the profile
variation estimate: reverse triangle inequality can then be applied directly
to tangent vectors.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- Closed form of the tangent Gaussian local mass. -/
theorem postKickPopulationTangentGaussianLocalMass_eq
    {r : ℕ} (hr : r ≠ 0) {scale : ℝ} (hscale : scale ≠ 0)
    {tangent : EuclideanSpace ℝ (Fin r)} (htangent : tangent ≠ 0) :
    postKickPopulationTangentGaussianLocalMass scale tangent =
      Real.sqrt (6 * Real.pi * (r : ℝ)) * |scale| / (4 * ‖tangent‖) := by
  have hrPos : 0 < (r : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hr
  have htangentNorm : ‖tangent‖ ≠ 0 := norm_ne_zero_iff.mpr htangent
  unfold postKickPopulationTangentGaussianLocalMass
  have hinside :
      Real.pi / (‖tangent‖ ^ 2 / (6 * (r : ℝ) * scale ^ 2)) =
        (6 * Real.pi * (r : ℝ) * scale ^ 2) / ‖tangent‖ ^ 2 := by
    field_simp [hscale, htangentNorm]
  rw [hinside, Real.sqrt_div (by positivity : 0 ≤ 6 * Real.pi * (r : ℝ) * scale ^ 2),
    Real.sqrt_sq (norm_nonneg tangent)]
  rw [show 6 * Real.pi * (r : ℝ) * scale ^ 2 =
      (6 * Real.pi * (r : ℝ)) * scale ^ 2 by ring,
    Real.sqrt_mul (by positivity : 0 ≤ 6 * Real.pi * (r : ℝ)),
    Real.sqrt_sq_eq_abs]
  ring

/-- Closed form of the reciprocal tangent mass. -/
theorem postKickPopulationTangentGaussianLocalMass_inv_eq
    {r : ℕ} (hr : r ≠ 0) {scale : ℝ} (hscale : scale ≠ 0)
    {tangent : EuclideanSpace ℝ (Fin r)} (htangent : tangent ≠ 0) :
    (postKickPopulationTangentGaussianLocalMass scale tangent)⁻¹ =
      4 * ‖tangent‖ / (Real.sqrt (6 * Real.pi * (r : ℝ)) * |scale|) := by
  rw [postKickPopulationTangentGaussianLocalMass_eq hr hscale htangent]
  have hsqrt : Real.sqrt (6 * Real.pi * (r : ℝ)) ≠ 0 := by positivity
  have hscaleAbs : |scale| ≠ 0 := abs_ne_zero.mpr hscale
  have htangentNorm : ‖tangent‖ ≠ 0 := norm_ne_zero_iff.mpr htangent
  field_simp [hsqrt, hscaleAbs, htangentNorm]

/-- The reciprocal mass varies no faster than the tangent vector itself,
with the exact fixed prefactor. -/
theorem abs_postKickPopulationTangentGaussianLocalMass_inv_sub_le
    {r : ℕ} (hr : r ≠ 0) {scale : ℝ} (hscale : scale ≠ 0)
    {s t : EuclideanSpace ℝ (Fin r)} (hs : s ≠ 0) (ht : t ≠ 0) :
    |(postKickPopulationTangentGaussianLocalMass scale s)⁻¹ -
        (postKickPopulationTangentGaussianLocalMass scale t)⁻¹| ≤
      (4 / (Real.sqrt (6 * Real.pi * (r : ℝ)) * |scale|)) * ‖s - t‖ := by
  rw [postKickPopulationTangentGaussianLocalMass_inv_eq hr hscale hs,
    postKickPopulationTangentGaussianLocalMass_inv_eq hr hscale ht]
  have hden : 0 < Real.sqrt (6 * Real.pi * (r : ℝ)) * |scale| := by
    have hrPos : 0 < (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
    exact mul_pos (Real.sqrt_pos.2 (by positivity)) (abs_pos.mpr hscale)
  rw [show 4 * ‖s‖ / (Real.sqrt (6 * Real.pi * (r : ℝ)) * |scale|) -
      4 * ‖t‖ / (Real.sqrt (6 * Real.pi * (r : ℝ)) * |scale|) =
        (4 / (Real.sqrt (6 * Real.pi * (r : ℝ)) * |scale|)) *
          (‖s‖ - ‖t‖) by ring,
    abs_mul, abs_of_pos (div_pos (by norm_num) hden)]
  gcongr
  exact abs_norm_sub_norm_le s t

end

end MMNNTrain
