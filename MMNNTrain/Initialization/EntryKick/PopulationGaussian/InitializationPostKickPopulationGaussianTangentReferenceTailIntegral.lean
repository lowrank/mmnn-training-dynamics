import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianMomentBounds
import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianParametrixCandidateBounds

/-!
# Tangent-reference Gaussian tail integral

The full-line tangent normalization leaves a two-sided Gaussian tail after
restriction to the local window.  Since its parametrix profile is frozen at
the base point, this tail is exactly a constant multiple of the scalar
Gaussian tail and admits the standard explicit exponential bound.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- A constant profile against the tangent Gaussian has the explicit
two-sided tail bound. -/
theorem abs_integral_tangentGaussian_mul_const_on_twoSidedTail_le
    {r : ℕ} (hr : r ≠ 0) {scale U p0 : ℝ} (hscale : scale ≠ 0)
    {tangent : EuclideanSpace ℝ (Fin r)} (htangent : tangent ≠ 0)
    (hU : 0 ≤ U) :
    |∫ u in gaussianTwoSidedTailSet U,
        postKickPopulationTangentGaussianKernel scale tangent u * p0| ≤
      |p0| *
        (Real.exp (-((‖tangent‖ ^ 2 / (6 * (r : ℝ) * scale ^ 2)) / 2) * U ^ 2) *
          Real.sqrt (Real.pi /
            ((‖tangent‖ ^ 2 / (6 * (r : ℝ) * scale ^ 2)) / 2))) := by
  let a := ‖tangent‖ ^ 2 / (6 * (r : ℝ) * scale ^ 2)
  have hrPos : 0 < (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
  have ha : 0 < a := by
    dsimp only [a]
    exact div_pos (sq_pos_of_pos (norm_pos_iff.mpr htangent)) (by positivity)
  have htail_nonneg : 0 ≤
      ∫ u in gaussianTwoSidedTailSet U, Real.exp (-a * u ^ 2) :=
    integral_nonneg_of_ae (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
  unfold postKickPopulationTangentGaussianKernel
  change |∫ u in gaussianTwoSidedTailSet U, Real.exp (-a * u ^ 2) * p0| ≤ _
  rw [integral_mul_const, abs_mul, abs_of_nonneg htail_nonneg]
  calc
    (∫ u in gaussianTwoSidedTailSet U, Real.exp (-a * u ^ 2)) * |p0| ≤
        (Real.exp (-(a / 2) * U ^ 2) *
          Real.sqrt (Real.pi / (a / 2))) * |p0| := by
      exact mul_le_mul_of_nonneg_right
        (integral_gaussianTwoSidedTailSet_le ha hU) (abs_nonneg p0)
    _ = |p0| *
        (Real.exp (-((‖tangent‖ ^ 2 / (6 * (r : ℝ) * scale ^ 2)) / 2) * U ^ 2) *
          Real.sqrt (Real.pi /
            ((‖tangent‖ ^ 2 / (6 * (r : ℝ) * scale ^ 2)) / 2))) := by
      dsimp only [a]
      ring

/-- Specialization to the affine trigonometric parametrix profile frozen at
the base point. -/
theorem abs_integral_tangentGaussian_mul_affineParametrixProfile_on_twoSidedTail_le
    {r : ℕ} (hr : r ≠ 0) {scale U x a b : ℝ} (hscale : scale ≠ 0)
    (target : RealTrigPolynomial)
    (tangent : ℝ → EuclideanSpace ℝ (Fin r)) (htangent : tangent x ≠ 0)
    (hU : 0 ≤ U) :
    |∫ u in gaussianTwoSidedTailSet U,
        postKickPopulationTangentGaussianKernel scale (tangent x) u *
          postKickPopulationGaussianParametrixProfile scale tangent
            (fun y ↦ a + b * target.eval y) x| ≤
      |postKickPopulationGaussianParametrixProfile scale tangent
          (fun y ↦ a + b * target.eval y) x| *
        (Real.exp (-((‖tangent x‖ ^ 2 / (6 * (r : ℝ) * scale ^ 2)) / 2) * U ^ 2) *
          Real.sqrt (Real.pi /
            ((‖tangent x‖ ^ 2 / (6 * (r : ℝ) * scale ^ 2)) / 2))) := by
  exact abs_integral_tangentGaussian_mul_const_on_twoSidedTail_le
    hr hscale htangent hU

/-- On a literal lower/upper tangent shell, the frozen affine profile factor
is replaced by its explicit shell bound. -/
theorem abs_integral_initializationPostFirstKick_tangentGaussian_mul_affineProfile_tail_le
    {n r : ℕ} (hr : r ≠ 0) (target : RealTrigPolynomial)
    (expansion : ℝ) {lower upper scale U x a b : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper) (hscale : 0 < scale)
    (hU : 0 ≤ U) {z : InitializationCoordinate n r → ℝ}
    (hzLower : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    (hzUpper : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion upper)
    (hx : x ∈ Icc (-1 : ℝ) 1) :
    |∫ u in gaussianTwoSidedTailSet U,
        postKickPopulationTangentGaussianKernel scale
            (initializationPostFirstKickTangentVector target expansion z x) u *
          postKickPopulationGaussianParametrixProfile scale
            (initializationPostFirstKickTangentVector target expansion z)
            (fun y ↦ a + b * target.eval y) x| ≤
      (4 * upper * (|a| + |b| * target.coefficientSum) /
          (Real.sqrt (6 * Real.pi * (r : ℝ)) * scale)) *
        (Real.exp (-((‖initializationPostFirstKickTangentVector
            target expansion z x‖ ^ 2 / (6 * (r : ℝ) * scale ^ 2)) / 2) * U ^ 2) *
          Real.sqrt (Real.pi /
            ((‖initializationPostFirstKickTangentVector
              target expansion z x‖ ^ 2 / (6 * (r : ℝ) * scale ^ 2)) / 2))) := by
  let tangent := initializationPostFirstKickTangentVector target expansion z
  have htangent : tangent x ≠ 0 := by
    exact initializationPostFirstKickTangentVector_ne_zero_of_mem_uniformChordLower
      hlower hzLower hx
  have hprofile :
      |postKickPopulationGaussianParametrixProfile scale tangent
        (fun y ↦ a + b * target.eval y) x| ≤
        4 * upper * (|a| + |b| * target.coefficientSum) /
          (Real.sqrt (6 * Real.pi * (r : ℝ)) * scale) := by
    exact abs_initializationPostFirstKick_affineTargetParametrixProfile_le
      hr target expansion hlower hupper hscale hzLower hzUpper hx
  have htail_nonneg : 0 ≤
      Real.exp (-((‖tangent x‖ ^ 2 / (6 * (r : ℝ) * scale ^ 2)) / 2) * U ^ 2) *
        Real.sqrt (Real.pi /
          ((‖tangent x‖ ^ 2 / (6 * (r : ℝ) * scale ^ 2)) / 2)) := by
    positivity
  calc
    _ ≤ |postKickPopulationGaussianParametrixProfile scale tangent
          (fun y ↦ a + b * target.eval y) x| *
        (Real.exp (-((‖tangent x‖ ^ 2 / (6 * (r : ℝ) * scale ^ 2)) / 2) * U ^ 2) *
          Real.sqrt (Real.pi /
            ((‖tangent x‖ ^ 2 / (6 * (r : ℝ) * scale ^ 2)) / 2))) :=
      abs_integral_tangentGaussian_mul_affineParametrixProfile_on_twoSidedTail_le
        hr hscale.ne' target tangent htangent hU
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_right hprofile htail_nonneg

end

end MMNNTrain
