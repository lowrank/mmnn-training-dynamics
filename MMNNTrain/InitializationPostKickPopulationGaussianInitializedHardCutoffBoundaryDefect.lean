import MMNNTrain.InitializationPostKickPopulationGaussianInitializedHardCutoffL2

/-!
# Boundary-layer L2 bound for the initialized hard-cutoff defect

On the doubled endpoint layer the affine target is bounded by `V`, while the
population action on the hard-cutoff candidate is bounded by `C / 2`.
Consequently the squared defect contributes at most
`(V + C / 2)² * (2d)` to normalized source `L²`.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- Explicit endpoint-layer contribution of the literal initialized
affine-target hard-cutoff parametrix defect. -/
theorem integral_sq_restrict_boundaryLayer_two_mul_d_initializedHardCutoffDefect_le
    {n r : ℕ} (hr : r ≠ 0) (target : RealTrigPolynomial)
    (expansion : ℝ) {lower upper scale a b d : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper) (hscale : 0 < scale)
    (hd : 0 ≤ d) (h2d : 2 * d ≤ 2)
    {z : InitializationCoordinate n r → ℝ}
    (hzLower : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    (hzUpper : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion upper) :
    let V := |a| + |b| * target.coefficientSum
    let C := 4 * upper * V / Real.sqrt (6 * Real.pi * (r : ℝ))
    ∫ x, (postKickPopulationParametrixDefect r
        (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)
        (fun y ↦ a + b * target.eval y)
        (postKickPopulationGaussianHardCutoffCandidate d scale
          (initializationPostFirstKickTangentVector target expansion z)
          (fun y ↦ a + b * target.eval y)) x) ^ 2
        ∂(normalizedIntervalMeasure.restrict
          (postKickPopulationBoundaryLayer (2 * d))) ≤
      (V + C / 2) ^ 2 * (2 * d) := by
  dsimp only
  let V := |a| + |b| * target.coefficientSum
  let C := 4 * upper * V / Real.sqrt (6 * Real.pi * (r : ℝ))
  let Theta := initializationPostFirstKickHiddenCurveContinuousMap
    (r := r) target expansion z
  let v : ℝ → ℝ := fun y ↦ a + b * target.eval y
  let h := postKickPopulationGaussianHardCutoffCandidate d scale
    (initializationPostFirstKickTangentVector target expansion z) v
  have hV : 0 ≤ V := by
    dsimp only [V]
    exact add_nonneg (abs_nonneg a)
      (mul_nonneg (abs_nonneg b) target.coefficientSum_nonneg)
  have hC : 0 ≤ C := by
    dsimp only [C]
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hupper) hV)
      (Real.sqrt_nonneg _)
  have hcandidate : ∀ y ∈ Icc (-1 : ℝ) 1,
      |postKickPopulationGaussianParametrixCandidate scale
        (initializationPostFirstKickTangentVector target expansion z) v y| ≤ C := by
    intro y hy
    exact abs_initializationPostFirstKick_affineTargetParametrixCandidate_le
      hr target expansion hlower hupper hscale hzLower hzUpper hy
  have hmeas : Measurable
      (postKickPopulationGaussianParametrixCandidate scale
        (initializationPostFirstKickTangentVector target expansion z) v) := by
    exact measurable_initializationPostFirstKick_affineTargetParametrixCandidate
      target expansion scale a b z
  have hdefectMem : MemLp
      (postKickPopulationParametrixDefect r Theta v h) 2
      normalizedIntervalMeasure := by
    exact initializationPostFirstKick_affineTargetHardCutoffDefect_memLpTwo
      hr target expansion hlower hupper hscale hd hzLower hzUpper
  apply integral_sq_restrict_boundaryLayer_le
    (mul_nonneg (by norm_num) hd) h2d
    (add_nonneg hV (div_nonneg hC (by norm_num)))
  · exact hdefectMem.aestronglyMeasurable.restrict
  · filter_upwards with x
    have hvx : |v x| ≤ V := by
      dsimp only [v, V]
      calc
        |a + b * target.eval x| ≤ |a| + |b * target.eval x| := abs_add_le _ _
        _ = |a| + |b| * |target.eval x| := by rw [abs_mul]
        _ ≤ |a| + |b| * target.coefficientSum := by
          gcongr
          simpa only [Real.norm_eq_abs, RealTrigPolynomial.coefficientSum] using
            target.norm_eval_le_coefficient_sum x
    have haction :
        |postKickPopulationGaussianCovarianceAction r Theta h x| ≤ C / 2 := by
      have hraw := abs_postKickPopulationGaussianHardCutoffAction_le
        hr Theta hd hC hmeas hcandidate x
      calc
        |postKickPopulationGaussianCovarianceAction r Theta h x| ≤
            (1 / 2 : ℝ) * C := hraw
        _ = C / 2 := by ring
    unfold postKickPopulationParametrixDefect
    exact (abs_sub (v x) (postKickPopulationGaussianCovarianceAction r Theta h x)).trans
      (add_le_add hvx haction)

end

end MMNNTrain
