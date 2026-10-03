import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianHardCutoffL2
import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianHardCutoffIntervalIntegrable
import MMNNTrain.Model.Target.TargetL2Space

/-!
# Initialized affine-target hard-cutoff objects in source L2

This file specializes the general hard-cutoff `L²` results to the literal
post-first-kick hidden curve and affine trigonometric target.  It also records
the resulting pointwise parametrix defect as an `L²` function.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- An affine transform of the fixed trigonometric target belongs to the
normalized source `L²` space. -/
theorem affineTarget_memLpTwo (target : RealTrigPolynomial) (a b : ℝ) :
    MemLp (fun x ↦ a + b * target.eval x) 2 normalizedIntervalMeasure := by
  change MemLp ((fun _ : ℝ ↦ a) + fun x ↦ b * target.eval x) 2
    normalizedIntervalMeasure
  exact (memLp_const a).add (target.eval_memLpTwo.const_mul b)

private theorem initializedAffineCandidateBound_nonneg
    {r : ℕ} (target : RealTrigPolynomial) {upper a b : ℝ}
    (hupper : 0 ≤ upper) :
    0 ≤ 4 * upper * (|a| + |b| * target.coefficientSum) /
      Real.sqrt (6 * Real.pi * (r : ℝ)) := by
  exact div_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) hupper)
      (add_nonneg (abs_nonneg a)
        (mul_nonneg (abs_nonneg b) target.coefficientSum_nonneg)))
    (Real.sqrt_nonneg _)

/-- The literal covariance action on the initialized affine-target hard-cutoff
candidate belongs to normalized source `L²`. -/
theorem initializationPostFirstKick_affineTargetHardCutoffAction_memLpTwo
    {n r : ℕ} (hr : r ≠ 0) (target : RealTrigPolynomial)
    (expansion : ℝ) {lower upper scale a b d : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper) (hscale : 0 < scale)
    (hd : 0 ≤ d) {z : InitializationCoordinate n r → ℝ}
    (hzLower : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    (hzUpper : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion upper) :
    MemLp (postKickPopulationGaussianCovarianceAction r
      (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)
      (postKickPopulationGaussianHardCutoffCandidate d scale
        (initializationPostFirstKickTangentVector target expansion z)
        (fun x ↦ a + b * target.eval x))) 2 normalizedIntervalMeasure := by
  let C := 4 * upper * (|a| + |b| * target.coefficientSum) /
    Real.sqrt (6 * Real.pi * (r : ℝ))
  have hC : 0 ≤ C := by
    dsimp only [C]
    exact initializedAffineCandidateBound_nonneg target hupper
  apply postKickPopulationGaussianHardCutoffAction_memLpTwo
    hr (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)
      hd hC
    (measurable_initializationPostFirstKick_affineTargetParametrixCandidate
      target expansion scale a b z)
  intro y hy
  exact abs_initializationPostFirstKick_affineTargetParametrixCandidate_le
    hr target expansion hlower hupper hscale hzLower hzUpper hy

/-- The pointwise affine-target defect of the literal initialized hard-cutoff
population covariance action belongs to normalized source `L²`. -/
theorem initializationPostFirstKick_affineTargetHardCutoffDefect_memLpTwo
    {n r : ℕ} (hr : r ≠ 0) (target : RealTrigPolynomial)
    (expansion : ℝ) {lower upper scale a b d : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper) (hscale : 0 < scale)
    (hd : 0 ≤ d) {z : InitializationCoordinate n r → ℝ}
    (hzLower : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    (hzUpper : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion upper) :
    MemLp (postKickPopulationParametrixDefect r
      (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)
      (fun x ↦ a + b * target.eval x)
      (postKickPopulationGaussianHardCutoffCandidate d scale
        (initializationPostFirstKickTangentVector target expansion z)
        (fun x ↦ a + b * target.eval x))) 2 normalizedIntervalMeasure := by
  have hv := affineTarget_memLpTwo target a b
  have haction :=
    initializationPostFirstKick_affineTargetHardCutoffAction_memLpTwo
      hr target expansion (a := a) (b := b)
        hlower hupper hscale hd hzLower hzUpper
  unfold postKickPopulationParametrixDefect
  change MemLp ((fun x ↦ a + b * target.eval x) -
    postKickPopulationGaussianCovarianceAction r
      (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)
      (postKickPopulationGaussianHardCutoffCandidate d scale
        (initializationPostFirstKickTangentVector target expansion z)
        (fun x ↦ a + b * target.eval x))) 2 normalizedIntervalMeasure
  exact hv.sub haction

end

end MMNNTrain
