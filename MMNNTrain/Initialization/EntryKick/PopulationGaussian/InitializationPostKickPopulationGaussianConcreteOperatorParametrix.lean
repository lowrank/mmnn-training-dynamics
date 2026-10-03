import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianConcreteL2Defect
import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianCovarianceOperator

/-!
# Operator form of the concrete population Gaussian parametrix

The preceding analytic theorem is stated using literal representatives.  This
file packages the same target and hard-cutoff candidate as normalized-source
`L²` elements and identifies the resulting defect with the bounded population
covariance operator.  This is the form consumed by ridge transfer.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The affine trigonometric target as a normalized-source `L²` element. -/
def affineTargetL2 (target : RealTrigPolynomial) (a b : ℝ) :
    Lp ℝ 2 normalizedIntervalMeasure :=
  (affineTarget_memLpTwo target a b).toLp (fun x ↦ a + b * target.eval x)

theorem affineTargetL2_coeFn_ae (target : RealTrigPolynomial) (a b : ℝ) :
    affineTargetL2 target a b =ᵐ[normalizedIntervalMeasure]
      fun x ↦ a + b * target.eval x :=
  (affineTarget_memLpTwo target a b).coeFn_toLp

/-- The initialized hard-cutoff parametrix candidate as a normalized-source
`L²` element. -/
def initializationPostFirstKickAffineTargetHardCutoffCandidateL2
    {n r : ℕ} (hr : r ≠ 0) (target : RealTrigPolynomial)
    (expansion : ℝ) {lower upper scale a b d : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper) (hscale : 0 < scale)
    (hd : 0 ≤ d) {z : InitializationCoordinate n r → ℝ}
    (hzLower : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    (hzUpper : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion upper) :
    Lp ℝ 2 normalizedIntervalMeasure :=
  (initializationPostFirstKick_affineTargetHardCutoffCandidate_memLpTwo
    (a := a) (b := b) hr target expansion hlower hupper hscale hd
      hzLower hzUpper).toLp
    (postKickPopulationGaussianHardCutoffCandidate d scale
      (initializationPostFirstKickTangentVector target expansion z)
      (fun x ↦ a + b * target.eval x))

theorem initializationPostFirstKickAffineTargetHardCutoffCandidateL2_coeFn_ae
    {n r : ℕ} (hr : r ≠ 0) (target : RealTrigPolynomial)
    (expansion : ℝ) {lower upper scale a b d : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper) (hscale : 0 < scale)
    (hd : 0 ≤ d) {z : InitializationCoordinate n r → ℝ}
    (hzLower : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    (hzUpper : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion upper) :
    initializationPostFirstKickAffineTargetHardCutoffCandidateL2
        (a := a) (b := b)
        hr target expansion hlower hupper hscale hd hzLower hzUpper
      =ᵐ[normalizedIntervalMeasure]
        postKickPopulationGaussianHardCutoffCandidate d scale
          (initializationPostFirstKickTangentVector target expansion z)
          (fun x ↦ a + b * target.eval x) := by
  unfold initializationPostFirstKickAffineTargetHardCutoffCandidateL2
  exact (initializationPostFirstKick_affineTargetHardCutoffCandidate_memLpTwo
    (a := a) (b := b) hr target expansion hlower hupper hscale hd
      hzLower hzUpper).coeFn_toLp

/-- The representative-level defect proved analytically is exactly `v - Cq`
for the bounded population Gaussian covariance operator. -/
theorem initializationPostFirstKickAffineTargetHardCutoffDefectL2_eq_operatorDefect
    {n r : ℕ} (hr : r ≠ 0) (target : RealTrigPolynomial)
    (expansion : ℝ) {lower upper scale a b d : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper) (hscale : 0 < scale)
    (hd : 0 ≤ d) {z : InitializationCoordinate n r → ℝ}
    (hzLower : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    (hzUpper : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion upper) :
    initializationPostFirstKickAffineTargetHardCutoffDefectL2
        (a := a) (b := b)
        hr target expansion hlower hupper hscale hd hzLower hzUpper =
      affineTargetL2 target a b -
        postKickPopulationGaussianCovarianceOperator hr
          (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)
          (initializationPostFirstKickAffineTargetHardCutoffCandidateL2
            (a := a) (b := b)
            hr target expansion hlower hupper hscale hd hzLower hzUpper) := by
  let Theta := initializationPostFirstKickHiddenCurveContinuousMap
    (r := r) target expansion z
  let q := initializationPostFirstKickAffineTargetHardCutoffCandidateL2
    (a := a) (b := b)
    hr target expansion hlower hupper hscale hd hzLower hzUpper
  let h := postKickPopulationGaussianHardCutoffCandidate d scale
    (initializationPostFirstKickTangentVector target expansion z)
    (fun x ↦ a + b * target.eval x)
  have hq : (q : ℝ → ℝ) =ᵐ[normalizedIntervalMeasure] h := by
    exact initializationPostFirstKickAffineTargetHardCutoffCandidateL2_coeFn_ae
      (a := a) (b := b)
      hr target expansion hlower hupper hscale hd hzLower hzUpper
  have haction (x : ℝ) :
      postKickPopulationGaussianCovarianceL2Action hr Theta q x =
        postKickPopulationGaussianCovarianceAction r Theta h x := by
    unfold postKickPopulationGaussianCovarianceL2Action
      postKickPopulationGaussianCovarianceAction
    apply integral_congr_ae
    filter_upwards [hq] with y hy
    rw [hy]
  apply Lp.ext
  filter_upwards
    [initializationPostFirstKickAffineTargetHardCutoffDefectL2_coeFn_ae
      (a := a) (b := b)
      hr target expansion hlower hupper hscale hd hzLower hzUpper,
     affineTargetL2_coeFn_ae target a b,
     Lp.coeFn_sub (affineTargetL2 target a b)
       (postKickPopulationGaussianCovarianceOperator hr Theta q),
     postKickPopulationGaussianCovarianceOperator_coeFn_ae hr Theta q]
      with x hdefect hv hsub hop
  rw [hdefect, hsub, Pi.sub_apply, hv, hop, haction]
  rfl

end

end MMNNTrain
