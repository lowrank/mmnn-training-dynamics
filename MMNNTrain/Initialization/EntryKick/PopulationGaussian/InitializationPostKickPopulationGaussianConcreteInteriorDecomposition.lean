import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianHardCutoffIntervalIntegrable

/-!
# Exact initialized interior decomposition

This discharges all interval-integrability premises in the nonlinear
local-window-plus-tails identity for the literal initialized affine-target
hard-cutoff parametrix.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped Interval

noncomputable section

theorem initializationPostFirstKick_affineHardCutoffAction_eq_local_add_tails
    {n r : ℕ} (hr : r ≠ 0) (target : RealTrigPolynomial)
    (expansion : ℝ) {lower upper scale U x a b d : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper) (hscale : 0 < scale)
    (hU : 0 ≤ U) (hd : 0 ≤ d)
    {z : InitializationCoordinate n r → ℝ}
    (hzLower : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    (hzUpper : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion upper) :
    let Theta := initializationPostFirstKickHiddenCurveContinuousMap
      (r := r) target expansion z
    let tangent := initializationPostFirstKickTangentVector target expansion z
    let v : ℝ → ℝ := fun y ↦ a + b * target.eval y
    let F := initializationPostFirstKickAffineHardCutoffRescaledIntegrand
      target expansion z d scale a b x
    postKickPopulationGaussianCovarianceAction r Theta
        (postKickPopulationGaussianHardCutoffCandidate d scale tangent v) x =
      (1 / 4 : ℝ) *
        ((∫ u in Icc (-U) U, F u) +
          ((∫ u in scale * (-1 - x)..(-U), F u) +
            ∫ u in U..scale * (1 - x), F u)) := by
  dsimp only
  obtain ⟨hleft, hlocal, hright⟩ :=
    initializationPostFirstKickAffineHardCutoffRescaledIntegrand_threeIntervals
      hr target expansion hlower hupper hscale hd hzLower hzUpper
      (x := x) (U := U) (d := d) (scale := scale) (a := a) (b := b)
  exact postKickPopulationGaussianCovarianceAction_hardCutoff_eq_local_add_tails
    (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)
    (initializationPostFirstKickTangentVector target expansion z)
    (fun y ↦ a + b * target.eval y) d x scale U hscale hU
    hleft hlocal hright

end

end MMNNTrain
