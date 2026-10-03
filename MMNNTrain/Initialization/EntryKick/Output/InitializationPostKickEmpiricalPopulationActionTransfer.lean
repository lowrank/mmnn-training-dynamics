import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianConcreteOperatorParametrix
import MMNNTrain.Initialization.EntryKick.Output.InitializationActualPostKickStrictSplitBridge

/-!
# Empirical-to-population action transfer after the first kick

The literal empirical covariance is the normalized finite-rank output-feature
operator after the first kick.  This file places the initialized hard-cutoff
parametrix in source `L²`, identifies the Gaussian operator action with the
literal kernel integral almost everywhere, and records the exact deterministic
operator-discrepancy bound for their actions.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- On the initialized hard-cutoff candidate, the population Gaussian
operator is represented almost everywhere by the literal kernel action. -/
theorem initializationPostFirstKick_populationGaussianOperator_candidate_coeFn_ae
    {n r : ℕ} (hr : r ≠ 0) (target : RealTrigPolynomial)
    (expansion : ℝ) {lower upper scale a b d : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper) (hscale : 0 < scale)
    (hd : 0 ≤ d) {z : InitializationCoordinate n r → ℝ}
    (hzLower : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    (hzUpper : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion upper) :
    postKickPopulationGaussianCovarianceOperator hr
        (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)
        (initializationPostFirstKickAffineTargetHardCutoffCandidateL2
          hr target expansion (a := a) (b := b)
            hlower hupper hscale hd hzLower hzUpper) =ᵐ[
          normalizedIntervalMeasure]
      postKickPopulationGaussianCovarianceAction r
        (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)
        (postKickPopulationGaussianHardCutoffCandidate d scale
          (initializationPostFirstKickTangentVector target expansion z)
          (fun x ↦ a + b * target.eval x)) := by
  let Theta := initializationPostFirstKickHiddenCurveContinuousMap
    (r := r) target expansion z
  let f := initializationPostFirstKickAffineTargetHardCutoffCandidateL2
    hr target expansion (a := a) (b := b)
      hlower hupper hscale hd hzLower hzUpper
  let h := postKickPopulationGaussianHardCutoffCandidate d scale
    (initializationPostFirstKickTangentVector target expansion z)
    (fun x ↦ a + b * target.eval x)
  have hfh : f =ᵐ[normalizedIntervalMeasure] h :=
    initializationPostFirstKickAffineTargetHardCutoffCandidateL2_coeFn_ae
      hr target expansion (a := a) (b := b)
        hlower hupper hscale hd hzLower hzUpper
  have hpoint : postKickPopulationGaussianCovarianceL2Action hr Theta f =
      postKickPopulationGaussianCovarianceAction r Theta h := by
    funext x
    unfold postKickPopulationGaussianCovarianceL2Action
      postKickPopulationGaussianCovarianceAction
    apply integral_congr_ae
    filter_upwards [hfh] with y hy
    rw [hy]
  change postKickPopulationGaussianCovarianceOperator hr Theta f =ᵐ[
    normalizedIntervalMeasure] postKickPopulationGaussianCovarianceAction r Theta h
  rw [← hpoint]
  exact postKickPopulationGaussianCovarianceOperator_coeFn_ae hr Theta f

/-- The empirical/population action difference is controlled by the literal
operator-norm discrepancy, with no additional analytic premise. -/
theorem norm_initializationPostFirstKick_empirical_sub_population_action_le
    {n r : ℕ} (hr : r ≠ 0) (target : RealTrigPolynomial)
    (expansion : ℝ) {lower upper scale a b d : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper) (hscale : 0 < scale)
    (hd : 0 ≤ d) {z : InitializationCoordinate n r → ℝ}
    (hzLower : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    (hzUpper : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion upper) :
    let f := initializationPostFirstKickAffineTargetHardCutoffCandidateL2
      hr target expansion (a := a) (b := b)
        hlower hupper hscale hd hzLower hzUpper
    let empirical := initializationPostFirstKickOutputFeatureCovariance target
      (etaKick n r expansion) z
    let population := postKickPopulationGaussianCovarianceOperator hr
      (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)
    ‖empirical f - population f‖ ≤ ‖empirical - population‖ * ‖f‖ := by
  dsimp only
  rw [← sub_apply]
  exact (initializationPostFirstKickOutputFeatureCovariance target
    (etaKick n r expansion) z -
      postKickPopulationGaussianCovarianceOperator hr
        (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)).le_opNorm _

end

end MMNNTrain
