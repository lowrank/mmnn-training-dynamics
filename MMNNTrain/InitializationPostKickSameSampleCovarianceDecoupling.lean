import MMNNTrain.InitializationPostKickEmpiricalPopulationActionTransfer
import MMNNTrain.OuterCovariancePerturbation
import MMNNTrain.OuterCovarianceUpperBound

/-!
# Deterministic same-sample covariance decoupling

An adaptive test vector may depend on all initialization rows, so a
fixed-test concentration theorem cannot be applied to it directly.  The
first rigorous leave-one-out step is deterministic: replace each actual
post-kick row feature by a row-decoupled feature and pay only its rowwise
`L²` stability error.  The action estimate holds for every test vector,
including the full-sample hard-cutoff parametrix candidate.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- Rowwise `L²` replacement decouples the actual post-first-kick covariance
from an arbitrary bounded leave-one-out feature family.  The test vector may
depend on the same full initialization sample. -/
theorem norm_initializationPostFirstKickOutputFeatureCovariance_sub_rowDecoupled_apply_le
    {n r : ℕ} (hn : n ≠ 0) (target : RealTrigPolynomial) (eta : ℝ)
    (z : InitializationCoordinate n r → ℝ)
    (leaveOneOutFeature : Fin n → Lp ℝ 2 normalizedIntervalMeasure)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hleaveNorm : ∀ k, ‖leaveOneOutFeature k‖ ≤ 1)
    (hrowStability : ∀ k,
      ‖outerFeatureL2 (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1
              (decodeInitialization z).2 target.eval) eta) k -
        leaveOneOutFeature k‖ ≤ δ)
    (f : Lp ℝ 2 normalizedIntervalMeasure) :
    ‖initializationPostFirstKickOutputFeatureCovariance target eta z f -
        normalizedL2FeatureCovariance leaveOneOutFeature f‖ ≤
      2 * δ * ‖f‖ := by
  let fixed := (decodeInitialization z).1
  let post := simultaneousStep (decodeInitialization z).2
    (populationGradient (decodeInitialization z).1
      (decodeInitialization z).2 target.eval) eta
  have hactualNorm : ∀ k, ‖outerFeatureL2 fixed post k‖ ≤ 1 :=
    fun k ↦ norm_outerFeatureL2_le_one fixed post k
  have hraw := norm_normalizedL2FeatureCovariance_sub_apply_le hn
    (outerFeatureL2 fixed post) leaveOneOutFeature 1 δ
      (by norm_num) hδ hactualNorm hleaveNorm hrowStability f
  rw [initializationPostFirstKickOutputFeatureCovariance,
    normalizedOutputFeatureCovariance_eq_normalizedL2FeatureCovariance]
  simpa only [fixed, post, sub_apply, mul_one] using hraw

/-- The same deterministic decoupling specialized to the adaptive initialized
affine hard-cutoff parametrix candidate. -/
theorem norm_initializationPostFirstKick_empirical_sub_rowDecoupled_hardCutoffCandidate_le
    {n r : ℕ} (hn : n ≠ 0) (hr : r ≠ 0)
    (target : RealTrigPolynomial) (expansion : ℝ)
    {lower upper scale a b d δ : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper) (hscale : 0 < scale)
    (hd : 0 ≤ d) {z : InitializationCoordinate n r → ℝ}
    (hzLower : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    (hzUpper : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion upper)
    (leaveOneOutFeature : Fin n → Lp ℝ 2 normalizedIntervalMeasure)
    (hδ : 0 ≤ δ) (hleaveNorm : ∀ k, ‖leaveOneOutFeature k‖ ≤ 1)
    (hrowStability : ∀ k,
      ‖outerFeatureL2 (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1
              (decodeInitialization z).2 target.eval)
            (etaKick n r expansion)) k - leaveOneOutFeature k‖ ≤ δ) :
    let f := initializationPostFirstKickAffineTargetHardCutoffCandidateL2
      hr target expansion (a := a) (b := b)
        hlower hupper hscale hd hzLower hzUpper
    ‖initializationPostFirstKickOutputFeatureCovariance target
          (etaKick n r expansion) z f -
        normalizedL2FeatureCovariance leaveOneOutFeature f‖ ≤
      2 * δ * ‖f‖ := by
  dsimp only
  exact norm_initializationPostFirstKickOutputFeatureCovariance_sub_rowDecoupled_apply_le
    hn target (etaKick n r expansion) z leaveOneOutFeature hδ hleaveNorm
      hrowStability _

/-- After row decoupling, any independently obtained comparison of the
decoupled action with the Gaussian population action combines additively with
the deterministic same-sample stability cost. -/
theorem norm_initializationPostFirstKick_empirical_sub_population_hardCutoffCandidate_le_of_rowDecoupled
    {n r : ℕ} (hn : n ≠ 0) (hr : r ≠ 0)
    (target : RealTrigPolynomial) (expansion : ℝ)
    {lower upper scale a b d δ ρ : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper) (hscale : 0 < scale)
    (hd : 0 ≤ d) {z : InitializationCoordinate n r → ℝ}
    (hzLower : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    (hzUpper : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion upper)
    (leaveOneOutFeature : Fin n → Lp ℝ 2 normalizedIntervalMeasure)
    (hδ : 0 ≤ δ) (hleaveNorm : ∀ k, ‖leaveOneOutFeature k‖ ≤ 1)
    (hrowStability : ∀ k,
      ‖outerFeatureL2 (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1
              (decodeInitialization z).2 target.eval)
            (etaKick n r expansion)) k - leaveOneOutFeature k‖ ≤ δ)
    (hdecoupled :
      let f := initializationPostFirstKickAffineTargetHardCutoffCandidateL2
        hr target expansion (a := a) (b := b)
          hlower hupper hscale hd hzLower hzUpper
      ‖normalizedL2FeatureCovariance leaveOneOutFeature f -
          postKickPopulationGaussianCovarianceOperator hr
            (initializationPostFirstKickHiddenCurveContinuousMap
              target expansion z) f‖ ≤ ρ) :
    let f := initializationPostFirstKickAffineTargetHardCutoffCandidateL2
      hr target expansion (a := a) (b := b)
        hlower hupper hscale hd hzLower hzUpper
    ‖initializationPostFirstKickOutputFeatureCovariance target
          (etaKick n r expansion) z f -
        postKickPopulationGaussianCovarianceOperator hr
          (initializationPostFirstKickHiddenCurveContinuousMap
            target expansion z) f‖ ≤
      2 * δ * ‖f‖ + ρ := by
  let f := initializationPostFirstKickAffineTargetHardCutoffCandidateL2
    hr target expansion (a := a) (b := b)
      hlower hupper hscale hd hzLower hzUpper
  change ‖initializationPostFirstKickOutputFeatureCovariance target
      (etaKick n r expansion) z f -
    postKickPopulationGaussianCovarianceOperator hr
      (initializationPostFirstKickHiddenCurveContinuousMap target expansion z) f‖ ≤
    2 * δ * ‖f‖ + ρ
  change ‖normalizedL2FeatureCovariance leaveOneOutFeature f -
    postKickPopulationGaussianCovarianceOperator hr
      (initializationPostFirstKickHiddenCurveContinuousMap target expansion z) f‖ ≤ ρ
    at hdecoupled
  calc
    _ = ‖(initializationPostFirstKickOutputFeatureCovariance target
              (etaKick n r expansion) z f -
            normalizedL2FeatureCovariance leaveOneOutFeature f) +
          (normalizedL2FeatureCovariance leaveOneOutFeature f -
            postKickPopulationGaussianCovarianceOperator hr
              (initializationPostFirstKickHiddenCurveContinuousMap target expansion z) f)‖ := by
      congr 1
      module
    _ ≤ ‖initializationPostFirstKickOutputFeatureCovariance target
              (etaKick n r expansion) z f -
            normalizedL2FeatureCovariance leaveOneOutFeature f‖ +
          ‖normalizedL2FeatureCovariance leaveOneOutFeature f -
            postKickPopulationGaussianCovarianceOperator hr
              (initializationPostFirstKickHiddenCurveContinuousMap target expansion z) f‖ := by
      exact norm_add_le _ _
    _ ≤ 2 * δ *
          ‖f‖ + ρ :=
      add_le_add
        (by
          have h :=
            norm_initializationPostFirstKick_empirical_sub_rowDecoupled_hardCutoffCandidate_le
              hn hr target expansion (a := a) (b := b) hlower hupper hscale hd
                hzLower hzUpper leaveOneOutFeature hδ hleaveNorm hrowStability
          simpa only [f] using h)
        hdecoupled

end

end MMNNTrain
