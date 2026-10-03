import MMNNTrain.Initialization.EntryKick.Covariance.InitializationPostKickStrictReferenceRidgeTransfer
import MMNNTrain.Model.Operators.PositiveRidgeFiniteRankBridge
import MMNNTrain.Model.Operators.OuterCovariancePL

/-!
The rational low-filter consequence of the literal strict-reference ridge
comparison.

This replaces the manuscript's sharp low spectral selector by the exact
finite-rank filter `mu * (C + mu I)^(-1)`.  The reference reconstruction
controls its low part, while a relative low-filter estimate gives a genuine
post-kick output-covariance lower bound and hence a first-step PL inequality.
The analytic construction of the reconstruction and of the relative filter
estimate remains explicit.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The literal rational low filter of the post-first-kick output covariance. -/
noncomputable def initializationPostFirstKickOutputRidgeLowFilter
    (target : RealTrigPolynomial) {n r : ℕ} (eta : ℝ)
    (z : InitializationCoordinate n r → ℝ) {mu : ℝ} (hmu : 0 < mu) :
    Lp ℝ 2 normalizedIntervalMeasure →L[ℝ] Lp ℝ 2 normalizedIntervalMeasure :=
  finiteRankCovarianceRidgeLowFilter
    (initializationPostFirstKickOutputFeatureEuclideanSynthesis target eta z) hmu

/-- A reference reconstruction controls the rational low-filtered component
of the literal post-kick residual vector. -/
theorem InitializationPostFirstKickStrictReferenceCondition.sq_norm_outputRidgeLowFilter_le_of_reference_reconstruction
    {n r : ℕ} {shell : Set (InitializationCoordinate n r → ℝ)}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      (n := n) (r := r)
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (hn : n ≠ 0) {z : InitializationCoordinate n r → ℝ} (hz : z ∈ shell)
    (hsmall : covarianceError ≤ mu / 2)
    (v h remainder : Lp ℝ 2 normalizedIntervalMeasure)
    (hreconstruct : v = initializationPostFirstKickStrictReferenceCovarianceAt condition z h +
      remainder) :
    ‖initializationPostFirstKickOutputRidgeLowFilter target eta z hmu v‖ ^ 2 ≤
      2 * mu * ‖h‖ * (‖v‖ + ‖remainder‖) + 4 * ‖remainder‖ ^ 2 := by
  calc
    ‖initializationPostFirstKickOutputRidgeLowFilter target eta z hmu v‖ ^ 2 ≤
        mu * inner ℝ
          (initializationPostFirstKickOutputFeatureCovarianceRidgeResolvent
            target eta z mu hmu v) v := by
      exact sq_norm_finiteRankCovarianceRidgeLowFilter_le_resolvent_quadratic
        (initializationPostFirstKickOutputFeatureEuclideanSynthesis target eta z) hmu v
    _ ≤ 2 * mu * ‖h‖ * (‖v‖ + ‖remainder‖) + 4 * ‖remainder‖ ^ 2 :=
      condition.outputRidgeResolvent_quadratic_le_of_reference_reconstruction
        hn hz hsmall v h remainder hreconstruct

/-- A relative rational-low-filter bound gives a lower quadratic form for
the literal post-kick output covariance. -/
theorem initializationPostFirstKickOutputFeatureCovariance_quadratic_lower_of_ridgeLowFilter
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0) (eta : ℝ)
    (z : InitializationCoordinate n r → ℝ) {mu delta : ℝ} (hmu : 0 < mu)
    (hdelta_nonneg : 0 ≤ delta) (hdelta : delta ≤ 1)
    (f : Lp ℝ 2 normalizedIntervalMeasure)
    (hlow : ‖initializationPostFirstKickOutputRidgeLowFilter target eta z hmu f‖ ≤
      delta * ‖f‖) :
    mu * (1 - delta) ^ 2 * ‖f‖ ^ 2 ≤
      inner ℝ (initializationPostFirstKickOutputFeatureCovariance target eta z f) f := by
  let T := initializationPostFirstKickOutputFeatureEuclideanSynthesis target eta z
  have hpositive : ∀ g : Lp ℝ 2 normalizedIntervalMeasure,
      0 ≤ inner ℝ (finiteSourceFeatureCovariance T g) g :=
    finiteSourceFeatureCovariance_quadratic_nonneg T
  have hself : IsSelfAdjoint (finiteSourceFeatureCovariance T) := by
    change IsSelfAdjoint (T.comp (ContinuousLinearMap.adjoint T))
    exact (ContinuousLinearMap.isPositive_self_comp_adjoint T).isSelfAdjoint
  have hlow' : ‖positiveRidgeLowFilter (finiteSourceFeatureCovariance T) hpositive hmu f‖ ≤
      delta * ‖f‖ := by
    change ‖finiteRankCovarianceRidgeLowFilter T hmu f‖ ≤ delta * ‖f‖ at hlow
    rw [finiteRankCovarianceRidgeLowFilter_eq_positiveRidgeLowFilter T hpositive hmu] at hlow
    exact hlow
  have hcoercive := positiveRidgeLowFilter_relative_complement_coercive
    (finiteSourceFeatureCovariance T) hself hpositive hmu hdelta_nonneg hdelta f hlow'
  change mu * (1 - delta) ^ 2 * ‖f‖ ^ 2 ≤
    inner ℝ (finiteSourceFeatureCovariance
      (initializationPostFirstKickOutputFeatureEuclideanSynthesis target eta z) f) f at hcoercive
  rw [finiteSourceFeatureCovariance_initializationPostFirstKickOutputFeatureEuclideanSynthesis
    target hn] at hcoercive
  exact hcoercive

/-- At the exact post-kick residual, a relative rational-low-filter bound
supplies the literal first-kick output-covariance PL inequality. -/
theorem initializationPostFirstKick_populationGradientStep_pl_of_ridgeLowFilter
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0) (eta : ℝ)
    (z : InitializationCoordinate n r → ℝ) {mu delta : ℝ} (hmu : 0 < mu)
    (hdelta_nonneg : 0 ≤ delta) (hdelta : delta ≤ 1)
    (hlow : ‖initializationPostFirstKickOutputRidgeLowFilter target eta z hmu
      (residualL2 (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
          eta)
        target.continuous_eval)‖ ≤
      delta * ‖residualL2 (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
          eta)
        target.continuous_eval‖) :
    (n : ℝ) * (2 * mu * (1 - delta) ^ 2) *
        populationLoss (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
            eta)
          target.eval ≤
      trainableNormSq
        (populationGradient (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
            eta)
          target.eval) := by
  let parameters := simultaneousStep (decodeInitialization z).2
    (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval) eta
  apply populationGradient_pl_of_normalizedOutputFeatureCovariance_energy_lower
    (decodeInitialization z).1 parameters target.continuous_eval
    (2 * mu * (1 - delta) ^ 2) hn
  have hquadratic :=
    initializationPostFirstKickOutputFeatureCovariance_quadratic_lower_of_ridgeLowFilter
      target hn eta z hmu hdelta_nonneg hdelta
      (residualL2 (decodeInitialization z).1 parameters target.continuous_eval) (by
        simpa only [parameters] using hlow)
  unfold initializationPostFirstKickOutputFeatureCovariance at hquadratic
  rw [← real_inner_self_eq_norm_sq,
    residualL2_inner_self_eq_two_populationLoss
      (decodeInitialization z).1 parameters target.continuous_eval] at hquadratic
  calc
    2 * mu * (1 - delta) ^ 2 * populationLoss (decodeInitialization z).1 parameters target.eval =
        mu * (1 - delta) ^ 2 *
          (2 * populationLoss (decodeInitialization z).1 parameters target.eval) := by ring
    _ ≤ inner ℝ
        (normalizedOutputFeatureCovariance (decodeInitialization z).1 parameters
          (residualL2 (decodeInitialization z).1 parameters target.continuous_eval))
        (residualL2 (decodeInitialization z).1 parameters target.continuous_eval) := hquadratic

end

end MMNNTrain
