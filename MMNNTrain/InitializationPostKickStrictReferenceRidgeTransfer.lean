import MMNNTrain.InitializationPostKickActualFeatureMap
import MMNNTrain.InitializationPostKickStrictReferenceCovarianceMargin
import MMNNTrain.EmpiricalPopulationRidgeOrder
import MMNNTrain.FiniteRankCovarianceRidgeEnergy

/-!
The exact ridge comparison from a strict frozen reference to the literal
post-first-kick covariance.

The shell covariance comparison already present in a strict-reference
condition is enough to order the two positive ridge resolvents.  Thus a
target reconstruction for the reference covariance transfers directly to the
actual post-kick covariance.  This is deterministic finite-rank algebra: it
does not construct the required frozen-high target parametrix or estimate its
failure probability.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The finite source feature map selected by a strict-reference condition at
one literal initialization sample. -/
noncomputable def initializationPostFirstKickStrictReferenceFeatureMapAt
    {n r : ℕ} {shell : Set (InitializationCoordinate n r → ℝ)}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      (n := n) (r := r)
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (z : InitializationCoordinate n r → ℝ) :
    InitialAmplitudeEuclideanSpace n →L[ℝ] Lp ℝ 2 normalizedIntervalMeasure :=
  condition.referenceFeatureMap (nonAmplitudeEnvironmentTuple n r z)
    ((sourceActualCompressionStrictHighProjectionMatrix (M := M)
      (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z))

/-- Its finite-source covariance is the reference covariance previously
selected at that sample. -/
theorem finiteSourceFeatureCovariance_initializationPostFirstKickStrictReferenceFeatureMapAt
    {n r : ℕ} {shell : Set (InitializationCoordinate n r → ℝ)}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      (n := n) (r := r)
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (z : InitializationCoordinate n r → ℝ) :
    finiteSourceFeatureCovariance
        (initializationPostFirstKickStrictReferenceFeatureMapAt condition z) =
      initializationPostFirstKickStrictReferenceCovarianceAt condition z :=
  rfl

/-- On its stated shell, the literal post-kick and selected finite-source
covariances have the exact error bound furnished by the condition. -/
theorem InitializationPostFirstKickStrictReferenceCondition.covarianceApproximation_featureMapAt
    {n r : ℕ} {shell : Set (InitializationCoordinate n r → ℝ)}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      (n := n) (r := r)
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (hn : n ≠ 0) {z : InitializationCoordinate n r → ℝ} (hz : z ∈ shell) :
    ‖finiteSourceFeatureCovariance
        (initializationPostFirstKickOutputFeatureEuclideanSynthesis target eta z) -
      finiteSourceFeatureCovariance
        (initializationPostFirstKickStrictReferenceFeatureMapAt condition z)‖ ≤
      covarianceError := by
  rw [finiteSourceFeatureCovariance_initializationPostFirstKickOutputFeatureEuclideanSynthesis
    target hn]
  exact condition.covarianceApproximation_on hz

/-- A strict-reference covariance comparison of size at most `mu / 2`
orders the literal post-kick ridge resolvent by the half-ridge resolvent of
the selected reference feature map. -/
theorem InitializationPostFirstKickStrictReferenceCondition.outputRidgeResolvent_quadratic_le_referenceHalf
    {n r : ℕ} {shell : Set (InitializationCoordinate n r → ℝ)}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      (n := n) (r := r)
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (hn : n ≠ 0) {z : InitializationCoordinate n r → ℝ} (hz : z ∈ shell)
    (hsmall : covarianceError ≤ mu / 2)
    (f : Lp ℝ 2 normalizedIntervalMeasure) :
    inner ℝ
        (initializationPostFirstKickOutputFeatureCovarianceRidgeResolvent target eta z mu hmu f) f ≤
      inner ℝ
        (finiteRankCovarianceResolvent
          (initializationPostFirstKickStrictReferenceFeatureMapAt condition z)
          (mu / 2) (by linarith) f) f := by
  let actual := initializationPostFirstKickOutputFeatureEuclideanSynthesis target eta z
  let reference := initializationPostFirstKickStrictReferenceFeatureMapAt condition z
  have hhalf : 0 < mu / 2 := by linarith
  have herror : ‖finiteSourceFeatureCovariance actual -
      finiteSourceFeatureCovariance reference‖ ≤ covarianceError := by
    simpa only [actual, reference] using
      condition.covarianceApproximation_featureMapAt hn hz
  change inner ℝ (finiteRankCovarianceResolvent actual mu hmu f) f ≤
    inner ℝ (finiteRankCovarianceResolvent reference (mu / 2) hhalf f) f
  apply empirical_resolvent_quadratic_order_of_shift_order
    (finiteRankCovarianceShift reference (mu / 2))
    (finiteRankCovarianceShift actual mu)
    (finiteRankCovarianceResolvent reference (mu / 2) hhalf)
    (finiteRankCovarianceResolvent actual mu hmu)
  · exact finiteRankCovarianceShift_isSelfAdjoint reference (mu / 2)
  · intro u
    exact (mul_nonneg hhalf.le (sq_nonneg _)).trans
      (finiteRankCovarianceShift_quadratic_lower reference (mu / 2) u)
  · intro u
    simpa only [finiteRankCovarianceShift, finiteSourceFeatureCovariance, add_apply,
      smul_apply, ContinuousLinearMap.id_apply, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq] using
      quadratic_ridge_shift_order_of_opNorm_sub_le
        (finiteSourceFeatureCovariance actual) (finiteSourceFeatureCovariance reference)
        herror hsmall u
  · exact finiteRankCovarianceShift_mul_resolvent reference hhalf
  · exact finiteRankCovarianceShift_mul_resolvent actual hmu

/-- A concrete target reconstruction by the selected strict reference bounds
the literal post-kick ridge energy.  The reconstruction is exactly the
remaining population-parametrix input from the manuscript. -/
theorem InitializationPostFirstKickStrictReferenceCondition.outputRidgeResolvent_quadratic_le_of_reference_reconstruction
    {n r : ℕ} {shell : Set (InitializationCoordinate n r → ℝ)}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      (n := n) (r := r)
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (hn : n ≠ 0) {z : InitializationCoordinate n r → ℝ} (hz : z ∈ shell)
    (hsmall : covarianceError ≤ mu / 2)
    (v h remainder : Lp ℝ 2 normalizedIntervalMeasure)
    (hreconstruct : v = initializationPostFirstKickStrictReferenceCovarianceAt condition z h +
      remainder) :
    mu * inner ℝ
        (initializationPostFirstKickOutputFeatureCovarianceRidgeResolvent target eta z mu hmu v)
        v ≤ 2 * mu * ‖h‖ * (‖v‖ + ‖remainder‖) + 4 * ‖remainder‖ ^ 2 := by
  let reference := initializationPostFirstKickStrictReferenceFeatureMapAt condition z
  have hhalf : 0 < mu / 2 := by linarith
  have hreconstruct' : v = reference (ContinuousLinearMap.adjoint reference h) + remainder := by
    simpa only [reference, initializationPostFirstKickStrictReferenceFeatureMapAt,
      initializationPostFirstKickStrictReferenceCovarianceAt,
      finiteSourceFeatureCovariance, ContinuousLinearMap.comp_apply] using hreconstruct
  calc
    mu * inner ℝ
        (initializationPostFirstKickOutputFeatureCovarianceRidgeResolvent target eta z mu hmu v)
        v ≤ mu * inner ℝ (finiteRankCovarianceResolvent reference (mu / 2) hhalf v) v := by
      exact mul_le_mul_of_nonneg_left
        (condition.outputRidgeResolvent_quadratic_le_referenceHalf hn hz hsmall v) hmu.le
    _ ≤ 2 * mu * ‖h‖ * (‖v‖ + ‖remainder‖) + 4 * ‖remainder‖ ^ 2 :=
      finiteRankCovarianceHalfRidgeResolvent_quadratic_le_of_reconstruction
        reference hmu v h remainder hreconstruct'

end

end MMNNTrain
