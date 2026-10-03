import MMNNTrain.Initialization.EntryKick.Reference.InitializationPostKickStrictReferenceCertificate
import MMNNTrain.Model.Operators.OuterCovarianceLowerPerturbation
import MMNNTrain.Model.Operators.OuterCovariancePL

/-!
Target-local covariance-margin transport for the literal post-kick strict
reference condition.

The frozen-high reference covariance is finite rank, so the useful analytic
input is a lower bound at the post-kick residual rather than an impossible
coercivity assertion on all of `L²`.  This file performs only the deterministic
operator perturbation and population-gradient conversions.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The finite-source reference covariance selected by a strict-reference
condition at one actual initialization sample. -/
noncomputable def initializationPostFirstKickStrictReferenceCovarianceAt
    {n r : ℕ} {shell : Set (InitializationCoordinate n r → ℝ)}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      (n := n) (r := r)
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (z : InitializationCoordinate n r → ℝ) :
    Lp ℝ 2 normalizedIntervalMeasure →L[ℝ] Lp ℝ 2 normalizedIntervalMeasure :=
  finiteSourceFeatureCovariance
    (condition.referenceFeatureMap (nonAmplitudeEnvironmentTuple n r z)
      ((sourceActualCompressionStrictHighProjectionMatrix (M := M)
        (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z)))

/-- A lower covariance margin at one vector transfers from the selected
finite-source reference to the literal post-first-kick output covariance. -/
theorem InitializationPostFirstKickStrictReferenceCondition.covariance_quadratic_lower_at
    {n r : ℕ} {shell : Set (InitializationCoordinate n r → ℝ)}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      (n := n) (r := r)
      target eta M tau mu hmu shell dimensionBound covarianceError)
    {z : InitializationCoordinate n r → ℝ} (hz : z ∈ shell)
    (f : Lp ℝ 2 normalizedIntervalMeasure) (κ : ℝ)
    (hlower : κ * ‖f‖ ^ 2 ≤
      inner ℝ (initializationPostFirstKickStrictReferenceCovarianceAt condition z f) f) :
    (κ - covarianceError) * ‖f‖ ^ 2 ≤
      inner ℝ (initializationPostFirstKickOutputFeatureCovariance target eta z f) f := by
  apply quadratic_lower_at_vector_sub_opNorm
    (initializationPostFirstKickStrictReferenceCovarianceAt condition z)
    (initializationPostFirstKickOutputFeatureCovariance target eta z)
    κ covarianceError f hlower
  change ‖finiteSourceFeatureCovariance
      (condition.referenceFeatureMap (nonAmplitudeEnvironmentTuple n r z)
        ((sourceActualCompressionStrictHighProjectionMatrix (M := M)
          (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z))) -
      initializationPostFirstKickOutputFeatureCovariance target eta z‖ ≤ covarianceError
  rw [norm_sub_rev]
  exact condition.covarianceApproximation_on hz

/-- A strict-reference certificate exposes the same local covariance-margin
transfer on its literal good shell. -/
theorem InitializationPostKickStrictReferenceCertificate.covariance_quadratic_lower_at
    {n r : ℕ} {shell : Set (InitializationCoordinate n r → ℝ)}
    (certificate : InitializationPostKickStrictReferenceCertificate
      (n := n) (r := r)
      target eta M tau mu hmu shell dimensionBound covarianceError failureCharge)
    {z : InitializationCoordinate n r → ℝ} (hz : z ∈ shell)
    (f : Lp ℝ 2 normalizedIntervalMeasure) (κ : ℝ)
    (hlower : κ * ‖f‖ ^ 2 ≤
      inner ℝ
        (initializationPostFirstKickStrictReferenceCovarianceAt certificate.condition z f) f) :
    (κ - covarianceError) * ‖f‖ ^ 2 ≤
      inner ℝ (initializationPostFirstKickOutputFeatureCovariance target eta z f) f :=
  certificate.condition.covariance_quadratic_lower_at hz f κ hlower

/-- A target-local lower margin at the actual post-kick residual gives the
literal first-kick population-gradient PL inequality. -/
theorem InitializationPostFirstKickStrictReferenceCondition.populationGradientStep_pl_of_margin
    {n r : ℕ} {shell : Set (InitializationCoordinate n r → ℝ)}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      (n := n) (r := r)
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (hn : n ≠ 0) {z : InitializationCoordinate n r → ℝ} (hz : z ∈ shell) (κ : ℝ)
    (hlower : κ * ‖residualL2 (decodeInitialization z).1
      (simultaneousStep (decodeInitialization z).2
        (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
        eta)
      target.continuous_eval‖ ^ 2 ≤
      inner ℝ
        (initializationPostFirstKickStrictReferenceCovarianceAt condition z
          (residualL2 (decodeInitialization z).1
            (simultaneousStep (decodeInitialization z).2
              (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
              eta)
            target.continuous_eval))
        (residualL2 (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
            eta)
          target.continuous_eval)) :
    (n : ℝ) * (2 * (κ - covarianceError)) *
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
    (2 * (κ - covarianceError)) hn
  have hquadratic := condition.covariance_quadratic_lower_at hz
    (residualL2 (decodeInitialization z).1 parameters target.continuous_eval) κ (by
      simpa only [parameters] using hlower)
  unfold initializationPostFirstKickOutputFeatureCovariance at hquadratic
  rw [← real_inner_self_eq_norm_sq,
    residualL2_inner_self_eq_two_populationLoss
      (decodeInitialization z).1 parameters target.continuous_eval] at hquadratic
  calc
    2 * (κ - covarianceError) *
        populationLoss (decodeInitialization z).1 parameters target.eval =
        (κ - covarianceError) *
          (2 * populationLoss (decodeInitialization z).1 parameters target.eval) := by ring
    _ ≤ inner ℝ
        (normalizedOutputFeatureCovariance (decodeInitialization z).1 parameters
          (residualL2 (decodeInitialization z).1 parameters target.continuous_eval))
        (residualL2 (decodeInitialization z).1 parameters target.continuous_eval) := hquadratic

/-- The certificate form of the target-local margin directly yields the
literal post-kick PL inequality on its common good shell. -/
theorem InitializationPostKickStrictReferenceCertificate.populationGradientStep_pl_of_margin
    {n r : ℕ} {shell : Set (InitializationCoordinate n r → ℝ)}
    (certificate : InitializationPostKickStrictReferenceCertificate
      (n := n) (r := r)
      target eta M tau mu hmu shell dimensionBound covarianceError failureCharge)
    (hn : n ≠ 0) {z : InitializationCoordinate n r → ℝ} (hz : z ∈ shell) (κ : ℝ)
    (hlower : κ * ‖residualL2 (decodeInitialization z).1
      (simultaneousStep (decodeInitialization z).2
        (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
        eta)
      target.continuous_eval‖ ^ 2 ≤
      inner ℝ
        (initializationPostFirstKickStrictReferenceCovarianceAt certificate.condition z
          (residualL2 (decodeInitialization z).1
            (simultaneousStep (decodeInitialization z).2
              (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
              eta)
            target.continuous_eval))
        (residualL2 (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
            eta)
          target.continuous_eval)) :
    (n : ℝ) * (2 * (κ - covarianceError)) *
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
          target.eval) :=
  certificate.condition.populationGradientStep_pl_of_margin hn hz κ hlower

end

end MMNNTrain
