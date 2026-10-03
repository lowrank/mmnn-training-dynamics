import MMNNTrain.Initialization.EntryKick.Reference.InitializationPostKickStrictReferenceCandidate

/-!
The finite Euclidean source map of the literal post-first-kick output
covariance.

This file gives the actual one-kick network, at a full initialization sample,
the same finite-source representation already used for frozen-high reference
networks.  The resulting resolvent identities are exact Hilbert-space algebra;
they make no target approximation, shell comparison, or probabilistic claim.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The normalized output-feature Euclidean synthesis map at the literal
post-first-kick parameters based at `z`. -/
noncomputable def initializationPostFirstKickOutputFeatureEuclideanSynthesis
    (target : RealTrigPolynomial) {n r : ℕ} (eta : ℝ)
    (z : InitializationCoordinate n r → ℝ) :
    InitialAmplitudeEuclideanSpace n →L[ℝ] Lp ℝ 2 normalizedIntervalMeasure :=
  normalizedOutputFeatureEuclideanSynthesis (decodeInitialization z).1
    (simultaneousStep (decodeInitialization z).2
      (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
      eta)

/-- Expanding the literal post-kick source map gives its normalized output
feature synthesis formula. -/
theorem initializationPostFirstKickOutputFeatureEuclideanSynthesis_apply
    (target : RealTrigPolynomial) {n r : ℕ} (eta : ℝ)
    (z : InitializationCoordinate n r → ℝ) (xi : InitialAmplitudeEuclideanSpace n) :
    initializationPostFirstKickOutputFeatureEuclideanSynthesis target eta z xi =
      (Real.sqrt (n : ℝ))⁻¹ • outerFeatureSynthesis (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
          eta)
        (EuclideanSpace.equiv (Fin n) ℝ xi) :=
  normalizedOutputFeatureEuclideanSynthesis_apply _ _ _

/-- At positive width, the finite source covariance of the literal post-kick
synthesis map is exactly the literal post-kick output-feature covariance. -/
theorem finiteSourceFeatureCovariance_initializationPostFirstKickOutputFeatureEuclideanSynthesis
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0) (eta : ℝ)
    (z : InitializationCoordinate n r → ℝ) :
    finiteSourceFeatureCovariance
      (initializationPostFirstKickOutputFeatureEuclideanSynthesis target eta z) =
      initializationPostFirstKickOutputFeatureCovariance target eta z :=
  finiteSourceFeatureCovariance_normalizedOutputFeatureEuclideanSynthesis hn _ _

/-- The positive ridge shift of the literal post-kick output covariance,
represented by its finite Euclidean source map. -/
noncomputable def initializationPostFirstKickOutputFeatureCovarianceRidgeShift
    (target : RealTrigPolynomial) {n r : ℕ} (eta : ℝ)
    (z : InitializationCoordinate n r → ℝ) (mu : ℝ) :
    Lp ℝ 2 normalizedIntervalMeasure →L[ℝ] Lp ℝ 2 normalizedIntervalMeasure :=
  finiteRankCovarianceShift
    (initializationPostFirstKickOutputFeatureEuclideanSynthesis target eta z) mu

/-- At positive width, the finite-source ridge shift is the literal post-kick
covariance plus the positive scalar ridge. -/
theorem initializationPostFirstKickOutputFeatureCovarianceRidgeShift_eq
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0) (eta : ℝ)
    (z : InitializationCoordinate n r → ℝ) (mu : ℝ) :
    initializationPostFirstKickOutputFeatureCovarianceRidgeShift target eta z mu =
      initializationPostFirstKickOutputFeatureCovariance target eta z +
        mu • ContinuousLinearMap.id ℝ (Lp ℝ 2 normalizedIntervalMeasure) := by
  change finiteSourceFeatureCovariance
      (initializationPostFirstKickOutputFeatureEuclideanSynthesis target eta z) +
        mu • ContinuousLinearMap.id ℝ (Lp ℝ 2 normalizedIntervalMeasure) = _
  rw [finiteSourceFeatureCovariance_initializationPostFirstKickOutputFeatureEuclideanSynthesis
    target hn]

/-- The exact positive-ridge resolvent of the literal post-kick output
covariance, represented through its finite Euclidean source map. -/
noncomputable def initializationPostFirstKickOutputFeatureCovarianceRidgeResolvent
    (target : RealTrigPolynomial) {n r : ℕ} (eta : ℝ)
    (z : InitializationCoordinate n r → ℝ) (mu : ℝ) (hmu : 0 < mu) :
    Lp ℝ 2 normalizedIntervalMeasure →L[ℝ] Lp ℝ 2 normalizedIntervalMeasure :=
  finiteRankCovarianceResolvent
    (initializationPostFirstKickOutputFeatureEuclideanSynthesis target eta z) mu hmu

/-- The literal post-kick ridge shift times its finite-source resolvent is
the identity. -/
theorem initializationPostFirstKickOutputFeatureCovarianceRidgeShift_mul_resolvent
    (target : RealTrigPolynomial) {n r : ℕ} (eta : ℝ)
    (z : InitializationCoordinate n r → ℝ) {mu : ℝ} (hmu : 0 < mu) :
    initializationPostFirstKickOutputFeatureCovarianceRidgeShift target eta z mu *
      initializationPostFirstKickOutputFeatureCovarianceRidgeResolvent target eta z mu hmu = 1 :=
  finiteRankCovarianceShift_mul_resolvent
    (initializationPostFirstKickOutputFeatureEuclideanSynthesis target eta z) hmu

/-- The post-kick covariance resolvent has the exact finite-source Gram
Woodbury form. -/
theorem initializationPostFirstKickOutputFeatureCovarianceRidgeResolvent_eq_Woodbury
    (target : RealTrigPolynomial) {n r : ℕ} (eta : ℝ)
    (z : InitializationCoordinate n r → ℝ) {mu : ℝ} (hmu : 0 < mu) :
    initializationPostFirstKickOutputFeatureCovarianceRidgeResolvent target eta z mu hmu =
      finiteRankCovarianceResolventWoodbury
        (initializationPostFirstKickOutputFeatureEuclideanSynthesis target eta z) mu hmu :=
  finiteRankCovarianceResolvent_eq_Woodbury
    (initializationPostFirstKickOutputFeatureEuclideanSynthesis target eta z) hmu

end

end MMNNTrain
