import MMNNTrain.FiniteSourceRidgeEffectiveDimension
import MMNNTrain.InitializationFrozenHighScalarContinuity
import MMNNTrain.InitializationPostKickStrictReferenceCandidate

/-!
The automatic finite-width effective-dimension installation for the literal
frozen-high strict-reference candidate.

The universal source-width bound is deliberately kept separate from the
manuscript-scale effective-dimension program.  It removes only the generic
finite-dimensional premise from the candidate constructor; it is too coarse
to supply the required polylogarithmic rate by itself.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The literal frozen-high candidate has the automatic coarse
effective-dimension bound `n`.  Joint candidate measurability and the
shellwise covariance comparison remain explicit hypotheses. -/
noncomputable def initializationPostFirstKickStrictReferenceConditionOfCandidate_of_width
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0) (eta : ℝ) (M : ℕ)
    (tau mu : ℝ) (hmu : 0 < mu) (shell : Set (InitializationCoordinate n r → ℝ))
    (covarianceError : ℝ)
    (hmeasurable : ∀ u : InitialAmplitudeEuclideanSpace n,
      Measurable (fun eh : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
        initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta eh.1 eh.2 u))
    (hcomparison : ∀ z, z ∈ shell →
      ‖initializationPostFirstKickOutputFeatureCovariance target eta z -
          initializationPostFirstKickStrictFrozenHighOutputFeatureCovariance target eta
            (nonAmplitudeEnvironmentTuple n r z)
            ((sourceActualCompressionStrictHighProjectionMatrix (M := M)
              (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z))‖ ≤
        covarianceError) :
    InitializationPostFirstKickStrictReferenceCondition target eta M tau mu hmu shell
      (n : ℝ) covarianceError :=
  initializationPostFirstKickStrictReferenceConditionOfCandidate target hn eta M tau mu hmu
    shell (n : ℝ) covarianceError hmeasurable hcomparison
    (fun e high ↦ finiteSourceRidgeEffectiveDimension_le_width
      (initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta e high) hmu)

/-- The literal frozen-high candidate has both of its standard structural
premises available without an interface assumption: its fixed-source field is
jointly measurable by compact-source `L²` lifting, and its effective dimension
is at most the source width.  The sole remaining premise is the genuine
shellwise covariance comparison. -/
noncomputable def
    initializationPostFirstKickStrictReferenceConditionOfCandidate_of_width_of_comparison
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0) (eta : ℝ) (M : ℕ)
    (tau mu : ℝ) (hmu : 0 < mu) (shell : Set (InitializationCoordinate n r → ℝ))
    (covarianceError : ℝ)
    (hcomparison : ∀ z, z ∈ shell →
      ‖initializationPostFirstKickOutputFeatureCovariance target eta z -
          initializationPostFirstKickStrictFrozenHighOutputFeatureCovariance target eta
            (nonAmplitudeEnvironmentTuple n r z)
            ((sourceActualCompressionStrictHighProjectionMatrix (M := M)
              (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z))‖ ≤
        covarianceError) :
    InitializationPostFirstKickStrictReferenceCondition target eta M tau mu hmu shell
      (n : ℝ) covarianceError :=
  initializationPostFirstKickStrictReferenceConditionOfCandidate_of_width
    target hn eta M tau mu hmu shell covarianceError
    (fun u ↦
      measurable_initializationPostFirstKickStrictReferenceCandidateFeatureMap_apply
        target eta u)
    hcomparison

end

end MMNNTrain
