import MMNNTrain.InitializationOutputCovarianceNorm
import MMNNTrain.OperatorQuadraticNearbyVector
import MMNNTrain.TargetHighGramCovarianceTransfer

/-!
The exact low-spectral-residual interface for initialized output covariance.
It combines the target-coordinate high-Gram reduction with the deterministic
nearby-vector loss, while leaving the residual-to-target distance unproved.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

namespace RealTrigPolynomial

/-- A target-space high-Gram lower form gives a lower bound for the actual
initialized covariance at any nearby residual vector. -/
theorem normalizedOutputFeatureCovariance_quadratic_lower_near_target_of_directTaylorHighTargetGram
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0)
    (z : InitializationCoordinate n r → ℝ) (M : ℕ) {δ τ κ : ℝ}
    (hδ : ‖sourceInitialAmplitudeDirectTaylorEuclideanError
      (nonAmplitudeEnvironmentTuple n r z) M‖ ≤ δ) (hτ : 0 < τ)
    (hmatrix : ∀ a : Fin 2 → ℝ,
      κ * (a 0 ^ 2 + a 1 ^ 2 * target.centeredTargetL2Energy) ≤
        dotProduct a (Matrix.mulVec
          (target.directTaylorHighTargetGram (nonAmplitudeEnvironmentTuple n r z) M τ) a))
    (f g : Lp ℝ 2 normalizedIntervalMeasure) (hg : g ∈ target.targetL2Subspace) :
    (κ - (2 * (δ + τ) + (δ + τ) ^ 2)) * ‖g‖ ^ 2 -
        2 * ‖g‖ * ‖f - g‖ ≤
      inner ℝ (normalizedOutputFeatureCovariance (decodeInitialization z).1
        (decodeInitialization z).2 f) f := by
  apply quadratic_lower_of_nearby_vector
    (normalizedOutputFeatureCovariance (decodeInitialization z).1
      (decodeInitialization z).2)
    (normalizedOutputFeatureCovariance_isSelfAdjoint _ _)
    (normalizedOutputFeatureCovariance_quadratic_nonneg _ _)
    (opNorm_normalizedOutputFeatureCovariance_le_one_of_initialization hn z)
    (κ - (2 * (δ + τ) + (δ + τ) ^ 2)) f g
  exact target.normalizedOutputFeatureCovariance_quadratic_lower_on_target_of_directTaylorHighTargetGram
    hn z M hδ hτ hmatrix g hg

/-- The preceding lower form specialized to the canonical orthogonal target
projection.  The displayed distance is the exact remaining low-spectral-
residual quantity; this theorem does not bound it. -/
theorem normalizedOutputFeatureCovariance_quadratic_lower_of_targetProjection_and_directTaylorHighTargetGram
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0)
    (z : InitializationCoordinate n r → ℝ) (M : ℕ) {δ τ κ : ℝ}
    (hδ : ‖sourceInitialAmplitudeDirectTaylorEuclideanError
      (nonAmplitudeEnvironmentTuple n r z) M‖ ≤ δ) (hτ : 0 < τ)
    (hmatrix : ∀ a : Fin 2 → ℝ,
      κ * (a 0 ^ 2 + a 1 ^ 2 * target.centeredTargetL2Energy) ≤
        dotProduct a (Matrix.mulVec
          (target.directTaylorHighTargetGram (nonAmplitudeEnvironmentTuple n r z) M τ) a))
    (f : Lp ℝ 2 normalizedIntervalMeasure) :
    (κ - (2 * (δ + τ) + (δ + τ) ^ 2)) * ‖target.targetL2StarProjection f‖ ^ 2 -
        2 * ‖target.targetL2StarProjection f‖ *
          ‖f - target.targetL2StarProjection f‖ ≤
      inner ℝ (normalizedOutputFeatureCovariance (decodeInitialization z).1
        (decodeInitialization z).2 f) f := by
  apply target.normalizedOutputFeatureCovariance_quadratic_lower_near_target_of_directTaylorHighTargetGram
    hn z M hδ hτ hmatrix f (target.targetL2StarProjection f)
  rw [← target.range_targetL2StarProjection]
  exact ⟨f, rfl⟩

end RealTrigPolynomial

end

end MMNNTrain
