import MMNNTrain.Model.Target.TargetHighGramCoordinates

/-!
Transfer of the finite target-coordinate lower form for the direct-Taylor
high Gram to the actual initialized output covariance.  The matrix lower form
remains an explicit analytic hypothesis.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

namespace RealTrigPolynomial

/-- On the target subspace, a weighted lower bound for the direct-Taylor
high target Gram transfers to the actual initialized covariance with the
explicit direct-Taylor covariance loss. -/
theorem normalizedOutputFeatureCovariance_quadratic_lower_on_target_of_directTaylorHighTargetGram
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0)
    (z : InitializationCoordinate n r → ℝ) (M : ℕ) {δ τ κ : ℝ}
    (hδ : ‖sourceInitialAmplitudeDirectTaylorEuclideanError
      (nonAmplitudeEnvironmentTuple n r z) M‖ ≤ δ) (hτ : 0 < τ)
    (hmatrix : ∀ a : Fin 2 → ℝ,
      κ * (a 0 ^ 2 + a 1 ^ 2 * target.centeredTargetL2Energy) ≤
        dotProduct a (Matrix.mulVec
          (target.directTaylorHighTargetGram (nonAmplitudeEnvironmentTuple n r z) M τ) a))
    (f : Lp ℝ 2 normalizedIntervalMeasure) (hf : f ∈ target.targetL2Subspace) :
    (κ - (2 * (δ + τ) + (δ + τ) ^ 2)) * ‖f‖ ^ 2 ≤
      inner ℝ (normalizedOutputFeatureCovariance (decodeInitialization z).1
        (decodeInitialization z).2 f) f := by
  have hhigh : κ * ‖f‖ ^ 2 ≤
      inner ℝ
        (sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighCovariance
          (nonAmplitudeEnvironmentTuple n r z) M τ f) f :=
    target.directTaylorHighCovariance_quadratic_lower_on_target_of_matrix
      (nonAmplitudeEnvironmentTuple n r z) M τ κ hmatrix f hf
  have hperturb :
      ‖sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighCovariance
          (nonAmplitudeEnvironmentTuple n r z) M τ -
        normalizedOutputFeatureCovariance (decodeInitialization z).1
          (decodeInitialization z).2‖ ≤
        2 * (δ + τ) + (δ + τ) ^ 2 := by
    rw [show sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighCovariance
        (nonAmplitudeEnvironmentTuple n r z) M τ -
        normalizedOutputFeatureCovariance (decodeInitialization z).1
          (decodeInitialization z).2 =
        -(normalizedOutputFeatureCovariance (decodeInitialization z).1
          (decodeInitialization z).2 -
          sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighCovariance
            (nonAmplitudeEnvironmentTuple n r z) M τ) by module, norm_neg]
    exact
      opNorm_normalizedOutputFeatureCovariance_sub_directTaylorHighCovariance_le_of_initialization
        hn z M hδ hτ
  have herror :
      inner ℝ
          (sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighCovariance
            (nonAmplitudeEnvironmentTuple n r z) M τ f) f -
        inner ℝ (normalizedOutputFeatureCovariance (decodeInitialization z).1
          (decodeInitialization z).2 f) f ≤
        (2 * (δ + τ) + (δ + τ) ^ 2) * ‖f‖ ^ 2 := by
    calc
      inner ℝ
          (sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighCovariance
            (nonAmplitudeEnvironmentTuple n r z) M τ f) f -
          inner ℝ (normalizedOutputFeatureCovariance (decodeInitialization z).1
            (decodeInitialization z).2 f) f =
          inner ℝ
            ((sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighCovariance
              (nonAmplitudeEnvironmentTuple n r z) M τ -
              normalizedOutputFeatureCovariance (decodeInitialization z).1
                (decodeInitialization z).2) f) f := by
            rw [sub_apply, inner_sub_left]
      _ ≤ ‖(sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighCovariance
            (nonAmplitudeEnvironmentTuple n r z) M τ -
            normalizedOutputFeatureCovariance (decodeInitialization z).1
              (decodeInitialization z).2) f‖ * ‖f‖ := real_inner_le_norm _ _
      _ ≤ (‖sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighCovariance
            (nonAmplitudeEnvironmentTuple n r z) M τ -
            normalizedOutputFeatureCovariance (decodeInitialization z).1
              (decodeInitialization z).2‖ * ‖f‖) * ‖f‖ := by
            gcongr
            exact (sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighCovariance
              (nonAmplitudeEnvironmentTuple n r z) M τ -
              normalizedOutputFeatureCovariance (decodeInitialization z).1
                (decodeInitialization z).2).le_opNorm f
      _ ≤ (2 * (δ + τ) + (δ + τ) ^ 2) * ‖f‖ ^ 2 := by
            calc
              (‖sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighCovariance
                  (nonAmplitudeEnvironmentTuple n r z) M τ -
                  normalizedOutputFeatureCovariance (decodeInitialization z).1
                    (decodeInitialization z).2‖ * ‖f‖) * ‖f‖ ≤
                  ((2 * (δ + τ) + (δ + τ) ^ 2) * ‖f‖) * ‖f‖ := by
                    gcongr
              _ = (2 * (δ + τ) + (δ + τ) ^ 2) * ‖f‖ ^ 2 := by ring
  calc
    (κ - (2 * (δ + τ) + (δ + τ) ^ 2)) * ‖f‖ ^ 2 =
        κ * ‖f‖ ^ 2 - (2 * (δ + τ) + (δ + τ) ^ 2) * ‖f‖ ^ 2 := by ring
    _ ≤ inner ℝ
          (sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighCovariance
            (nonAmplitudeEnvironmentTuple n r z) M τ f) f -
          (2 * (δ + τ) + (δ + τ) ^ 2) * ‖f‖ ^ 2 :=
      sub_le_sub_right hhigh _
    _ ≤ inner ℝ (normalizedOutputFeatureCovariance (decodeInitialization z).1
          (decodeInitialization z).2 f) f := by linarith

end RealTrigPolynomial

end

end MMNNTrain
