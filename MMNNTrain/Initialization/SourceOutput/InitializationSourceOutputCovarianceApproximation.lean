import MMNNTrain.Initialization.SourceOutput.InitializationSourceOutputContraction
import MMNNTrain.Initialization.SourceOutput.InitializationSourceOutputCovarianceAtInitialization
import MMNNTrain.Initialization.SourceOutput.InitializationSourceOutputCovarianceLowRank
import MMNNTrain.Scaffold.LinearAlgebra.OperatorGramPerturbation

/-!
The deterministic covariance approximation supplied by the output coordinate
of the direct-Taylor high-sector source map.  This is a compact-approximation
bridge only: it provides no population/empirical lower ridge or dynamics
statement.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The output Gram of the high-sector direct-Taylor source approximation. -/
noncomputable def sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighCovariance
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) (τ : ℝ) :
    Lp ℝ 2 normalizedIntervalMeasure →L[ℝ] Lp ℝ 2 normalizedIntervalMeasure :=
  (sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighApproximation e M τ).comp
    (ContinuousLinearMap.adjoint
      (sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighApproximation e M τ))

/-- A unit-bounded output source map and an operator approximation within
`ε` give a `2 ε + ε²` approximation of their output Grams. -/
theorem opNorm_sourceInitialAmplitudeOutputL2HilbertEuclideanCovariance_sub_directTaylorHighCovariance_le
    {n r : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r) (M : ℕ) (τ ε : ℝ)
    (hε : ‖sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e -
      sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighApproximation e M τ‖ ≤ ε) :
    ‖sourceInitialAmplitudeOutputL2HilbertEuclideanCovariance e -
        sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighCovariance e M τ‖ ≤
      2 * ε + ε ^ 2 := by
  exact opNorm_comp_adjoint_sub_le_two_mul_add_sq
    (sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e)
    (sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighApproximation e M τ) ε
    (opNorm_sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap_le_one hn e) hε

/-- The existing direct-Taylor error and a positive spectral threshold give
the corresponding output covariance approximation. -/
theorem opNorm_sourceInitialAmplitudeOutputL2HilbertEuclideanCovariance_sub_directTaylorHighCovariance_le_of_error
    {n r : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r) (M : ℕ) {δ τ : ℝ}
    (hδ : ‖sourceInitialAmplitudeDirectTaylorEuclideanError e M‖ ≤ δ)
    (hτ : 0 < τ) :
    ‖sourceInitialAmplitudeOutputL2HilbertEuclideanCovariance e -
        sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighCovariance e M τ‖ ≤
      2 * (δ + τ) + (δ + τ) ^ 2 := by
  apply opNorm_sourceInitialAmplitudeOutputL2HilbertEuclideanCovariance_sub_directTaylorHighCovariance_le
    hn e M τ
  exact opNorm_sourceInitialAmplitudeOutputL2HilbertEuclidean_sub_directTaylorHighApproximation_le_of_error
    e M hδ hτ

/-- The high-sector output covariance has no larger range-rank than the
high-sector output map. -/
theorem finrank_range_sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighCovariance_le
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    Module.finrank ℝ
        (sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighCovariance e M τ).range ≤
      (r + 1) * (M + 1) := by
  apply (Submodule.finrank_mono ?_).trans
    (finrank_range_sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighApproximation_le
      e M hτ)
  exact LinearMap.range_comp_le_range _ _

/-- At a raw initialization sample, the normalized output covariance is
approximated by the high-sector output Gram with the same explicit error. -/
theorem opNorm_normalizedOutputFeatureCovariance_sub_directTaylorHighCovariance_le_of_initialization
    {n r : ℕ} (hn : n ≠ 0) (z : InitializationCoordinate n r → ℝ) (M : ℕ)
    {δ τ : ℝ} (hδ : ‖sourceInitialAmplitudeDirectTaylorEuclideanError
      (nonAmplitudeEnvironmentTuple n r z) M‖ ≤ δ) (hτ : 0 < τ) :
    ‖normalizedOutputFeatureCovariance (decodeInitialization z).1
        (decodeInitialization z).2 -
        sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighCovariance
          (nonAmplitudeEnvironmentTuple n r z) M τ‖ ≤
      2 * (δ + τ) + (δ + τ) ^ 2 := by
  rw [← sourceInitialAmplitudeOutputL2HilbertEuclideanCovariance_eq_normalizedOutputFeatureCovariance_of_initialization
    hn z]
  exact
    opNorm_sourceInitialAmplitudeOutputL2HilbertEuclideanCovariance_sub_directTaylorHighCovariance_le_of_error
      hn (nonAmplitudeEnvironmentTuple n r z) M hδ hτ

end

end MMNNTrain
