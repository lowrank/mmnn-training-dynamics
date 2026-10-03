import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationAmplitudeGaussianVector

/-!
Deterministic continuous-linear images of the initialized amplitude vector.
These are immediate Gaussian-law consequences and intentionally make no
covariance-zero or independence assertion for pairs of images.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- Every deterministic real continuous-linear image of the initialized
output-amplitude vector is Gaussian. -/
theorem initialization_outputAmplitudeVector_hasGaussianLaw_map
    {n r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (L : (Fin n → ℝ) →L[ℝ] E) :
    HasGaussianLaw (fun z => L (initializationOutputAmplitudeVector n r z))
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) :=
  (initialization_outputAmplitudeVector_hasGaussianLaw n r).map_fun L

/-- Two deterministic continuous-linear images form a jointly Gaussian pair. -/
theorem initialization_outputAmplitudeVector_hasGaussianLaw_prod
    {n r : ℕ} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    [BorelSpace (E × F)]
    (L : (Fin n → ℝ) →L[ℝ] E) (K : (Fin n → ℝ) →L[ℝ] F) :
    HasGaussianLaw (fun z =>
      (L (initializationOutputAmplitudeVector n r z),
        K (initializationOutputAmplitudeVector n r z)))
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) :=
  (initialization_outputAmplitudeVector_hasGaussianLaw n r).map_fun (L.prod K)

end

end MMNNTrain
