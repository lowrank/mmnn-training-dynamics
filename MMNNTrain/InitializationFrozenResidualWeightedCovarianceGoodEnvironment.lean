import MMNNTrain.InitializationFrozenResidualFiveRowGramWeightedCovariance
import MMNNTrain.InitializationFrozenHiddenTaylorFiberSineCosineCovarianceMatrixGoodEvent
import MMNNTrain.InitializationNonAmplitudeAmplitudeReconstruction
import MMNNTrain.InitializationUniformSineFeatureGenericStrictQuadratic

/-!
The centered fixed-test covariance event, expressed on the complete
non-amplitude environment.  This is the form consumed by conditional
output-amplitude small-ball estimates.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- Pull the initialized centered covariance event back to the complete
non-amplitude environment by inserting zero output amplitudes. -/
def frozenResidualWeightedCovarianceGoodEnvironment
    (n r M : ℕ) (w : C(Set.Icc (-1 : ℝ) 1, ℝ)) (epsilon : ℝ) :
    Set (NonAmplitudeEnvironment n r) :=
  {e | nonAmplitudeEnvironmentAmplitudeLift n r e 0 ∈
    initializationFrozenHiddenTaylorSineCosineCenteredCovarianceMatrixGoodEvent M
      (fun i ↦ weightedTrigonometricFiveTestL2
        (uniformSineFeatureCompactDensityExtension w)
        (continuous_uniformSineFeatureCompactDensityExtension w) i) epsilon}

theorem measurableSet_frozenResidualWeightedCovarianceGoodEnvironment
    (n r M : ℕ) (w : C(Set.Icc (-1 : ℝ) 1, ℝ)) (epsilon : ℝ) :
    MeasurableSet (frozenResidualWeightedCovarianceGoodEnvironment n r M w epsilon) := by
  apply MeasurableSet.preimage
  · exact measurableSet_initializationFrozenHiddenTaylorSineCosineCenteredCovarianceMatrixGoodEvent
      M (fun i ↦ weightedTrigonometricFiveTestL2
        (uniformSineFeatureCompactDensityExtension w)
        (continuous_uniformSineFeatureCompactDensityExtension w) i) epsilon
  · exact (measurable_nonAmplitudeEnvironmentAmplitudeLift n r).comp
      (measurable_id.prodMk measurable_const)

/-- Membership in the environment event gives the literal centered sine
covariance comparison for every weighted test pair. -/
theorem abs_frozenHiddenTaylorConditionalSineCovariance_weighted_sub_fiberMean_lt_of_mem
    {n r M : ℕ} (w : C(Set.Icc (-1 : ℝ) 1, ℝ)) (epsilon : ℝ)
    {e : NonAmplitudeEnvironment n r}
    (he : e ∈ frozenResidualWeightedCovarianceGoodEnvironment n r M w epsilon)
    (i j : Fin 5) :
    |inner ℝ
        (frozenHiddenTaylorConditionalSineCovariance n r M e
          (weightedTrigonometricFiveTestL2
            (uniformSineFeatureCompactDensityExtension w)
            (continuous_uniformSineFeatureCompactDensityExtension w) i))
        (weightedTrigonometricFiveTestL2
          (uniformSineFeatureCompactDensityExtension w)
          (continuous_uniformSineFeatureCompactDensityExtension w) j) -
      outerFeatureMatrixFiberFrozenHiddenTaylorSineBilinearMean M
        (outerFeatureMatrixEnvironmentTuple n r
          (nonAmplitudeEnvironmentAmplitudeLift n r e 0))
        (weightedTrigonometricFiveTestL2
          (uniformSineFeatureCompactDensityExtension w)
          (continuous_uniformSineFeatureCompactDensityExtension w) i)
        (weightedTrigonometricFiveTestL2
          (uniformSineFeatureCompactDensityExtension w)
          (continuous_uniformSineFeatureCompactDensityExtension w) j)| < epsilon := by
  have h :=
    abs_inner_frozenHiddenTaylorConditionalSineCovariance_apply_sub_bilinearMean_lt_of_mem
      M (fun k ↦ weightedTrigonometricFiveTestL2
        (uniformSineFeatureCompactDensityExtension w)
        (continuous_uniformSineFeatureCompactDensityExtension w) k) epsilon he i j
  simpa only [nonAmplitudeEnvironmentTuple_nonAmplitudeEnvironmentAmplitudeLift] using h

end

end MMNNTrain
