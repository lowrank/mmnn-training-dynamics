import MMNNTrain.Initialization.Compression.Spectral.InitializationAdaptiveCutoffBandCoreHSSquaredEventMeasurable

/-!
The Hilbert--Schmidt cutoff-band event is equivalent to its measurable finite
squared-column presentation when the radius is nonnegative.
-/

namespace MMNNTrain

open Set

noncomputable section

/-- A nonnegative Hilbert--Schmidt cutoff-band bound gives the corresponding
finite squared-column event. -/
theorem initializationAdaptiveCutoffBandCoreHSEvent_subset_hsSquaredEvent
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      (n := n) (r := r) target eta M tau mu hmu shell dimensionBound covarianceError)
    (sigma rho : ℝ) (hrho : 0 ≤ rho) :
    initializationAdaptiveCutoffBandCoreHSEvent condition sigma rho ⊆
      initializationAdaptiveCutoffBandCoreHSSquaredEvent condition sigma rho := by
  intro x hx
  have hnorm : 0 ≤ euclideanBasisHilbertSchmidtNorm
      ((initializationAdaptiveCutoffBandCoreLinearMap condition x).comp
        (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
          (sourceActualCompressionStrictHighComplementMatrix (M := M) x.1 sigma))) := norm_nonneg _
  have hle : euclideanBasisHilbertSchmidtNorm
      ((initializationAdaptiveCutoffBandCoreLinearMap condition x).comp
        (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
          (sourceActualCompressionStrictHighComplementMatrix (M := M) x.1 sigma))) ≤ rho := by
    simpa only [initializationAdaptiveCutoffBandCoreHSEvent, Set.mem_ofPred_eq] using hx
  have hsq : euclideanBasisHilbertSchmidtNorm
      ((initializationAdaptiveCutoffBandCoreLinearMap condition x).comp
        (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
          (sourceActualCompressionStrictHighComplementMatrix (M := M) x.1 sigma))) ^ 2 ≤ rho ^ 2 :=
    (sq_le_sq₀ hnorm hrho).mpr hle
  rw [euclideanBasisHilbertSchmidtNorm_sq] at hsq
  change ∑ k : Fin n, ‖initializationAdaptiveCutoffBandCoreLinearMap condition x
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
      (sourceActualCompressionStrictHighComplementMatrix (M := M) x.1 sigma)
      (EuclideanSpace.basisFun (Fin n) ℝ k))‖ ^ 2 ≤ rho ^ 2
  simpa only [initializationAdaptiveCutoffBandCoreHSSquaredEvent,
    initializationAdaptiveCutoffBandCoreLinearMap, initializationAdaptiveCutoffBandCoreMap,
    ContinuousLinearMap.comp_apply, sub_apply,
    sourceActualCompressionStrictProjectedAmplitudePair_eq_toEuclideanLin,
    Set.mem_ofPred_eq] using hsq

/-- The original cutoff-band Hilbert--Schmidt event is measurable. -/
theorem measurableSet_initializationAdaptiveCutoffBandCoreHSEvent
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      (n := n) (r := r) target eta M tau mu hmu shell dimensionBound covarianceError)
    (sigma rho : ℝ) (hrho : 0 ≤ rho) :
    MeasurableSet (initializationAdaptiveCutoffBandCoreHSEvent condition sigma rho) := by
  have heq : initializationAdaptiveCutoffBandCoreHSEvent condition sigma rho =
      initializationAdaptiveCutoffBandCoreHSSquaredEvent condition sigma rho :=
    Set.Subset.antisymm
      (initializationAdaptiveCutoffBandCoreHSEvent_subset_hsSquaredEvent condition sigma rho hrho)
      (initializationAdaptiveCutoffBandCoreHSSquaredEvent_subset_hsEvent condition sigma rho hrho)
  rw [heq]
  exact measurableSet_initializationAdaptiveCutoffBandCoreHSSquaredEvent condition sigma rho

end

end MMNNTrain
