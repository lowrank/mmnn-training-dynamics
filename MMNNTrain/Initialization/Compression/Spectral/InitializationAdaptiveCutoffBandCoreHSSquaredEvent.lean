import MMNNTrain.Initialization.Compression.Spectral.InitializationAdaptiveCutoffBandConditionalTail

/-!
Finite squared-column conversion for the cutoff-band Hilbert--Schmidt event.
-/

namespace MMNNTrain

open Set

noncomputable section

/-- A nonnegative squared-column cutoff-band bound implies the corresponding
Hilbert--Schmidt event. -/
theorem initializationAdaptiveCutoffBandCoreHSSquaredEvent_subset_hsEvent
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      (n := n) (r := r) target eta M tau mu hmu shell dimensionBound covarianceError)
    (sigma rho : ℝ) (hrho : 0 ≤ rho) :
    initializationAdaptiveCutoffBandCoreHSSquaredEvent condition sigma rho ⊆
      initializationAdaptiveCutoffBandCoreHSEvent condition sigma rho := by
  intro x hx
  have hsq : euclideanBasisHilbertSchmidtNorm
      ((initializationAdaptiveCutoffBandCoreLinearMap condition x).comp
        (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
          (sourceActualCompressionStrictHighComplementMatrix (M := M) x.1 sigma))) ^ 2 ≤
      rho ^ 2 := by
    rw [euclideanBasisHilbertSchmidtNorm_sq]
    change ∑ k : Fin n, ‖initializationAdaptiveCutoffBandCoreLinearMap condition x
      ((sourceActualCompressionStrictHighComplementMatrix (M := M) x.1 sigma).toEuclideanLin
        (EuclideanSpace.basisFun (Fin n) ℝ k))‖ ^ 2 ≤ rho ^ 2
    simpa only [initializationAdaptiveCutoffBandCoreHSSquaredEvent,
      initializationAdaptiveCutoffBandCoreLinearMap,
      initializationAdaptiveCutoffBandCoreMap,
      ContinuousLinearMap.comp_apply,
      sub_apply,
      sourceActualCompressionStrictProjectedAmplitudePair_eq_toEuclideanLin,
      Set.mem_ofPred_eq] using hx
  have hnonneg : 0 ≤ euclideanBasisHilbertSchmidtNorm
      ((initializationAdaptiveCutoffBandCoreLinearMap condition x).comp
        (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
          (sourceActualCompressionStrictHighComplementMatrix (M := M) x.1 sigma))) := norm_nonneg _
  simpa only [initializationAdaptiveCutoffBandCoreHSEvent, Set.mem_ofPred_eq] using
    (sq_le_sq₀ hnonneg hrho).mp hsq

end

end MMNNTrain
