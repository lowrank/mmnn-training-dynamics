import MMNNTrain.Initialization.Compression.Spectral.InitializationAmplitudeCompressionApproximation
import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexDiskLatticeFullHiddenOuterFeatureDirectTaylorExplicitTail
import MMNNTrain.Initialization.Compression.Taylor.InitializationDirectTaylorEuclideanGram
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryDirectTaylorEuclideanErrorCauchy
import MMNNTrain.Initialization.Reference.InitializationStrictComplementHilbertSchmidtReduction

/-!
Finite-input Hilbert--Schmidt conversion for the actual source compression.
An operator-norm direct-Taylor approximation on a Cauchy environment event
therefore supplies the ambient Hilbert--Schmidt error required by the
continuous cutoff-band source estimate.
-/

namespace MMNNTrain

noncomputable section

/-- A pointwise operator bound controls the coordinate Hilbert--Schmidt norm
by the square root of the input dimension.  Unlike the finite-range variant,
the target need not be finite dimensional. -/
theorem euclideanBasisHilbertSchmidtNorm_le_mul_sqrt_card_of_forall_norm_le
    {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : InitialAmplitudeEuclideanSpace n →L[ℝ] E)
    {rho : ℝ} (hrho : 0 ≤ rho) (hT : ∀ x, ‖T x‖ ≤ rho * ‖x‖) :
    euclideanBasisHilbertSchmidtNorm T ≤ rho * Real.sqrt (n : ℝ) := by
  have hpoint (k : Fin n) : ‖T (EuclideanSpace.basisFun (Fin n) ℝ k)‖ ≤ rho := by
    simpa using hT (EuclideanSpace.basisFun (Fin n) ℝ k)
  have hsq : euclideanBasisHilbertSchmidtNorm T ^ 2 ≤ (n : ℝ) * rho ^ 2 := by
    rw [euclideanBasisHilbertSchmidtNorm_sq]
    calc
      ∑ k : Fin n, ‖T (EuclideanSpace.basisFun (Fin n) ℝ k)‖ ^ 2 ≤
          ∑ _k : Fin n, rho ^ 2 := by
        apply Finset.sum_le_sum
        intro k _
        exact (sq_le_sq₀ (norm_nonneg _) hrho).mpr (hpoint k)
      _ = (n : ℝ) * rho ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have htarget : (rho * Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) * rho ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  apply le_of_sq_le_sq
  · rw [htarget]
    exact hsq
  · exact mul_nonneg hrho (Real.sqrt_nonneg _)

/-- An operator-norm direct-Taylor error bound controls the Hilbert--Schmidt
error of the best shifted-Legendre compression. -/
theorem euclideanBasisHilbertSchmidtNorm_sourceInitialAmplitude_sub_compression_le_of_opNorm
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) {rho : ℝ}
    (hrho : 0 ≤ rho) (herror : ‖sourceInitialAmplitudeDirectTaylorEuclideanError e M‖ ≤ rho) :
    euclideanBasisHilbertSchmidtNorm
      (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e -
        sourceShiftedLegendreL2HilbertEuclideanCompressionAmbient e M) ≤
      rho * Real.sqrt (n : ℝ) := by
  apply euclideanBasisHilbertSchmidtNorm_le_mul_sqrt_card_of_forall_norm_le _ hrho
  intro x
  change ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e x -
      sourceShiftedLegendreL2HilbertEuclideanCompressionAmbient e M x‖ ≤ rho * ‖x‖
  calc
    ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e x -
        sourceShiftedLegendreL2HilbertEuclideanCompressionAmbient e M x‖ ≤
        ‖sourceInitialAmplitudeDirectTaylorEuclideanError e M x‖ := by
      apply norm_sub_sourceShiftedLegendreL2HilbertEuclideanCompressionAmbient_le e M x
        (sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompressionAmbient e M x)
      rw [sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompressionAmbient_apply]
      exact (sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompression e M x).property
    _ ≤
        ‖sourceInitialAmplitudeDirectTaylorEuclideanError e M‖ * ‖x‖ :=
      (sourceInitialAmplitudeDirectTaylorEuclideanError e M).le_opNorm x
    _ ≤ rho * ‖x‖ := mul_le_mul_of_nonneg_right herror (norm_nonneg _)

/-- The existing full-hidden Cauchy event supplies the ambient
Hilbert--Schmidt approximation error needed by the continuous cutoff band.
The only additional cost is the square root of the finite amplitude-input
dimension. -/
theorem
    initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent_hs_sourceInitialAmplitude_sub_compression_le
    {n r : ℕ} (N : ℕ) (nodeBound energyBound biasBound meshError W : ℝ)
    (z : InitializationCoordinate n r → ℝ) (hN : 0 < N)
    (hz : z ∈ initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent
      n r 7 N nodeBound energyBound biasBound meshError W)
    (M : ℕ) (tolerance : ℝ) (hn : n ≠ 0) (hW : 0 ≤ W)
    (hcertificate :
      InitializationComplexDiskLatticeFullHiddenOuterFeatureDirectTaylorExplicitTailDegreeCertificate
        n r N energyBound meshError W M tolerance) :
    euclideanBasisHilbertSchmidtNorm
      (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
        (nonAmplitudeEnvironmentTuple n r z) -
        sourceShiftedLegendreL2HilbertEuclideanCompressionAmbient
          (nonAmplitudeEnvironmentTuple n r z) M) ≤
      tolerance * Real.sqrt (n : ℝ) := by
  have herror :=
    initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent_opNorm_sourceInitialAmplitudeDirectTaylorEuclideanError_le_of_explicitTailDegreeCertificate
      N nodeBound energyBound biasBound meshError W z hN hz M tolerance hn hW hcertificate
  apply euclideanBasisHilbertSchmidtNorm_sourceInitialAmplitude_sub_compression_le_of_opNorm
    (nonAmplitudeEnvironmentTuple n r z) M
  · exact (norm_nonneg _).trans herror
  · exact herror

end

end MMNNTrain
