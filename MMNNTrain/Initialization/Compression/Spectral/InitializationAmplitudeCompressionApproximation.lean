import MMNNTrain.Initialization.Compression.Spectral.InitializationAmplitudeCompressionTailTransfer

/-!
The best-approximation interface for the finite shifted-Legendre compression.

This is deliberately an `L²` statement.  It is the exact point where the
remaining analytic argument can supply a Taylor or ellipse approximant in the
finite subspace; no `H^10` approximation estimate is asserted here.
-/

namespace MMNNTrain

noncomputable section

/-- Orthogonal projection onto any closed subspace is no farther from a point
than a supplied point of that subspace. -/
theorem norm_sub_starProjection_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (U : Submodule ℝ E) [U.HasOrthogonalProjection]
    (f : E) (g : U) :
    ‖f - U.starProjection f‖ ≤ ‖f - g‖ := by
  rw [U.starProjection_minimal]
  exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ => norm_nonneg _⟩ g

/-- The source's ambient finite compression is no farther from its source
field than any supplied shifted-Legendre Hilbert-field approximant. -/
theorem norm_sub_sourceShiftedLegendreL2HilbertEuclideanCompressionAmbient_le
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ)
    (ξ : InitialAmplitudeEuclideanSpace n) (g : InitialAmplitudeL2HilbertField r)
    (hg : g ∈ shiftedLegendreL2HilbertSubspace r M) :
    ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e ξ -
        sourceShiftedLegendreL2HilbertEuclideanCompressionAmbient e M ξ‖ ≤
      ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e ξ - g‖ := by
  let _ : FiniteDimensional ℝ (shiftedLegendreL2HilbertSubspace r M) :=
    finiteDimensional_shiftedLegendreL2HilbertSubspace r M
  let _ : CompleteSpace (shiftedLegendreL2HilbertSubspace r M) :=
    FiniteDimensional.complete ℝ (shiftedLegendreL2HilbertSubspace r M)
  change ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e ξ -
      (sourceShiftedLegendreL2HilbertEuclideanCompression e M ξ :
        InitialAmplitudeL2HilbertField r)‖ ≤ _
  rw [sourceShiftedLegendreL2HilbertEuclideanCompression_apply,
    ← shiftedLegendreL2HilbertStarProjection_apply]
  exact norm_sub_starProjection_le (shiftedLegendreL2HilbertSubspace r M) _ ⟨g, hg⟩

end

end MMNNTrain
