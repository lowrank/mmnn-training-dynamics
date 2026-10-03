import MMNNTrain.Initialization.Compression.Taylor.InitializationDirectTaylorLowRankResidual

/-!
The range-rank certificate for the high-sector direct-Taylor approximation.

The approximation factors through the named high spectral subspace.  This is
finite-dimensional source-operator bookkeeping only.
-/

namespace MMNNTrain

noncomputable section

/-- The high-sector direct-Taylor approximation has range dimension at most
the degree-`M` polynomial budget. -/
theorem finrank_range_sourceInitialAmplitudeDirectTaylorHighApproximation_le
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    Module.finrank ℝ
        (sourceInitialAmplitudeDirectTaylorHighApproximation e M τ).range ≤
      (r + 1) * (M + 1) := by
  rw [sourceInitialAmplitudeDirectTaylorHighApproximation,
    ContinuousLinearMap.toLinearMap_comp, LinearMap.range_comp,
    range_sourceDirectTaylorHighSingularProjection]
  exact (Submodule.finrank_map_le _ _).trans
    (finrank_sourceDirectTaylorHighSingularSubspace_le e M hτ)

end

end MMNNTrain
