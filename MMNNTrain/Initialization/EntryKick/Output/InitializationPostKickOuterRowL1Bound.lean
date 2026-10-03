import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianFixedCurveKernelInterpolation
import MMNNTrain.Initialization.EntryEvent.InitializationBasicEntryEvent
import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixConditionalLaw

/-!
# Initialized outer-row `ℓ¹` control

The entrywise outer-weight event already present in the initialization package
supplies the row `ℓ¹` envelope used by post-kick kernel interpolation.  Thus no
additional stochastic event is needed for that deterministic interpolation
step.
-/

namespace MMNNTrain

noncomputable section

/-- Entrywise control by `W` gives every complete initialized outer row the
`ℓ¹` bound `r W`. -/
theorem basicEntryEvent_initializationOuterFeatureMatrix_rowL1Bound
    {n r : ℕ} {B A W : ℝ}
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ basicEntryEvent n r B A W) :
    postKickFixedCurveRowL1Bound
      (initializationOuterFeatureMatrix n r z) ((r : ℝ) * W) := by
  intro k
  calc
    ∑ i, |(initializationOuterFeatureMatrix n r z k).2 i| ≤
        ∑ _i : Fin r, W := by
      apply Finset.sum_le_sum
      intro i _
      exact basicEntryEvent_decoded_outerWeight_bounds n r B A W z hz k i
    _ = (r : ℝ) * W := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]

end

end MMNNTrain
