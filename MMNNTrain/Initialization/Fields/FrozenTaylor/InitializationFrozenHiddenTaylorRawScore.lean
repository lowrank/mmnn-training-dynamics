import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorCompressedScore
import MMNNTrain.Initialization.Fields.Score.InitializationFrozenScoreComparison

/-!
Exact identification of the raw finite hidden-Taylor score with the compressed
frozen score before its tangential--normal decomposition.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- At a raw initialization sample, the finite hidden-Taylor kick score is
the frozen full score tested against the corresponding coordinate covector. -/
theorem initializationFullEntryHiddenTaylorKickScore_eq_frozenHiddenTaylorScore
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) (target v : ℝ → ℝ)
    (M : ℕ) (i : Fin r) :
    initializationFullEntryHiddenTaylorKickScore z target v M i =
      outerWeightMatrixEnvironmentFrozenHiddenTaylorScore n r M
        (outerWeightMatrixEnvironmentTuple n r z) (initializationOuterWeightMatrix n r z)
        target v (fun j ↦ if j = i then 1 else 0) := by
  classical
  have hamp (k : Fin n) :
      outerWeightMatrixEnvironmentOutputAmplitude n r
        (outerWeightMatrixEnvironmentTuple n r z) k =
        (decodeInitialization z).2.outputAmplitude k := by
    unfold outerWeightMatrixEnvironmentOutputAmplitude
    change z (.outputAmplitude k) = (decodeInitialization z).2.outputAmplitude k
    rw [decodeInitialization_outputAmplitude]
  have hweight (k : Fin n) (j : Fin r) :
      initializationOuterWeightMatrix n r z k j = (decodeInitialization z).1.outerWeight k j := by
    unfold initializationOuterWeightMatrix
    rw [decodeInitialization_outerWeight]
  have hcoordinate (k : Fin n) :
      ∑ j, (if j = i then 1 else 0) * (decodeInitialization z).1.outerWeight k j =
        (decodeInitialization z).1.outerWeight k i := by
    simp
  unfold initializationFullEntryHiddenTaylorKickScore
    outerWeightMatrixEnvironmentFrozenHiddenTaylorScore
    outerWeightMatrixEnvironmentFrozenHiddenTaylorNormalScore
  apply integral_congr_ae
  filter_upwards [] with x
  rw [outerWeightMatrixEnvironmentFrozenHiddenTaylorResidual_apply]
  simp_rw [outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature_apply]
  unfold initialResidualOffset
    initializationFullEntryHiddenTaylorOutputAmplitudeCandidate
    initializationFullEntryHiddenTaylorResponseCandidate
  rw [initialOutputBiasFromEnvironment_nonAmplitudeEnvironmentTuple]
  simp_rw [hamp, hweight, hcoordinate]
  unfold outerWeightCosineHiddenTaylorCandidate
  ring_nf

end

end MMNNTrain
