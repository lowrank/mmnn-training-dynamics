import MMNNTrain.Initialization.Fields.Score.InitializationFrozenScoreComparison
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryScaledFactorialOuterResponseTail

/-!
Aggregation of calibrated factorial-Cauchy hidden tails through the initialized
output and hidden-response fields.  These estimates are deterministic on the
rescaled good event and feed the generic frozen-score comparison directly.
-/

namespace MMNNTrain

open Set

noncomputable section

/-- The calibrated factorial-Cauchy phase tail is the old geometric phase tail
multiplied by its Cauchy-envelope amplitude. -/
def initializationFullEntryScaledFactorialCauchyHiddenTaylorPhaseTail
    (n r : ℕ) (L W H : ℝ) (M : ℕ) : ℝ :=
  L * initializationFullEntryHiddenTaylorPhaseTail n r W H M

/-- The calibrated sine tail aggregates through the initialized output field
with its literal `ℓ¹` amplitude norm. -/
theorem abs_initialOutputAmplitudeLinearMap_sub_scaledFactorialHiddenTaylorCandidate_le
    {n r : ℕ} (B A W H : ℝ) {L : ℝ} {z : InitializationCoordinate n r → ℝ}
    (hL : 1 ≤ L) (hcenter : 1 ≤ ((n : ℝ) + 1) * H) (hW : 0 ≤ W)
    (hz : z ∈ initializationFullEntryScaledFactorialCauchyHiddenGoodEvent n r B A W H L)
    (M : ℕ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    |initialOutputAmplitudeLinearMap (nonAmplitudeEnvironmentTuple n r z) x
        (initializationOutputAmplitudeVector n r z) -
      initializationFullEntryHiddenTaylorOutputAmplitudeCandidate z M x| ≤
      (∑ k, |(decodeInitialization z).2.outputAmplitude k|) *
        initializationFullEntryScaledFactorialCauchyHiddenTaylorPhaseTail n r L W H M := by
  let ε := initializationFullEntryScaledFactorialCauchyHiddenTaylorPhaseTail n r L W H M
  rw [initialOutputAmplitudeLinearMap_apply_nonAmplitudeEnvironmentTuple]
  unfold initializationFullEntryHiddenTaylorOutputAmplitudeCandidate
  have hterm (k : Fin n) :
      |(decodeInitialization z).2.outputAmplitude k *
          (outerFeature (decodeInitialization z).1 (decodeInitialization z).2 k x -
            Real.sin (outerPhaseHiddenTaylorCandidate (decodeInitialization z).1
              (decodeInitialization z).2 k M x))| ≤
        |(decodeInitialization z).2.outputAmplitude k| * ε := by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc
      |outerFeature (decodeInitialization z).1 (decodeInitialization z).2 k x -
          Real.sin (outerPhaseHiddenTaylorCandidate (decodeInitialization z).1
            (decodeInitialization z).2 k M x)| ≤
          (r : ℝ) * W * (L * (2 * (((n : ℝ) + 1) * H)) * (1 / 2 : ℝ) ^ (M + 1)) :=
        initializationFullEntryScaledFactorialCauchyHiddenGoodEvent_outerFeature_abs_sub_sin_hiddenTaylorCandidates_le
          B A W H hL hcenter hW hz k M hx
      _ = ε := by
        simp only [ε, initializationFullEntryScaledFactorialCauchyHiddenTaylorPhaseTail,
          initializationFullEntryHiddenTaylorPhaseTail]
        ring
  calc
    |(∑ k, (decodeInitialization z).2.outputAmplitude k *
        outerFeature (decodeInitialization z).1 (decodeInitialization z).2 k x) -
        ∑ k, (decodeInitialization z).2.outputAmplitude k *
          Real.sin (outerPhaseHiddenTaylorCandidate (decodeInitialization z).1
            (decodeInitialization z).2 k M x)| =
        |∑ k, (decodeInitialization z).2.outputAmplitude k *
          (outerFeature (decodeInitialization z).1 (decodeInitialization z).2 k x -
            Real.sin (outerPhaseHiddenTaylorCandidate (decodeInitialization z).1
              (decodeInitialization z).2 k M x))| := by
      congr 1
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ ≤ ∑ k, |(decodeInitialization z).2.outputAmplitude k *
        (outerFeature (decodeInitialization z).1 (decodeInitialization z).2 k x -
          Real.sin (outerPhaseHiddenTaylorCandidate (decodeInitialization z).1
            (decodeInitialization z).2 k M x))| :=
      Finset.abs_sum_le_sum_abs _ Finset.univ
    _ ≤ ∑ k, |(decodeInitialization z).2.outputAmplitude k| * ε := by
      apply Finset.sum_le_sum
      intro k _
      exact hterm k
    _ = (∑ k, |(decodeInitialization z).2.outputAmplitude k|) * ε := by
      rw [Finset.sum_mul]

/-- The calibrated cosine-response tail aggregates through the initialized
output field with its literal `ℓ¹` amplitude norm. -/
theorem abs_initialHiddenResponseLinearMap_sub_scaledFactorialHiddenTaylorCandidate_le
    {n r : ℕ} (B A W H : ℝ) {L : ℝ} {z : InitializationCoordinate n r → ℝ}
    (hL : 1 ≤ L) (hcenter : 1 ≤ ((n : ℝ) + 1) * H) (hW : 0 ≤ W)
    (hz : z ∈ initializationFullEntryScaledFactorialCauchyHiddenGoodEvent n r B A W H L)
    (M : ℕ) (i : Fin r) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    |initialHiddenResponseLinearMap (nonAmplitudeEnvironmentTuple n r z) i x
        (initializationOutputAmplitudeVector n r z) -
      initializationFullEntryHiddenTaylorResponseCandidate z M i x| ≤
      (∑ k, |(decodeInitialization z).2.outputAmplitude k|) * W *
        initializationFullEntryScaledFactorialCauchyHiddenTaylorPhaseTail n r L W H M := by
  let ε := initializationFullEntryScaledFactorialCauchyHiddenTaylorPhaseTail n r L W H M
  rw [initialHiddenResponseLinearMap_apply_nonAmplitudeEnvironmentTuple]
  unfold hiddenTangentCoefficient
    initializationFullEntryHiddenTaylorResponseCandidate
  have hterm (k : Fin n) :
      |(decodeInitialization z).2.outputAmplitude k *
          (outerWeightCosineFeature (decodeInitialization z).1 (decodeInitialization z).2 k i x -
            outerWeightCosineHiddenTaylorCandidate (decodeInitialization z).1
              (decodeInitialization z).2 k i M x)| ≤
        |(decodeInitialization z).2.outputAmplitude k| * (W * ε) := by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc
      |outerWeightCosineFeature (decodeInitialization z).1 (decodeInitialization z).2 k i x -
          outerWeightCosineHiddenTaylorCandidate (decodeInitialization z).1
            (decodeInitialization z).2 k i M x| ≤
          W * ((r : ℝ) * W *
            (L * (2 * (((n : ℝ) + 1) * H)) * (1 / 2 : ℝ) ^ (M + 1))) :=
        initializationFullEntryScaledFactorialCauchyHiddenGoodEvent_outerWeightCosineFeature_abs_sub_hiddenTaylorCandidate_le
          B A W H hL hcenter hW hz k i M hx
      _ = W * ε := by
        simp only [ε, initializationFullEntryScaledFactorialCauchyHiddenTaylorPhaseTail,
          initializationFullEntryHiddenTaylorPhaseTail]
        ring
  calc
    |(∑ k, (decodeInitialization z).2.outputAmplitude k *
        Real.cos (outerPhase (decodeInitialization z).1 (decodeInitialization z).2 k x) *
          (decodeInitialization z).1.outerWeight k i) -
        ∑ k, (decodeInitialization z).2.outputAmplitude k *
          outerWeightCosineHiddenTaylorCandidate (decodeInitialization z).1
            (decodeInitialization z).2 k i M x| =
        |∑ k, (decodeInitialization z).2.outputAmplitude k *
          (outerWeightCosineFeature (decodeInitialization z).1 (decodeInitialization z).2 k i x -
            outerWeightCosineHiddenTaylorCandidate (decodeInitialization z).1
              (decodeInitialization z).2 k i M x)| := by
      congr 1
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _
      unfold outerWeightCosineFeature
      ring
    _ ≤ ∑ k, |(decodeInitialization z).2.outputAmplitude k *
        (outerWeightCosineFeature (decodeInitialization z).1 (decodeInitialization z).2 k i x -
          outerWeightCosineHiddenTaylorCandidate (decodeInitialization z).1
            (decodeInitialization z).2 k i M x)| :=
      Finset.abs_sum_le_sum_abs _ Finset.univ
    _ ≤ ∑ k, |(decodeInitialization z).2.outputAmplitude k| * (W * ε) := by
      apply Finset.sum_le_sum
      intro k _
      exact hterm k
    _ = (∑ k, |(decodeInitialization z).2.outputAmplitude k|) * W * ε := by
      rw [mul_assoc, Finset.sum_mul]

end

end MMNNTrain
