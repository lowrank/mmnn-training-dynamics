import MMNNTrain.Initialization.Fields.Score.InitializationFrozenScaledFactorialScoreComparison
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryCompactifiedChordRemainder

/-!
Uniform full-entry envelope for the calibrated factorial-Cauchy deterministic
score-comparison error.  The rescaled Cauchy amplitude is retained in the
common phase tail, while the realized output-amplitude `ℓ¹` norm is replaced by
the full-entry bound `n * A`.
-/

namespace MMNNTrain

noncomputable section

/-- The deterministic full-entry error envelope for the rescaled
factorial-Cauchy hidden Taylor comparison. -/
def initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
    (n r M : ℕ) (A L W H R V : ℝ) : ℝ :=
  initializationScoreComparisonErrorOfTail ((n : ℝ) * A) W R V
    (initializationFullEntryScaledFactorialCauchyHiddenTaylorPhaseTail n r L W H M)

/-- On full entry, the literal-amplitude generic score-comparison error is at
most its deterministic rescaled factorial-Cauchy envelope. -/
theorem fullEntryEvent_initializationScoreComparisonErrorOfTail_le_scaledFactorialCauchyEnvelope
    {n r : ℕ} (B A W H R V : ℝ) {L : ℝ} (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hH : 0 ≤ H) (hR : 0 ≤ R) (hV : 0 ≤ V) (hL : 1 ≤ L)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H)
    (M : ℕ) :
    initializationScoreComparisonErrorOfTail
        (∑ k, |(decodeInitialization z).2.outputAmplitude k|) W R V
        (initializationFullEntryScaledFactorialCauchyHiddenTaylorPhaseTail n r L W H M) ≤
      initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
        n r M A L W H R V := by
  let amp : ℝ := ∑ k, |(decodeInitialization z).2.outputAmplitude k|
  let X : ℝ := (n : ℝ) * A
  let ε : ℝ := initializationFullEntryScaledFactorialCauchyHiddenTaylorPhaseTail n r L W H M
  have hamp : 0 ≤ amp := by
    dsimp only [amp]
    exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hX : 0 ≤ X := mul_nonneg (Nat.cast_nonneg n) hA
  have hamp_le_X : amp ≤ X := by
    dsimp only [amp, X]
    simpa only [initializationOutputAmplitudeVector, decodeInitialization_outputAmplitude] using
      fullEntryEvent_sum_abs_initializationOutputAmplitudeVector_le B A W H z hz
  have hLnonneg : 0 ≤ L := le_trans (by norm_num) hL
  have hNH : 0 ≤ ((n : ℝ) + 1) * H :=
    mul_nonneg (add_nonneg (Nat.cast_nonneg n) (by norm_num)) hH
  have hbase : 0 ≤ initializationFullEntryHiddenTaylorPhaseTail n r W H M := by
    unfold initializationFullEntryHiddenTaylorPhaseTail
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg r) hW)
      (mul_nonneg (mul_nonneg (by norm_num) hNH) (pow_nonneg (by norm_num) _))
  have hε : 0 ≤ ε := by
    dsimp only [ε, initializationFullEntryScaledFactorialCauchyHiddenTaylorPhaseTail]
    exact mul_nonneg hLnonneg hbase
  have hampε : amp * ε ≤ X * ε := mul_le_mul_of_nonneg_right hamp_le_X hε
  have hampW : amp * W ≤ X * W := mul_le_mul_of_nonneg_right hamp_le_X hW
  have hampWε : amp * W * ε ≤ X * W * ε := mul_le_mul_of_nonneg_right hampW hε
  have hsum : amp * W + amp * W * ε ≤ X * W + X * W * ε :=
    add_le_add hampW hampWε
  have hfirst :
      amp * ε * (amp * W + amp * W * ε) ≤ X * ε * (X * W + X * W * ε) := by
    apply mul_le_mul hampε hsum
    · exact add_nonneg (mul_nonneg hamp hW) (mul_nonneg (mul_nonneg hamp hW) hε)
    · exact mul_nonneg hX hε
  have hRplus : R + amp ≤ R + X := by
    simpa only [add_comm] using add_le_add_left hamp_le_X R
  have hsecond : (R + amp) * (amp * W * ε) ≤ (R + X) * (X * W * ε) := by
    apply mul_le_mul hRplus hampWε
    · exact mul_nonneg (mul_nonneg hamp hW) hε
    · exact add_nonneg hR hX
  have hinner :
      amp * ε * (amp * W + amp * W * ε) + (R + amp) * (amp * W * ε) ≤
        X * ε * (X * W + X * W * ε) + (R + X) * (X * W * ε) :=
    add_le_add hfirst hsecond
  change
    V * (amp * ε * (amp * W + amp * W * ε) + (R + amp) * (amp * W * ε)) ≤
      V * (X * ε * (X * W + X * W * ε) + (R + X) * (X * W * ε))
  exact mul_le_mul_of_nonneg_left hinner hV

end

end MMNNTrain
