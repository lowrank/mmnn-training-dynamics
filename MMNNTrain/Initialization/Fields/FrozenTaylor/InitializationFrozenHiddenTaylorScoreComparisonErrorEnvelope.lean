import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorCandidateScoreFamilyComparison
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryCompactifiedChordRemainder

/-!
Uniform full-entry envelope for the deterministic hidden-Taylor score-comparison error.

The raw comparison budget contains the realized output-amplitude `ℓ¹` norm.
On the full entry event it is bounded by `n * A`, so the error admits a
sample-independent envelope with the same Taylor phase tail.
-/

namespace MMNNTrain

noncomputable section

/-- The deterministic full-entry envelope obtained from the Taylor score
comparison budget after replacing the realized output-amplitude `ℓ¹` norm by
`n * A`. -/
def initializationFullEntryHiddenTaylorScoreComparisonEnvelope
    (n r M : ℕ) (A W H R V : ℝ) : ℝ :=
  V *
    ((n : ℝ) * A * initializationFullEntryHiddenTaylorPhaseTail n r W H M *
        ((n : ℝ) * A * W +
          (n : ℝ) * A * W * initializationFullEntryHiddenTaylorPhaseTail n r W H M) +
      (R + (n : ℝ) * A) *
        ((n : ℝ) * A * W * initializationFullEntryHiddenTaylorPhaseTail n r W H M))

/-- On the full entry event, the hidden-Taylor score-comparison budget is at
most the explicit expression obtained by replacing the realized output-amplitude
`ℓ¹` norm with `n * A`. -/
theorem fullEntryEvent_initializationFullEntryHiddenTaylorScoreComparisonError_le
    {n r : ℕ} (B A W H R V : ℝ) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hR : 0 ≤ R) (hV : 0 ≤ V) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H) (M : ℕ) :
    initializationFullEntryHiddenTaylorScoreComparisonError W H R V z M ≤
      initializationFullEntryHiddenTaylorScoreComparisonEnvelope n r M A W H R V := by
  let L : ℝ := ∑ k, |(decodeInitialization z).2.outputAmplitude k|
  let X : ℝ := (n : ℝ) * A
  let ε : ℝ := initializationFullEntryHiddenTaylorPhaseTail n r W H M
  have hL : 0 ≤ L := by
    dsimp only [L]
    exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hX : 0 ≤ X := mul_nonneg (Nat.cast_nonneg n) hA
  have hL_le_X : L ≤ X := by
    dsimp only [L, X]
    simpa only [initializationOutputAmplitudeVector, decodeInitialization_outputAmplitude] using
      fullEntryEvent_sum_abs_initializationOutputAmplitudeVector_le B A W H z hz
  have hNH : 0 ≤ ((n : ℝ) + 1) * H :=
    mul_nonneg (add_nonneg (Nat.cast_nonneg n) (by norm_num)) hH
  have hε : 0 ≤ ε := by
    dsimp only [ε, initializationFullEntryHiddenTaylorPhaseTail]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg r) hW)
      (mul_nonneg (mul_nonneg (by norm_num) hNH) (pow_nonneg (by norm_num) _))
  have hLε : L * ε ≤ X * ε := mul_le_mul_of_nonneg_right hL_le_X hε
  have hLW : L * W ≤ X * W := mul_le_mul_of_nonneg_right hL_le_X hW
  have hLWε : L * W * ε ≤ X * W * ε := mul_le_mul_of_nonneg_right hLW hε
  have hsum : L * W + L * W * ε ≤ X * W + X * W * ε := add_le_add hLW hLWε
  have hfirst : L * ε * (L * W + L * W * ε) ≤ X * ε * (X * W + X * W * ε) := by
    apply mul_le_mul hLε hsum
    · exact add_nonneg (mul_nonneg hL hW) (mul_nonneg (mul_nonneg hL hW) hε)
    · exact mul_nonneg hX hε
  have hRplus : R + L ≤ R + X := by
    simpa only [add_comm] using add_le_add_left hL_le_X R
  have hsecond : (R + L) * (L * W * ε) ≤ (R + X) * (X * W * ε) := by
    apply mul_le_mul hRplus hLWε
    · exact mul_nonneg (mul_nonneg hL hW) hε
    · exact add_nonneg hR hX
  have hinner :
      L * ε * (L * W + L * W * ε) + (R + L) * (L * W * ε) ≤
        X * ε * (X * W + X * W * ε) + (R + X) * (X * W * ε) :=
    add_le_add hfirst hsecond
  change V * (L * ε * (L * W + L * W * ε) + (R + L) * (L * W * ε)) ≤
    V * (X * ε * (X * W + X * W * ε) + (R + X) * (X * W * ε))
  exact mul_le_mul_of_nonneg_left hinner hV

end

end MMNNTrain
