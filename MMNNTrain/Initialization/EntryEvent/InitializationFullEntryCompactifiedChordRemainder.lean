import MMNNTrain.Initialization.EntryEvent.InitializationBasicEntryUniformChord
import MMNNTrain.Initialization.Fields.Score.InitializationCompactifiedChordQuadraticRemainder
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryEvent

/-!
Deterministic entry-event control of the nonlinear compactified-chord score
remainder.

The exact compactified score is source-linear plus a quadratic amplitude term.
This file specializes the previously proved weighted `ℓ¹` estimate to a raw
initialization sample in the full finite entry event.  It is deliberately a
pointwise event implication, not an anti-concentration or Gaussian claim for
the complete score.
-/

namespace MMNNTrain

noncomputable section

/-- On the full entry event, the initialized output-amplitude vector has the
expected finite `ℓ¹` envelope. -/
theorem fullEntryEvent_sum_abs_initializationOutputAmplitudeVector_le
    {n r : ℕ} (B A W H : ℝ) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H) :
    (∑ k, |initializationOutputAmplitudeVector n r z k|) ≤ (n : ℝ) * A := by
  have houtput := fullEntryEvent_decoded_outputBlock_bounds B A W H z hz
  calc
    (∑ k, |initializationOutputAmplitudeVector n r z k|) ≤ ∑ _k : Fin n, A := by
      apply Finset.sum_le_sum
      intro k _
      simpa only [initializationOutputAmplitudeVector, decodeInitialization_outputAmplitude] using
        houtput.2 k
    _ = (n : ℝ) * A := by simp

/-- The same event bounds one output-amplitude/outer-weight row pairing by
`n A W`. -/
theorem fullEntryEvent_sum_abs_initializationOutputAmplitudeVector_mul_outerWeight_le
    {n r : ℕ} (B A W H : ℝ) (hA : 0 ≤ A)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H)
    (i : Fin r) :
    (∑ l, |initializationOutputAmplitudeVector n r z l| *
      |initialOuterWeightFromEnvironment (nonAmplitudeEnvironmentTuple n r z) l i|) ≤
      (n : ℝ) * A * W := by
  have houtput := fullEntryEvent_decoded_outputBlock_bounds B A W H z hz
  have houter := fullEntryEvent_decoded_outerWeight_bounds B A W H z hz
  calc
    (∑ l, |initializationOutputAmplitudeVector n r z l| *
        |initialOuterWeightFromEnvironment (nonAmplitudeEnvironmentTuple n r z) l i|) =
        ∑ l, |(decodeInitialization z).2.outputAmplitude l| *
          |(decodeInitialization z).1.outerWeight l i| := by
      apply Finset.sum_congr rfl
      intro l _
      rw [initialOuterWeightFromEnvironment_nonAmplitudeEnvironmentTuple]
      rfl
    _ ≤ ∑ _l : Fin n, A * W := by
      apply Finset.sum_le_sum
      intro l _
      apply mul_le_mul (houtput.2 l) (houter l i)
      · exact abs_nonneg _
      · exact hA
    _ = (n : ℝ) * A * W := by simp [mul_assoc]

/-- On the full entry event, the exact nonlinear compactified-chord score
remainder is at most `n² A² W` in absolute value.  The unit-frequency input
is obtained from the packaged compact fixed-block support. -/
theorem fullEntryEvent_abs_initialHiddenKickCompactifiedChordQuadraticRemainder_le
    {n r : ℕ} (hn : 0 < n) (B A W H : ℝ) (hA : 0 ≤ A)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H)
    (x y : ℝ) (i : Fin r) :
    |initialHiddenKickCompactifiedChordQuadraticRemainder
        (nonAmplitudeEnvironmentTuple n r z) (decodeInitialization z).1 x y i
        (initializationOutputAmplitudeVector n r z)| ≤
      (n : ℝ) ^ 2 * A ^ 2 * W := by
  have hfrequency : ∀ j, |(decodeInitialization z).1.innerFrequency j| ≤ 1 := by
    apply decodeInitialization_innerFrequency_abs_le_one_of_mem_allInnerFrequencyUnitEvent z
    exact basicEntryUniformSupportEvent_mem_allInnerFrequencyUnitEvent B A W z
      (fullEntryEvent_mem_basicEntryUniformSupportEvent B A W H z hz)
  have hsum := fullEntryEvent_sum_abs_initializationOutputAmplitudeVector_le B A W H z hz
  have hweighted :=
    fullEntryEvent_sum_abs_initializationOutputAmplitudeVector_mul_outerWeight_le
      B A W H hA z hz i
  calc
    |initialHiddenKickCompactifiedChordQuadraticRemainder
        (nonAmplitudeEnvironmentTuple n r z) (decodeInitialization z).1 x y i
        (initializationOutputAmplitudeVector n r z)| ≤
        (∑ k, |initializationOutputAmplitudeVector n r z k|) *
          ∑ l, |initializationOutputAmplitudeVector n r z l| *
            |initialOuterWeightFromEnvironment (nonAmplitudeEnvironmentTuple n r z) l i| :=
      abs_initialHiddenKickCompactifiedChordQuadraticRemainder_le hn
        (nonAmplitudeEnvironmentTuple n r z) (decodeInitialization z).1 x y hfrequency i
        (initializationOutputAmplitudeVector n r z)
    _ ≤ ((n : ℝ) * A) * ((n : ℝ) * A * W) := by
      apply mul_le_mul hsum hweighted
      · exact Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
      · exact mul_nonneg (by positivity) hA
    _ = (n : ℝ) ^ 2 * A ^ 2 * W := by ring

/-- Summing the preceding coordinate estimate gives a deterministic
compactified-chord quadratic-remainder energy envelope on the same event. -/
theorem fullEntryEvent_sum_sq_initialHiddenKickCompactifiedChordQuadraticRemainder_le
    {n r : ℕ} (hn : 0 < n) (B A W H : ℝ) (hA : 0 ≤ A)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H)
    (x y : ℝ) :
    (∑ i, (initialHiddenKickCompactifiedChordQuadraticRemainder
      (nonAmplitudeEnvironmentTuple n r z) (decodeInitialization z).1 x y i
      (initializationOutputAmplitudeVector n r z)) ^ 2) ≤
      (r : ℝ) * ((n : ℝ) ^ 2 * A ^ 2 * W) ^ 2 := by
  calc
    ∑ i, (initialHiddenKickCompactifiedChordQuadraticRemainder
        (nonAmplitudeEnvironmentTuple n r z) (decodeInitialization z).1 x y i
        (initializationOutputAmplitudeVector n r z)) ^ 2 ≤
        ∑ _i : Fin r, ((n : ℝ) ^ 2 * A ^ 2 * W) ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      have hcoordinate :=
        fullEntryEvent_abs_initialHiddenKickCompactifiedChordQuadraticRemainder_le
          hn B A W H hA z hz x y i
      have hbound_nonneg : 0 ≤ (n : ℝ) ^ 2 * A ^ 2 * W :=
        (abs_nonneg _).trans hcoordinate
      rw [← sq_abs]
      exact (sq_le_sq₀ (abs_nonneg _) hbound_nonneg).mpr
        hcoordinate
    _ = (r : ℝ) * ((n : ℝ) ^ 2 * A ^ 2 * W) ^ 2 := by simp

end

end MMNNTrain
