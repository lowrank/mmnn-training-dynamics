import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryEvent
import MMNNTrain.Model.Operators.TangentBounds

/-!
Deterministic hidden-block tangent-feature bounds on the full finite entry
event.  The compact fixed-block condition costs no additional probability here;
only the decoded amplitude and outer-weight coordinate bounds are used.
-/

namespace MMNNTrain

noncomputable section

private theorem fullEntryEvent_hiddenTangent_row_le
    {n r : ℕ} (B A W H : ℝ) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H) (i : Fin r) :
    ∑ k, |(decodeInitialization z).2.outputAmplitude k| *
      |(decodeInitialization z).1.outerWeight k i| ≤ (n : ℝ) * A * W := by
  have houtput := fullEntryEvent_decoded_outputBlock_bounds B A W H z hz
  have houter := fullEntryEvent_decoded_outerWeight_bounds B A W H z hz
  have hproduct_nonneg : 0 ≤ (n : ℝ) * A * W := by positivity
  calc
    ∑ k, |(decodeInitialization z).2.outputAmplitude k| *
        |(decodeInitialization z).1.outerWeight k i| ≤ ∑ _k : Fin n, A * W := by
      apply Finset.sum_le_sum
      intro k _
      calc
        |(decodeInitialization z).2.outputAmplitude k| *
            |(decodeInitialization z).1.outerWeight k i| ≤
            A * |(decodeInitialization z).1.outerWeight k i| :=
          mul_le_mul_of_nonneg_right (houtput.2 k) (abs_nonneg _)
        _ ≤ A * W :=
          mul_le_mul_of_nonneg_left (houter k i) hA
    _ = (n : ℝ) * A * W := by simp [mul_assoc]

/-- On the full entry event, every hidden tangent coefficient has the scalar
row envelope `n * A * W`. -/
theorem fullEntryEvent_abs_hiddenTangentCoefficient_le_scalar
    {n r : ℕ} (B A W H : ℝ) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H) (i : Fin r) (x : ℝ) :
    |hiddenTangentCoefficient (decodeInitialization z).1 (decodeInitialization z).2 i x| ≤
      (n : ℝ) * A * W := by
  exact (abs_hiddenTangentCoefficient_le (decodeInitialization z).1
    (decodeInitialization z).2 i x).trans
    (fullEntryEvent_hiddenTangent_row_le B A W H hA hW z hz i)

/-- The hidden-bias tangent-feature coordinate inherits the same full-entry
scalar envelope. -/
theorem fullEntryEvent_abs_networkTangentFeature_hiddenBias_le_scalar
    {n r : ℕ} (B A W H : ℝ) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H) (i : Fin r) (x : ℝ) :
    |(networkTangentFeature (decodeInitialization z).1 (decodeInitialization z).2 x).hiddenBias i| ≤
      (n : ℝ) * A * W := by
  exact (abs_networkTangentFeature_hiddenBias_le (decodeInitialization z).1
    (decodeInitialization z).2 i x).trans
    (fullEntryEvent_hiddenTangent_row_le B A W H hA hW z hz i)

/-- Each hidden-weight tangent-feature coordinate also obeys the full-entry
scalar envelope. -/
theorem fullEntryEvent_abs_networkTangentFeature_hiddenWeight_le_scalar
    {n r : ℕ} (B A W H : ℝ) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H) (i : Fin r) (j : Fin n) (x : ℝ) :
    |(networkTangentFeature (decodeInitialization z).1 (decodeInitialization z).2 x).hiddenWeight i j| ≤
      (n : ℝ) * A * W := by
  exact (abs_networkTangentFeature_hiddenWeight_le (decodeInitialization z).1
    (decodeInitialization z).2 i j x).trans
    (fullEntryEvent_hiddenTangent_row_le B A W H hA hW z hz i)

end

end MMNNTrain
