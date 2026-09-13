import MMNNTrain.InitializationFullEntryEvent
import MMNNTrain.InitializationBasicEntryUniformChord
import MMNNTrain.InitializationBasicEntryCrossBounds

/-!
Scalar source-chord and tangent-kernel envelopes on the full finite entry
event.  The estimates only specialize existing deterministic chord bounds.
-/

namespace MMNNTrain

noncomputable section

/-- On the full entry event, the finite weighted network chord envelope is
at most `n² r A W H`.  No sign condition on `H` is needed: membership in the
tail complement itself supplies every hidden-weight upper bound. -/
private theorem fullEntryEvent_weighted_networkEnvelope_le
    {n r : ℕ} (B A W H : ℝ) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H) :
    (∑ k, |(decodeInitialization z).2.outputAmplitude k| *
        (∑ i, |(decodeInitialization z).1.outerWeight k i| *
          ∑ j, |(decodeInitialization z).2.hiddenWeight i j|)) ≤
      (n : ℝ) ^ 2 * (r : ℝ) * A * W * H := by
  have hout := fullEntryEvent_decoded_outputBlock_bounds B A W H z hz
  have houter := fullEntryEvent_decoded_outerWeight_bounds B A W H z hz
  have hremaining := fullEntryEvent_decoded_remainingTrainable_bounds B A W H z hz
  have hinner (i : Fin r) :
      ∑ j, |(decodeInitialization z).2.hiddenWeight i j| ≤ (n : ℝ) * H := by
    calc
      ∑ j, |(decodeInitialization z).2.hiddenWeight i j| ≤ ∑ _j : Fin n, H := by
        apply Finset.sum_le_sum
        intro j _
        exact le_of_lt (hremaining.2.2 i j)
      _ = (n : ℝ) * H := by simp
  have houterSum (k : Fin n) :
      ∑ i, |(decodeInitialization z).1.outerWeight k i| *
        ∑ j, |(decodeInitialization z).2.hiddenWeight i j| ≤
        (r : ℝ) * W * ((n : ℝ) * H) := by
    calc
      ∑ i, |(decodeInitialization z).1.outerWeight k i| *
          ∑ j, |(decodeInitialization z).2.hiddenWeight i j| ≤
          ∑ _i : Fin r, W * ((n : ℝ) * H) := by
        apply Finset.sum_le_sum
        intro i _
        apply mul_le_mul (houter k i) (hinner i)
        · apply Finset.sum_nonneg
          intro j _
          exact abs_nonneg _
        · exact hW
      _ = (r : ℝ) * W * ((n : ℝ) * H) := by simp [mul_assoc]
  calc
    ∑ k, |(decodeInitialization z).2.outputAmplitude k| *
        (∑ i, |(decodeInitialization z).1.outerWeight k i| *
          ∑ j, |(decodeInitialization z).2.hiddenWeight i j|) ≤
        ∑ _k : Fin n, A * ((r : ℝ) * W * ((n : ℝ) * H)) := by
      apply Finset.sum_le_sum
      intro k _
      apply mul_le_mul (hout.2 k) (houterSum k)
      · apply Finset.sum_nonneg
        intro i _
        exact mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      · exact hA
    _ = (n : ℝ) ^ 2 * (r : ℝ) * A * W * H := by
      simp [mul_assoc]
      ring

/-- The full event gives the scalar MMNN network chord bound
`n² r A W H |x-y|`. -/
theorem fullEntryEvent_abs_decodedInitialization_network_sub_le_scalar
    {n r : ℕ} (B A W H : ℝ) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H) (x y : ℝ) :
    |network (decodeInitialization z).1 (decodeInitialization z).2 x -
        network (decodeInitialization z).1 (decodeInitialization z).2 y| ≤
      ((n : ℝ) ^ 2 * (r : ℝ) * A * W * H) * |x - y| := by
  have hraw := basicEntryUniformSupportEvent_abs_decodedInitialization_network_sub_le
    B A W z (fullEntryEvent_mem_basicEntryUniformSupportEvent B A W H z hz) x y
  have henvelope := fullEntryEvent_weighted_networkEnvelope_le B A W H hA hW z hz
  calc
    |network (decodeInitialization z).1 (decodeInitialization z).2 x -
        network (decodeInitialization z).1 (decodeInitialization z).2 y| ≤
        |x - y| * ∑ k, |(decodeInitialization z).2.outputAmplitude k| *
          (∑ i, |(decodeInitialization z).1.outerWeight k i| *
            ∑ j, |(decodeInitialization z).2.hiddenWeight i j|) := hraw
    _ ≤ |x - y| * ((n : ℝ) ^ 2 * (r : ℝ) * A * W * H) :=
      mul_le_mul_of_nonneg_left henvelope (abs_nonneg _)
    _ = ((n : ℝ) ^ 2 * (r : ℝ) * A * W * H) * |x - y| := by ring

/-- The full event gives the scalar residual chord bound obtained by adding
the target's finite Fourier Lipschitz envelope. -/
theorem fullEntryEvent_abs_decodedInitialization_residual_sub_le_scalar
    {n r : ℕ} (target : RealTrigPolynomial) (B A W H : ℝ)
    (hA : 0 ≤ A) (hW : 0 ≤ W) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H) (x y : ℝ) :
    |residual (decodeInitialization z).1 (decodeInitialization z).2 target.eval x -
        residual (decodeInitialization z).1 (decodeInitialization z).2 target.eval y| ≤
      (((n : ℝ) ^ 2 * (r : ℝ) * A * W * H) + target.lipschitzEnvelope) * |x - y| := by
  calc
    |residual (decodeInitialization z).1 (decodeInitialization z).2 target.eval x -
        residual (decodeInitialization z).1 (decodeInitialization z).2 target.eval y| =
        |(network (decodeInitialization z).1 (decodeInitialization z).2 x -
          network (decodeInitialization z).1 (decodeInitialization z).2 y) -
          (target.eval x - target.eval y)| := by
            simp only [residual]
            ring_nf
    _ ≤ |network (decodeInitialization z).1 (decodeInitialization z).2 x -
          network (decodeInitialization z).1 (decodeInitialization z).2 y| +
          |target.eval x - target.eval y| := abs_sub _ _
    _ ≤ ((n : ℝ) ^ 2 * (r : ℝ) * A * W * H) * |x - y| +
          target.lipschitzEnvelope * |x - y| :=
      add_le_add
        (fullEntryEvent_abs_decodedInitialization_network_sub_le_scalar
          B A W H hA hW z hz x y)
        (target.abs_eval_sub_le_lipschitzEnvelope x y)
    _ = (((n : ℝ) ^ 2 * (r : ℝ) * A * W * H) + target.lipschitzEnvelope) *
          |x - y| := by ring

/-- The full event also transfers the basic tangent-kernel cross envelope
without any new analytic estimate. -/
theorem fullEntryEvent_abs_decoded_tangentKernel_le
    {n r : ℕ} (B A W H : ℝ) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H) (x y : ℝ) :
    |tangentKernel (decodeInitialization z).1 (decodeInitialization z).2 x y| ≤
      1 + (n : ℝ) + ((n : ℝ) + 1) * (r : ℝ) * ((n : ℝ) * A * W) ^ 2 := by
  apply basicEntryEvent_abs_decoded_tangentKernel_le B A W hA hW z
  exact (show z ∈ basicEntryEvent n r B A W ∩ allUniformFixedBlockEvent n r from
    fullEntryEvent_mem_basicEntryUniformSupportEvent B A W H z hz).1

end

end MMNNTrain
