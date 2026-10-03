import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryEvent
import MMNNTrain.Model.Calculus.ResidualBounds

/-!
Pointwise output and residual envelopes for decoded samples on the full
initialization entry event.
-/

namespace MMNNTrain

noncomputable section

/-- On the full entry event, decoded output-block bounds give the explicit
pointwise network envelope `B + n A`. -/
theorem fullEntryEvent_abs_decodedInitialization_network_le
    {n r : ℕ} (B A W H : ℝ) (_hB : 0 ≤ B) (_hA : 0 ≤ A)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H) (x : ℝ) :
    |network (decodeInitialization z).1 (decodeInitialization z).2 x| ≤
      B + (n : ℝ) * A := by
  have houtput := fullEntryEvent_decoded_outputBlock_bounds B A W H z hz
  have hamplitudeSum :
      (∑ k, |(decodeInitialization z).2.outputAmplitude k|) ≤ (n : ℝ) * A := by
    calc
      (∑ k, |(decodeInitialization z).2.outputAmplitude k|) ≤ ∑ _k : Fin n, A :=
        Finset.sum_le_sum fun k _ => houtput.2 k
      _ = (n : ℝ) * A := by simp
  calc
    |network (decodeInitialization z).1 (decodeInitialization z).2 x| ≤
        |(decodeInitialization z).2.outputBias| +
          ∑ k, |(decodeInitialization z).2.outputAmplitude k| :=
      abs_network_le_outputBias_add_amplitudeSum
        (decodeInitialization z).1 (decodeInitialization z).2 x
    _ ≤ B + (n : ℝ) * A := add_le_add houtput.1 hamplitudeSum

/-- On the full entry event, the residual against a fixed trigonometric target
has the pointwise envelope `B + n A + target.coefficientSum`. -/
theorem fullEntryEvent_abs_decodedInitialization_residual_le
    {n r : ℕ} (B A W H : ℝ) (_hB : 0 ≤ B) (_hA : 0 ≤ A)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H)
    (target : RealTrigPolynomial) (x : ℝ) :
    |residual (decodeInitialization z).1 (decodeInitialization z).2 target.eval x| ≤
      B + (n : ℝ) * A + target.coefficientSum := by
  have houtput := fullEntryEvent_decoded_outputBlock_bounds B A W H z hz
  have hamplitudeSum :
      (∑ k, |(decodeInitialization z).2.outputAmplitude k|) ≤ (n : ℝ) * A := by
    calc
      (∑ k, |(decodeInitialization z).2.outputAmplitude k|) ≤ ∑ _k : Fin n, A :=
        Finset.sum_le_sum fun k _ => houtput.2 k
      _ = (n : ℝ) * A := by simp
  calc
    |residual (decodeInitialization z).1 (decodeInitialization z).2 target.eval x| ≤
        |(decodeInitialization z).2.outputBias| +
          ∑ k, |(decodeInitialization z).2.outputAmplitude k| +
          (∑ k, ‖target.cosine k‖) + ∑ k, ‖target.sine k‖ :=
      abs_residual_trig_le_outputBias_add_amplitudeSum_add_coefficientSum
        (decodeInitialization z).1 (decodeInitialization z).2 target x
    _ = (|(decodeInitialization z).2.outputBias| +
          ∑ k, |(decodeInitialization z).2.outputAmplitude k|) +
        target.coefficientSum := by
          unfold RealTrigPolynomial.coefficientSum
          ring
    _ ≤ (B + (n : ℝ) * A) + target.coefficientSum :=
      add_le_add (add_le_add houtput.1 hamplitudeSum) (le_refl _)
    _ = B + (n : ℝ) * A + target.coefficientSum := by rfl

end

end MMNNTrain
