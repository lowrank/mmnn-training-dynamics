import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryBounds
import MMNNTrain.Initialization.EntryKick.Output.InitializationFirstKickOutputMovement

/-!
Post-kick output-block envelopes on the full initialization entry event.
-/

namespace MMNNTrain

noncomputable section

/-- On the full entry event, the output bias after one exact
population-gradient kick is bounded by its entry threshold plus its movement
envelope. -/
theorem fullEntryEvent_abs_populationGradientStep_outputBias_le
    {n r : ℕ} (B A W H eta : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H)
    (target : RealTrigPolynomial) :
    |(simultaneousStep (decodeInitialization z).2
        (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval) eta).outputBias| ≤
      B + |eta| * (B + (n : ℝ) * A + target.coefficientSum) := by
  have houtput := fullEntryEvent_decoded_outputBlock_bounds B A W H z hz
  have hmovement := fullEntryEvent_abs_populationGradientStep_outputBias_displacement_le
    B A W H eta hB hA z hz target
  calc
    |(simultaneousStep (decodeInitialization z).2
        (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval) eta).outputBias| =
        |((simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval) eta).outputBias -
          (decodeInitialization z).2.outputBias) + (decodeInitialization z).2.outputBias| := by
          congr 1
          ring
    _ ≤ |(simultaneousStep (decodeInitialization z).2
        (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval) eta).outputBias -
          (decodeInitialization z).2.outputBias| + |(decodeInitialization z).2.outputBias| :=
      abs_add_le _ _
    _ ≤ |eta| * (B + (n : ℝ) * A + target.coefficientSum) + B :=
      add_le_add hmovement houtput.1
    _ = B + |eta| * (B + (n : ℝ) * A + target.coefficientSum) := by ring

/-- On the full entry event, every output amplitude after one exact
population-gradient kick is bounded by its entry threshold plus the same
movement envelope. -/
theorem fullEntryEvent_abs_populationGradientStep_outputAmplitude_le
    {n r : ℕ} (B A W H eta : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H)
    (target : RealTrigPolynomial) (k : Fin n) :
    |(simultaneousStep (decodeInitialization z).2
        (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval) eta).outputAmplitude k| ≤
      A + |eta| * (B + (n : ℝ) * A + target.coefficientSum) := by
  have houtput := fullEntryEvent_decoded_outputBlock_bounds B A W H z hz
  have hmovement := fullEntryEvent_abs_populationGradientStep_outputAmplitude_displacement_le
    B A W H eta hB hA z hz target k
  calc
    |(simultaneousStep (decodeInitialization z).2
        (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval) eta).outputAmplitude k| =
        |((simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval) eta).outputAmplitude k -
          (decodeInitialization z).2.outputAmplitude k) +
          (decodeInitialization z).2.outputAmplitude k| := by
          congr 1
          ring
    _ ≤ |(simultaneousStep (decodeInitialization z).2
        (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval) eta).outputAmplitude k -
          (decodeInitialization z).2.outputAmplitude k| +
          |(decodeInitialization z).2.outputAmplitude k| :=
      abs_add_le _ _
    _ ≤ |eta| * (B + (n : ℝ) * A + target.coefficientSum) + A :=
      add_le_add hmovement (houtput.2 k)
    _ = A + |eta| * (B + (n : ℝ) * A + target.coefficientSum) := by ring

end

end MMNNTrain
