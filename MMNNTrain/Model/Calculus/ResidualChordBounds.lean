import MMNNTrain.Model.Calculus.NetworkChordBounds
import MMNNTrain.Model.Target.TargetChordBounds

/-!
Deterministic source-chord control for residuals against the fixed
trigonometric target.
-/

namespace MMNNTrain

noncomputable section

/-- The finite source Lipschitz envelope supplied by the MMNN network chord
bound under unit-bounded inner frequencies. -/
def networkLipschitzEnvelope {n r : ℕ} (fixed : FixedParameters n r)
    (trainable : TrainableParameters n r) : ℝ :=
  ∑ k, |trainable.outputAmplitude k| *
    (∑ i, |fixed.outerWeight k i| * ∑ j, |trainable.hiddenWeight i j|)

/-- Under unit-bounded inner frequencies, the residual chord is bounded by
the sum of the network and target finite Lipschitz envelopes. -/
theorem abs_residual_sub_le_network_add_target_lipschitzEnvelope
    {n r : ℕ} (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (target : RealTrigPolynomial) (x y : ℝ)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1) :
    |residual fixed trainable target.eval x - residual fixed trainable target.eval y| ≤
      (networkLipschitzEnvelope fixed trainable + target.lipschitzEnvelope) * |x - y| := by
  have hnetwork : |network fixed trainable x - network fixed trainable y| ≤
      networkLipschitzEnvelope fixed trainable * |x - y| := by
    simpa only [networkLipschitzEnvelope, mul_comm] using
      abs_network_sub_le_weighted_outer_hidden_sum_of_abs_innerFrequency_le_one
        fixed trainable x y hfrequency
  calc
    |residual fixed trainable target.eval x - residual fixed trainable target.eval y| =
        |(network fixed trainable x - network fixed trainable y) -
          (target.eval x - target.eval y)| := by
            simp only [residual]
            ring_nf
    _ ≤ |network fixed trainable x - network fixed trainable y| +
          |target.eval x - target.eval y| := abs_sub _ _
    _ ≤ networkLipschitzEnvelope fixed trainable * |x - y| +
          target.lipschitzEnvelope * |x - y| :=
      add_le_add hnetwork (target.abs_eval_sub_le_lipschitzEnvelope x y)
    _ = (networkLipschitzEnvelope fixed trainable + target.lipschitzEnvelope) *
          |x - y| := by ring

end

end MMNNTrain
