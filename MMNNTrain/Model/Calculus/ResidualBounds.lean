import MMNNTrain.Model.Calculus.NetworkBounds
import MMNNTrain.Model.Target.TargetRegularity

/-!
Deterministic pointwise residual envelopes.  These combine the finite-width
network bound with the coefficient `ℓ¹` bound for a fixed trigonometric
target, without invoking any random-initialization or shell hypothesis.
-/

namespace MMNNTrain

noncomputable section

/-- The residual against a fixed trigonometric target is bounded pointwise by
the `ℓ¹` envelopes of the output block and target coefficients. -/
theorem abs_residual_trig_le_outputBias_add_amplitudeSum_add_coefficientSum
    {n r : ℕ} (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (target : RealTrigPolynomial) (x : ℝ) :
    |residual fixed trainable target.eval x| ≤
      |trainable.outputBias| + ∑ k, |trainable.outputAmplitude k| +
        (∑ k, ‖target.cosine k‖) + ∑ k, ‖target.sine k‖ := by
  have htarget : |target.eval x| ≤
      (∑ k, ‖target.cosine k‖) + ∑ k, ‖target.sine k‖ := by
    simpa only [Real.norm_eq_abs] using target.norm_eval_le_coefficient_sum x
  calc
    |residual fixed trainable target.eval x| =
        |network fixed trainable x - target.eval x| := rfl
    _ ≤ |network fixed trainable x| + |target.eval x| := by
      simpa using (abs_sub_le (network fixed trainable x) 0 (target.eval x))
    _ ≤ (|trainable.outputBias| + ∑ k, |trainable.outputAmplitude k|) +
        ((∑ k, ‖target.cosine k‖) + ∑ k, ‖target.sine k‖) :=
      add_le_add (abs_network_le_outputBias_add_amplitudeSum fixed trainable x) htarget
    _ = |trainable.outputBias| + ∑ k, |trainable.outputAmplitude k| +
        (∑ k, ‖target.cosine k‖) + ∑ k, ‖target.sine k‖ := by ring

end

end MMNNTrain
