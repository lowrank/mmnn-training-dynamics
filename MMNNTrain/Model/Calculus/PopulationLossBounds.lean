import MMNNTrain.Model.Calculus.ResidualBounds

/-!
Deterministic population-loss envelopes for the concrete trigonometric MMNN.
They turn the pointwise finite synthesis bound into an exact normalized-loss
bound, leaving the probabilistic smallness of the random envelope separate.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The population loss is controlled by the square of the explicit finite
residual envelope consisting of output and target coefficient `ℓ¹` sizes. -/
theorem populationLoss_trig_le_outputBias_amplitude_coefficient_envelope_sq
    {n r : ℕ} (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (target : RealTrigPolynomial) :
    populationLoss fixed trainable target.eval ≤
      (1 / 2 : ℝ) *
        (|trainable.outputBias| + ∑ k, |trainable.outputAmplitude k| +
          (∑ k, ‖target.cosine k‖) + ∑ k, ‖target.sine k‖) ^ 2 := by
  let B : ℝ := |trainable.outputBias| + ∑ k, |trainable.outputAmplitude k| +
    (∑ k, ‖target.cosine k‖) + ∑ k, ‖target.sine k‖
  have hB : 0 ≤ B := by
    dsimp [B]
    positivity
  have hpoint (x : ℝ) : residual fixed trainable target.eval x ^ 2 ≤ B ^ 2 := by
    apply (sq_le_sq (a := residual fixed trainable target.eval x) (b := B)).mpr
    rw [abs_of_nonneg hB]
    exact abs_residual_trig_le_outputBias_add_amplitudeSum_add_coefficientSum
      fixed trainable target x
  have hintegral :
      (∫ x, residual fixed trainable target.eval x ^ 2 ∂normalizedIntervalMeasure) ≤
        ∫ _x, B ^ 2 ∂normalizedIntervalMeasure := by
    apply integral_mono
    · exact integrable_residual_sq_trig_normalizedIntervalMeasure fixed trainable target
    · exact @integrable_const ℝ ℝ _ normalizedIntervalMeasure _ ⟨by
        rw [normalizedIntervalMeasure_univ]
        norm_num⟩ (B ^ 2)
    · exact hpoint
  have hconst : (∫ _x, B ^ 2 ∂normalizedIntervalMeasure) = B ^ 2 := by
    rw [integral_const]
    rw [show normalizedIntervalMeasure.real Set.univ = 1 by
      rw [Measure.real, normalizedIntervalMeasure_univ]
      norm_num]
    ring
  unfold populationLoss populationNormSq
  rw [show |trainable.outputBias| + ∑ k, |trainable.outputAmplitude k| +
      (∑ k, ‖target.cosine k‖) + ∑ k, ‖target.sine k‖ = B by rfl]
  exact mul_le_mul_of_nonneg_left (hintegral.trans_eq hconst) (by norm_num)

end

end MMNNTrain
