import MMNNTrain.Model.Calculus.PopulationLossBounds

/-!
Deterministic entry-loss estimates from coordinatewise bounds on the two
output blocks.  Probability estimates may later supply these hypotheses.
-/

namespace MMNNTrain

noncomputable section

namespace RealTrigPolynomial

/-- The finite coefficient `ℓ¹` envelope controlling a trigonometric target
pointwise. -/
def coefficientSum (target : RealTrigPolynomial) : ℝ :=
  (∑ k, ‖target.cosine k‖) + ∑ k, ‖target.sine k‖

/-- The target coefficient envelope is nonnegative. -/
theorem coefficientSum_nonneg (target : RealTrigPolynomial) :
    0 ≤ target.coefficientSum := by
  unfold coefficientSum
  positivity

end RealTrigPolynomial

/-- Coordinatewise output-block bounds give a sharpened deterministic
population-loss envelope at entry. -/
theorem populationLoss_trig_le_entry_envelope_sq
    {n r : ℕ} (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (target : RealTrigPolynomial) (B A : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (houtputBias : |trainable.outputBias| ≤ B)
    (houtputAmplitude : ∀ k, |trainable.outputAmplitude k| ≤ A) :
    populationLoss fixed trainable target.eval ≤
      (1 / 2 : ℝ) * (B + (n : ℝ) * A + target.coefficientSum) ^ 2 := by
  have hamplitudeSum :
      (∑ k, |trainable.outputAmplitude k|) ≤ (n : ℝ) * A := by
    calc
      (∑ k, |trainable.outputAmplitude k|) ≤ ∑ _k : Fin n, A :=
        Finset.sum_le_sum fun k _ => houtputAmplitude k
      _ = (n : ℝ) * A := by simp
  have henvelope :
      |trainable.outputBias| + ∑ k, |trainable.outputAmplitude k| +
          (∑ k, ‖target.cosine k‖) + ∑ k, ‖target.sine k‖ ≤
        B + (n : ℝ) * A + target.coefficientSum := by
    calc
      |trainable.outputBias| + ∑ k, |trainable.outputAmplitude k| +
          (∑ k, ‖target.cosine k‖) + ∑ k, ‖target.sine k‖ =
          (|trainable.outputBias| + ∑ k, |trainable.outputAmplitude k|) +
            ((∑ k, ‖target.cosine k‖) + ∑ k, ‖target.sine k‖) := by ring
      _ ≤ (B + (n : ℝ) * A) +
          ((∑ k, ‖target.cosine k‖) + ∑ k, ‖target.sine k‖) :=
        add_le_add (add_le_add houtputBias hamplitudeSum) (le_refl _)
      _ = B + (n : ℝ) * A + target.coefficientSum := by rfl
  have hsource_nonneg :
      0 ≤ |trainable.outputBias| + ∑ k, |trainable.outputAmplitude k| +
        (∑ k, ‖target.cosine k‖) + ∑ k, ‖target.sine k‖ := by
    positivity
  have hentry_nonneg : 0 ≤ B + (n : ℝ) * A + target.coefficientSum := by
    exact add_nonneg (add_nonneg hB (mul_nonneg (by positivity) hA))
      target.coefficientSum_nonneg
  have hsquare :
      (|trainable.outputBias| + ∑ k, |trainable.outputAmplitude k| +
          (∑ k, ‖target.cosine k‖) + ∑ k, ‖target.sine k‖) ^ 2 ≤
        (B + (n : ℝ) * A + target.coefficientSum) ^ 2 :=
    (sq_le_sq₀ hsource_nonneg hentry_nonneg).2 henvelope
  calc
    populationLoss fixed trainable target.eval ≤
        (1 / 2 : ℝ) *
          (|trainable.outputBias| + ∑ k, |trainable.outputAmplitude k| +
            (∑ k, ‖target.cosine k‖) + ∑ k, ‖target.sine k‖) ^ 2 :=
      populationLoss_trig_le_outputBias_amplitude_coefficient_envelope_sq
        fixed trainable target
    _ ≤ (1 / 2 : ℝ) * (B + (n : ℝ) * A + target.coefficientSum) ^ 2 :=
      mul_le_mul_of_nonneg_left hsquare (by norm_num)

end

end MMNNTrain
