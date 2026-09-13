import MMNNTrain.FirstStepAlgebra
import MMNNTrain.InitializationFullEntryOutputGradientBounds

/-!
Exact first-kick output-block movement bounds on the full initialization entry
event.  No claim about hidden geometry or a lower bound is made here.
-/

namespace MMNNTrain

noncomputable section

/-- On the full entry event, the population-gradient kick moves the decoded
output bias by at most the step size times the explicit residual envelope. -/
theorem fullEntryEvent_abs_populationGradientStep_outputBias_displacement_le
    {n r : ℕ} (B A W H eta : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H)
    (target : RealTrigPolynomial) :
    |(simultaneousStep (decodeInitialization z).2
        (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval) eta).outputBias -
        (decodeInitialization z).2.outputBias| ≤
      |eta| * (B + (n : ℝ) * A + target.coefficientSum) := by
  rw [populationGradientStep_outputBias]
  rw [← populationGradient_outputBias]
  rw [show (decodeInitialization z).2.outputBias - eta *
      (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval).outputBias -
      (decodeInitialization z).2.outputBias =
      -eta * (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval).outputBias by
        ring, abs_mul, abs_neg]
  exact mul_le_mul_of_nonneg_left
    (fullEntryEvent_abs_decodedPopulationGradient_outputBias_le
      B A W H hB hA z hz target)
    (abs_nonneg _)

/-- On the full entry event, every decoded output amplitude moves by at most
the step size times the same explicit residual envelope. -/
theorem fullEntryEvent_abs_populationGradientStep_outputAmplitude_displacement_le
    {n r : ℕ} (B A W H eta : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H)
    (target : RealTrigPolynomial) (k : Fin n) :
    |(simultaneousStep (decodeInitialization z).2
        (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval) eta).outputAmplitude k -
        (decodeInitialization z).2.outputAmplitude k| ≤
      |eta| * (B + (n : ℝ) * A + target.coefficientSum) := by
  rw [populationGradientStep_outputAmplitude]
  rw [← populationGradient_outputAmplitude]
  rw [show (decodeInitialization z).2.outputAmplitude k - eta *
      (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval).outputAmplitude k -
      (decodeInitialization z).2.outputAmplitude k =
      -eta * (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval).outputAmplitude k by
        ring, abs_mul, abs_neg]
  exact mul_le_mul_of_nonneg_left
    (fullEntryEvent_abs_decodedPopulationGradient_outputAmplitude_le
      B A W H hB hA z hz target k)
    (abs_nonneg _)

end

end MMNNTrain
