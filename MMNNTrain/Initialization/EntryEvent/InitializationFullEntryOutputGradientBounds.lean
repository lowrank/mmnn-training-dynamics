import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryBounds
import MMNNTrain.Model.Target.NormalizedIntegralBounds
import MMNNTrain.Model.Calculus.PopulationGradient

/-!
Coordinatewise output-block bounds for the concrete population gradient on the
full initialization entry event.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- On the full entry event, the output-bias coordinate of the decoded
population gradient is bounded by the explicit residual envelope. -/
theorem fullEntryEvent_abs_decodedPopulationGradient_outputBias_le
    {n r : ℕ} (B A W H : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H)
    (target : RealTrigPolynomial) :
    |(populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval).outputBias| ≤
      B + (n : ℝ) * A + target.coefficientSum := by
  rw [populationGradient_outputBias]
  apply abs_integral_normalizedIntervalMeasure_le_of_abs_le
  intro x
  change |residual (decodeInitialization z).1 (decodeInitialization z).2 target.eval x * 1| ≤ _
  simpa using fullEntryEvent_abs_decodedInitialization_residual_le
    B A W H hB hA z hz target x

/-- On the full entry event, every output-amplitude coordinate of the decoded
population gradient is bounded by the same explicit residual envelope. -/
theorem fullEntryEvent_abs_decodedPopulationGradient_outputAmplitude_le
    {n r : ℕ} (B A W H : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H)
    (target : RealTrigPolynomial) (k : Fin n) :
    |(populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval).outputAmplitude k| ≤
      B + (n : ℝ) * A + target.coefficientSum := by
  have hEnvelope : 0 ≤ B + (n : ℝ) * A + target.coefficientSum := by
    exact add_nonneg (add_nonneg hB (mul_nonneg (by positivity) hA))
      target.coefficientSum_nonneg
  rw [populationGradient_outputAmplitude]
  apply abs_integral_normalizedIntervalMeasure_le_of_abs_le
  intro x
  change |residual (decodeInitialization z).1 (decodeInitialization z).2 target.eval x *
    outerFeature (decodeInitialization z).1 (decodeInitialization z).2 k x| ≤ _
  rw [abs_mul]
  calc
    |residual (decodeInitialization z).1 (decodeInitialization z).2 target.eval x| *
        |outerFeature (decodeInitialization z).1 (decodeInitialization z).2 k x| ≤
        (B + (n : ℝ) * A + target.coefficientSum) *
          |outerFeature (decodeInitialization z).1 (decodeInitialization z).2 k x| :=
      mul_le_mul_of_nonneg_right
        (fullEntryEvent_abs_decodedInitialization_residual_le
          B A W H hB hA z hz target x)
        (abs_nonneg _)
    _ ≤ (B + (n : ℝ) * A + target.coefficientSum) * 1 :=
      mul_le_mul_of_nonneg_left
        (abs_outerFeature_le_one (decodeInitialization z).1 (decodeInitialization z).2 k x)
        hEnvelope
    _ = B + (n : ℝ) * A + target.coefficientSum := by ring

end

end MMNNTrain
