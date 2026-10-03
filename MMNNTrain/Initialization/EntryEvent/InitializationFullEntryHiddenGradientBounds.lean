import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryBounds
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryTangentBounds
import MMNNTrain.Model.Target.NormalizedIntegralBounds
import MMNNTrain.Model.Calculus.PopulationGradient

/-!
Coordinatewise hidden-block upper bounds for the concrete population-gradient
candidate on the full initialization entry event.  These are upper bounds
only; no gradient-norm lower shell is asserted here.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- On the full entry event, every decoded hidden-bias population-gradient
coordinate is bounded by the hidden tangent scalar times the residual
envelope. -/
theorem fullEntryEvent_abs_decodedPopulationGradient_hiddenBias_le
    {n r : ℕ} (B A W H : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H)
    (target : RealTrigPolynomial) (i : Fin r) :
    |(populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval).hiddenBias i| ≤
      ((n : ℝ) * A * W) * (B + (n : ℝ) * A + target.coefficientSum) := by
  have hEnvelope : 0 ≤ B + (n : ℝ) * A + target.coefficientSum := by
    exact add_nonneg (add_nonneg hB (mul_nonneg (by positivity) hA))
      target.coefficientSum_nonneg
  rw [populationGradient_hiddenBias]
  apply abs_integral_normalizedIntervalMeasure_le_of_abs_le
  intro x
  rw [abs_mul]
  calc
    |residual (decodeInitialization z).1 (decodeInitialization z).2 target.eval x| *
        |(networkTangentFeature (decodeInitialization z).1 (decodeInitialization z).2 x).hiddenBias i| ≤
        (B + (n : ℝ) * A + target.coefficientSum) *
          |(networkTangentFeature (decodeInitialization z).1 (decodeInitialization z).2 x).hiddenBias i| :=
      mul_le_mul_of_nonneg_right
        (fullEntryEvent_abs_decodedInitialization_residual_le
          B A W H hB hA z hz target x)
        (abs_nonneg _)
    _ ≤ (B + (n : ℝ) * A + target.coefficientSum) * ((n : ℝ) * A * W) :=
      mul_le_mul_of_nonneg_left
        (fullEntryEvent_abs_networkTangentFeature_hiddenBias_le_scalar
          B A W H hA hW z hz i x)
        hEnvelope
    _ = ((n : ℝ) * A * W) * (B + (n : ℝ) * A + target.coefficientSum) := by ring

/-- On the full entry event, every decoded hidden-weight population-gradient
coordinate obeys the same hidden tangent scalar times residual envelope. -/
theorem fullEntryEvent_abs_decodedPopulationGradient_hiddenWeight_le
    {n r : ℕ} (B A W H : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H)
    (target : RealTrigPolynomial) (i : Fin r) (j : Fin n) :
    |(populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval).hiddenWeight i j| ≤
      ((n : ℝ) * A * W) * (B + (n : ℝ) * A + target.coefficientSum) := by
  have hEnvelope : 0 ≤ B + (n : ℝ) * A + target.coefficientSum := by
    exact add_nonneg (add_nonneg hB (mul_nonneg (by positivity) hA))
      target.coefficientSum_nonneg
  rw [populationGradient_hiddenWeight]
  apply abs_integral_normalizedIntervalMeasure_le_of_abs_le
  intro x
  rw [abs_mul]
  calc
    |residual (decodeInitialization z).1 (decodeInitialization z).2 target.eval x| *
        |(networkTangentFeature (decodeInitialization z).1 (decodeInitialization z).2 x).hiddenWeight i j| ≤
        (B + (n : ℝ) * A + target.coefficientSum) *
          |(networkTangentFeature (decodeInitialization z).1 (decodeInitialization z).2 x).hiddenWeight i j| :=
      mul_le_mul_of_nonneg_right
        (fullEntryEvent_abs_decodedInitialization_residual_le
          B A W H hB hA z hz target x)
        (abs_nonneg _)
    _ ≤ (B + (n : ℝ) * A + target.coefficientSum) * ((n : ℝ) * A * W) :=
      mul_le_mul_of_nonneg_left
        (fullEntryEvent_abs_networkTangentFeature_hiddenWeight_le_scalar
          B A W H hA hW z hz i j x)
        hEnvelope
    _ = ((n : ℝ) * A * W) * (B + (n : ℝ) * A + target.coefficientSum) := by ring

end

end MMNNTrain
