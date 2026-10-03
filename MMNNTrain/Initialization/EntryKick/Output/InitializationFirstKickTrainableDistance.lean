import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryGradientNormBound
import MMNNTrain.Model.Network.TrainableSpace

/-!
Full trainable-space movement of one exact population-gradient kick on the
full initialization entry event.
-/

namespace MMNNTrain

noncomputable section

/-- On the full entry event, the squared trainable distance of one exact
population-gradient step is bounded by `eta²` times the explicit four-block
population-gradient norm envelope. -/
theorem fullEntryEvent_trainableDistanceSq_populationGradientStep_le
    {n r : ℕ} (B A W H eta : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H)
    (target : RealTrigPolynomial) :
    trainableDistanceSq (decodeInitialization z).2
      (simultaneousStep (decodeInitialization z).2
        (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval) eta) ≤
      eta ^ 2 *
        ((B + (n : ℝ) * A + target.coefficientSum) ^ 2 +
          (n : ℝ) * (B + (n : ℝ) * A + target.coefficientSum) ^ 2 +
          (r : ℝ) * (((n : ℝ) * A * W) *
            (B + (n : ℝ) * A + target.coefficientSum)) ^ 2 +
          (r : ℝ) * (n : ℝ) * (((n : ℝ) * A * W) *
            (B + (n : ℝ) * A + target.coefficientSum)) ^ 2) := by
  rw [trainableDistanceSq_simultaneousStep]
  exact mul_le_mul_of_nonneg_left
    (fullEntryEvent_trainableNormSq_decodedPopulationGradient_le
      B A W H hB hA hW z hz target)
    (sq_nonneg eta)

end

end MMNNTrain
