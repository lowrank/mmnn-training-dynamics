import MMNNTrain.Model.Initialization.InitializationAllFrequencySupport
import MMNNTrain.Model.Calculus.NetworkChordBounds

/-!
The deterministic MMNN network chord estimate specialized to decoded
initialization samples on their simultaneous unit-frequency support event.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- A decoded initialization sample in the simultaneous frequency-support
event obeys the deterministic full-network chord estimate. -/
theorem abs_decodedInitialization_network_sub_le_weighted_outer_hidden_sum_of_mem
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ allInnerFrequencyUnitEvent n r) (x y : ℝ) :
    |network (decodeInitialization z).1 (decodeInitialization z).2 x -
        network (decodeInitialization z).1 (decodeInitialization z).2 y| ≤
      |x - y| * ∑ k, |(decodeInitialization z).2.outputAmplitude k| *
        (∑ i, |(decodeInitialization z).1.outerWeight k i| *
          ∑ j, |(decodeInitialization z).2.hiddenWeight i j|) := by
  exact abs_network_sub_le_weighted_outer_hidden_sum_of_abs_innerFrequency_le_one
    (decodeInitialization z).1 (decodeInitialization z).2 x y
    (decodeInitialization_innerFrequency_abs_le_one_of_mem_allInnerFrequencyUnitEvent z hz)

/-- The decoded initialized network obeys the same exact chord estimate almost
everywhere under the actual finite product initialization law. -/
theorem ae_abs_decodedInitialization_network_sub_le_weighted_outer_hidden_sum
    (n r : ℕ) (x y : ℝ) :
    ∀ᵐ z ∂(initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)),
      |network (decodeInitialization z).1 (decodeInitialization z).2 x -
          network (decodeInitialization z).1 (decodeInitialization z).2 y| ≤
        |x - y| * ∑ k, |(decodeInitialization z).2.outputAmplitude k| *
          (∑ i, |(decodeInitialization z).1.outerWeight k i| *
            ∑ j, |(decodeInitialization z).2.hiddenWeight i j|) := by
  filter_upwards [ae_mem_allInnerFrequencyUnitEvent n r] with z hz
  exact abs_decodedInitialization_network_sub_le_weighted_outer_hidden_sum_of_mem z hz x y

end

end MMNNTrain
