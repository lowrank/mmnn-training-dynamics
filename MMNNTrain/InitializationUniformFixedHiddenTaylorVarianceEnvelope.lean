import MMNNTrain.InitializationAllFrequencySupport
import MMNNTrain.InitializationHiddenTaylorVarianceEnvelope

/-!
The deterministic hidden Taylor variance envelope on the actual simultaneous
unit-frequency support event of the initialization law.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- On the simultaneous unit-frequency support event, every decoded
source-rescaled hidden Taylor derivative has variance proxy at most `4^m / 3`. -/
theorem sourceRescaledHiddenTaylorVarianceProxy_decodeInitialization_le_four_pow_div_three_of_mem_allInnerFrequencyUnitEvent
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) (m : ℕ) (hn : n ≠ 0)
    (hz : z ∈ allInnerFrequencyUnitEvent n r) :
    (sourceRescaledHiddenTaylorVarianceProxy (decodeInitialization z).1 m : ℝ) ≤
      (4 : ℝ) ^ m / 3 := by
  exact sourceRescaledHiddenTaylorVarianceProxy_le_four_pow_div_three
    (decodeInitialization z).1 m hn
    (decodeInitialization_innerFrequency_abs_le_one_of_mem_allInnerFrequencyUnitEvent z hz)

/-- The hidden Taylor variance envelope holds almost everywhere under the
actual finite initialization product law. -/
theorem ae_sourceRescaledHiddenTaylorVarianceProxy_decodeInitialization_le_four_pow_div_three
    {n r : ℕ} (m : ℕ) (hn : n ≠ 0) :
    ∀ᵐ z ∂(initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)),
      (sourceRescaledHiddenTaylorVarianceProxy (decodeInitialization z).1 m : ℝ) ≤
        (4 : ℝ) ^ m / 3 := by
  filter_upwards [ae_mem_allInnerFrequencyUnitEvent n r] with z hz
  exact sourceRescaledHiddenTaylorVarianceProxy_decodeInitialization_le_four_pow_div_three_of_mem_allInnerFrequencyUnitEvent
    z m hn hz

end

end MMNNTrain
