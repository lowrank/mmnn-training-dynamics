import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationNonAmplitudeLift

/-!
Measurability of the canonical non-amplitude environment representative.

This is the small structural input needed to express environment-only tail
events directly on the conditional strict-complement base space.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- Setting the finite output-amplitude block to zero is measurable as a map
from the complementary environment coordinates to a raw initialization
sample. -/
theorem measurable_nonAmplitudeEnvironmentLift (n r : ℕ) :
    Measurable (nonAmplitudeEnvironmentLift n r) := by
  apply measurable_pi_lambda _
  intro c
  unfold nonAmplitudeEnvironmentLift
  split_ifs with hc
  · exact measurable_const
  · exact measurable_pi_apply _

end

end MMNNTrain
