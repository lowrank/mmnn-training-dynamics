import MMNNTrain.Model.Initialization.InitializationRawSupport
import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightMatrixConditionalLaw
import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationNonAmplitudeLift
import MMNNTrain.Model.Network.InitialFeatureEnvironmentMeasurability

/-!
Continuity of the finite non-amplitude lift and the outer-weight data read
from it.
-/

namespace MMNNTrain

noncomputable section

/-- The zero-output-amplitude lift of a non-amplitude environment is continuous. -/
theorem continuous_nonAmplitudeEnvironmentLift (n r : ℕ) :
    Continuous (nonAmplitudeEnvironmentLift n r) := by
  unfold nonAmplitudeEnvironmentLift
  apply continuous_pi
  intro c
  by_cases hc : c ∈ initializationOutputAmplitudeCoordinates n r
  · simp only [dite_eq_left hc]
    exact continuous_const
  · simp only [dite_eq_right hc]
    exact continuous_apply _

/-- The outer-weight-free coordinate projection is continuous. -/
theorem continuous_outerWeightMatrixEnvironmentTuple (n r : ℕ) :
    Continuous (outerWeightMatrixEnvironmentTuple n r) := by
  unfold outerWeightMatrixEnvironmentTuple
  exact continuous_pi fun q ↦ continuous_apply _

/-- The outer-weight matrix projection is continuous. -/
theorem continuous_initializationOuterWeightMatrix (n r : ℕ) :
    Continuous (initializationOuterWeightMatrix n r) := by
  unfold initializationOuterWeightMatrix
  exact continuous_pi fun k ↦ continuous_pi fun i ↦ continuous_apply _

/-- The exposed environment and outer-weight matrix read from the
non-amplitude lift depend continuously on that environment. -/
theorem continuous_nonAmplitudeEnvironmentOuterWeightData (n r : ℕ) :
    Continuous (fun e : NonAmplitudeEnvironment n r ↦
      (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e),
        initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e))) :=
  ((continuous_outerWeightMatrixEnvironmentTuple n r).comp
    (continuous_nonAmplitudeEnvironmentLift n r)).prodMk
    ((continuous_initializationOuterWeightMatrix n r).comp
      (continuous_nonAmplitudeEnvironmentLift n r))

end

end MMNNTrain
