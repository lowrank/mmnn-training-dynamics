import MMNNTrain.Model.Initialization.InitializationAllFrequencySupport
import MMNNTrain.Model.Calculus.ResidualChordBounds

/-!
Sample-level spatial chord regularity for the residual at decoded MMNN
initialization parameters.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- On the simultaneous inner-frequency support event, a decoded
initialization sample has the deterministic residual chord bound against any
fixed trigonometric target. -/
theorem abs_decodedInitialization_residual_sub_le_network_add_target_lipschitzEnvelope_of_mem
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ allInnerFrequencyUnitEvent n r)
    (target : RealTrigPolynomial) (x y : ℝ) :
    |residual (decodeInitialization z).1 (decodeInitialization z).2 target.eval x -
        residual (decodeInitialization z).1 (decodeInitialization z).2 target.eval y| ≤
      (networkLipschitzEnvelope (decodeInitialization z).1 (decodeInitialization z).2 +
        target.lipschitzEnvelope) * |x - y| := by
  exact abs_residual_sub_le_network_add_target_lipschitzEnvelope
    (decodeInitialization z).1 (decodeInitialization z).2 target x y
    (decodeInitialization_innerFrequency_abs_le_one_of_mem_allInnerFrequencyUnitEvent z hz)

/-- The same exact residual chord bound holds almost everywhere under the
actual finite product initialization law. -/
theorem ae_abs_decodedInitialization_residual_sub_le_network_add_target_lipschitzEnvelope
    (n r : ℕ) (target : RealTrigPolynomial) (x y : ℝ) :
    ∀ᵐ z ∂(initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)),
      |residual (decodeInitialization z).1 (decodeInitialization z).2 target.eval x -
          residual (decodeInitialization z).1 (decodeInitialization z).2 target.eval y| ≤
        (networkLipschitzEnvelope (decodeInitialization z).1 (decodeInitialization z).2 +
          target.lipschitzEnvelope) * |x - y| := by
  filter_upwards [ae_mem_allInnerFrequencyUnitEvent n r] with z hz
  exact abs_decodedInitialization_residual_sub_le_network_add_target_lipschitzEnvelope_of_mem
    z hz target x y

end

end MMNNTrain
