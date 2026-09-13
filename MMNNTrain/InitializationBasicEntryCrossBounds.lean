import MMNNTrain.InitializationBasicEntryEvent
import MMNNTrain.UniformTangentKernelBounds

/-!
The basic initialization entry event controls all decoded tangent-kernel cross
values through the finite deterministic upper envelope.
-/

namespace MMNNTrain

noncomputable section

/-- On the basic entry event, every decoded tangent-kernel cross value is
bounded in absolute value by the explicit uniform coordinate envelope. -/
theorem basicEntryEvent_abs_decoded_tangentKernel_le
    {n r : ℕ} (B A W : ℝ) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ basicEntryEvent n r B A W) (x y : ℝ) :
    |tangentKernel (decodeInitialization z).1 (decodeInitialization z).2 x y| ≤
      1 + (n : ℝ) + ((n : ℝ) + 1) * (r : ℝ) * ((n : ℝ) * A * W) ^ 2 := by
  exact abs_tangentKernel_le_of_diagonal_le
    (decodeInitialization z).1 (decodeInitialization z).2 x y _
    (basicEntryEvent_tangentKernel_diagonal_le B A W hA hW z hz x)
    (basicEntryEvent_tangentKernel_diagonal_le B A W hA hW z hz y)

end

end MMNNTrain
