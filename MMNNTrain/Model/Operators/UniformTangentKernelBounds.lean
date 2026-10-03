import MMNNTrain.Model.Operators.TangentKernelCrossBounds
import MMNNTrain.Initialization.EntryEvent.InitializationTangentBounds

/-!
Uniform cross-kernel envelopes obtained from diagonal tangent energies.
-/

namespace MMNNTrain

noncomputable section

/-- A common upper bound for two diagonal tangent-kernel values controls the
absolute cross-kernel value by the same scalar. -/
theorem abs_tangentKernel_le_of_diagonal_le {n r : ℕ}
    (fixed : FixedParameters n r) (parameters : TrainableParameters n r)
    (x y H : ℝ) (hx : tangentKernel fixed parameters x x ≤ H)
    (hy : tangentKernel fixed parameters y y ≤ H) :
    |tangentKernel fixed parameters x y| ≤ H := by
  calc
    |tangentKernel fixed parameters x y| ≤
        (tangentKernel fixed parameters x x + tangentKernel fixed parameters y y) / 2 :=
      abs_tangentKernel_le_average_diagonal fixed parameters x y
    _ ≤ (H + H) / 2 :=
      div_le_div_of_nonneg_right (add_le_add hx hy) (by norm_num)
    _ = H := by ring

/-- Uniform output-amplitude and outer-weight bounds control every absolute
tangent-kernel cross value by the corresponding explicit finite envelope. -/
theorem abs_tangentKernel_le_uniform_outputAmplitude_outerWeight
    {n r : ℕ} (fixed : FixedParameters n r) (parameters : TrainableParameters n r)
    (A W : ℝ) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (houtputAmplitude : ∀ k, |parameters.outputAmplitude k| ≤ A)
    (houterWeight : ∀ k i, |fixed.outerWeight k i| ≤ W) (x y : ℝ) :
    |tangentKernel fixed parameters x y| ≤
      1 + (n : ℝ) + ((n : ℝ) + 1) * (r : ℝ) * ((n : ℝ) * A * W) ^ 2 := by
  exact abs_tangentKernel_le_of_diagonal_le fixed parameters x y _
    (tangentKernel_diagonal_le_uniform_outputAmplitude_outerWeight
      fixed parameters A W hA hW houtputAmplitude houterWeight x)
    (tangentKernel_diagonal_le_uniform_outputAmplitude_outerWeight
      fixed parameters A W hA hW houtputAmplitude houterWeight y)

end

end MMNNTrain
