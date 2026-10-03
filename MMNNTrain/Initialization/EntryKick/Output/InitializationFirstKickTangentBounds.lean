import MMNNTrain.Initialization.EntryKick.Output.InitializationFirstKickOutputBounds
import MMNNTrain.Initialization.EntryEvent.InitializationTangentBounds

/-!
A deterministic diagonal tangent-kernel envelope immediately after the first
population-gradient kick at a full-entry initialization point.
-/

namespace MMNNTrain

noncomputable section

/-- The post-kick output-amplitude envelope and the unchanged fixed
outer-weight envelope give an explicit diagonal tangent-kernel upper bound. -/
theorem fullEntryEvent_tangentKernel_populationGradientStep_diagonal_le
    {n r : ℕ} (B A W H eta : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H)
    (target : RealTrigPolynomial) (x : ℝ) :
    tangentKernel (decodeInitialization z).1
      (simultaneousStep (decodeInitialization z).2
        (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
        eta) x x ≤
      1 + (n : ℝ) + ((n : ℝ) + 1) * (r : ℝ) *
        ((n : ℝ) * (A + |eta| * (B + (n : ℝ) * A + target.coefficientSum)) * W) ^ 2 := by
  have hresidualEnvelope : 0 ≤ B + (n : ℝ) * A + target.coefficientSum := by
    exact add_nonneg (add_nonneg hB (mul_nonneg (by positivity) hA))
      target.coefficientSum_nonneg
  have hpostAmplitude :
      0 ≤ A + |eta| * (B + (n : ℝ) * A + target.coefficientSum) := by
    exact add_nonneg hA (mul_nonneg (abs_nonneg _) hresidualEnvelope)
  apply tangentKernel_diagonal_le_uniform_outputAmplitude_outerWeight
    (decodeInitialization z).1
    (simultaneousStep (decodeInitialization z).2
      (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
      eta)
    (A + |eta| * (B + (n : ℝ) * A + target.coefficientSum)) W
  · exact hpostAmplitude
  · exact hW
  · intro k
    exact fullEntryEvent_abs_populationGradientStep_outputAmplitude_le
      B A W H eta hB hA z hz target k
  · exact fullEntryEvent_decoded_outerWeight_bounds B A W H z hz

end

end MMNNTrain
