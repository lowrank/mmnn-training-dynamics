import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationStandardizedAmplitudeEnergyShell

/-! A square-root-logarithmic standardized-amplitude shell radius. -/

namespace MMNNTrain

noncomputable section

/-- Explicit square-root-logarithmic standardized-amplitude shell radius. -/
def standardizedAmplitudeEnergyShellLogThreshold (n : ℕ) : ℝ :=
  Real.sqrt (4 * Real.log (n : ℝ))

end

end MMNNTrain
