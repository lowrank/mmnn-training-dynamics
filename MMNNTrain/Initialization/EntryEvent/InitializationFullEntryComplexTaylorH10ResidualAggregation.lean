import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryComplexTaylorH10EnvelopeHSFactor

/-!
Monotone finite aggregation for the residual part of the full-entry complex
Cauchy Hilbert--Schmidt envelope. No factorial ratio or degree schedule is
used here.
-/

namespace MMNNTrain

noncomputable section

/-- Componentwise residual-envelope bounds aggregate monotonically to the
literal output-plus-response Hilbert--Schmidt residual bound. -/
theorem entryComplexSourceInitialAmplitudeDirectTaylorRemainderH10ResidualEnvelopeHSNorm_le_of_component_le
    (n r : ℕ) (W H : ℝ) (M : ℕ) (U V : ℝ)
    (hU : entryComplexSourceInitialAmplitudeDirectTaylorOutputH10ResidualEnvelope
      n r W H M ≤ U)
    (hV : entryComplexSourceInitialAmplitudeDirectTaylorResponseH10ResidualEnvelope
      n r W H M ≤ V) :
    entryComplexSourceInitialAmplitudeDirectTaylorRemainderH10ResidualEnvelopeHSNorm
      n r W H M ≤
      √((n : ℝ) * U ^ 2 + (r : ℝ) * (n : ℝ) * V ^ 2) := by
  have hout : 0 ≤ entryComplexSourceInitialAmplitudeDirectTaylorOutputH10ResidualEnvelope
      n r W H M := by
    unfold entryComplexSourceInitialAmplitudeDirectTaylorOutputH10ResidualEnvelope
    positivity
  have hresponse : 0 ≤ entryComplexSourceInitialAmplitudeDirectTaylorResponseH10ResidualEnvelope
      n r W H M := by
    unfold entryComplexSourceInitialAmplitudeDirectTaylorResponseH10ResidualEnvelope
    positivity
  have hU0 : 0 ≤ U := hout.trans hU
  have hV0 : 0 ≤ V := hresponse.trans hV
  unfold entryComplexSourceInitialAmplitudeDirectTaylorRemainderH10ResidualEnvelopeHSNorm
  apply Real.sqrt_le_sqrt
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ hout hU0).mpr hU) (by positivity)
  · exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ hresponse hV0).mpr hV)
      (by positivity)

end

end MMNNTrain
