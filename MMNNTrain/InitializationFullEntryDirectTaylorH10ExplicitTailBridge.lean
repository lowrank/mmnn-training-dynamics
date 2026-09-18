import MMNNTrain.InitializationFullEntryComplexTaylorH10ExplicitTail

/-!
The direct full-entry bridge from the literal finite standardized `H^10`
remainder-column Hilbert--Schmidt sum to the explicit complex-Cauchy Taylor
tail.  This is a deterministic degree-dependent estimate only.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- On full entry, the literal finite standardized direct-Taylor `H^10`
remainder-column Hilbert--Schmidt sum has the explicit
geometric-times-polynomial Cauchy tail. -/
theorem fullEntryEvent_sourceInitialAmplitudeDirectTaylorRemainderH10JetHSNorm_le_explicit
    {n r : ℕ} (B A W H : ℝ) (hn : n ≠ 0) (hH : 0 ≤ H) (hW : 0 ≤ W)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H)
    (M : ℕ) (hM : 10 ≤ M) :
    sourceInitialAmplitudeDirectTaylorRemainderH10JetHSNorm
      (decodeInitialization z).1 (decodeInitialization z).2 M hM ≤
      ((2 : ℝ)⁻¹) ^ (M + 1) *
        (√(11 : ℝ) * entryComplexOuterFeatureRadiusTwoEnvelope n r W H *
          (M + 1 : ℝ) ^ 11 * √(1 + (r : ℝ) * W ^ 2)) :=
  (fullEntryEvent_sourceInitialAmplitudeDirectTaylorRemainderH10JetHSNorm_le_of_complex
    B A W H hH z hz M hM).trans
    (entryComplexSourceInitialAmplitudeDirectTaylorRemainderH10EnvelopeHSNorm_le_explicit
      n r W H M hn hM hW)

end

end MMNNTrain
