import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickNormalizedTargetSharpEntry
import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickSharpEntryEnergyGoodEvent

/-!
# Normalized-target adapter for sharp post-kick entry

The manuscript controls the target in source `L²`, not by the sum of its
Fourier coefficient magnitudes.  This adapter combines that normalized target
bound with the existing sharp energy event and the same full-entry correction
budget, without imposing a separate coefficient-sum target/bias premise.
-/

namespace MMNNTrain

noncomputable section

/-- On the existing sharp-entry energy event, a normalized target and the
existing full-entry correction inequality imply the literal post-entry loss
bound.  Nonnegativity of the full-entry thresholds is extracted from the
event's coordinate bounds, so the only additional scalar target assumption is
the manuscript's `L²` normalization bound. -/
theorem initializedMMNNPostEntryLoss_zero_le_two_of_mem_sharpEntryEnergyGoodEvent_normalized
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0)
    (B A W H etaKick etaInfinity : ℝ)
    (hB : B ≤ 1 / 8) (htarget : ‖target.evalL2‖ ≤ 1)
    (hcorrections :
      |etaKick| * ((n : ℝ) + 1) *
        (B + (n : ℝ) * A + target.coefficientSum) ≤ 1 / 8)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostKickSharpEntryEnergyGoodEvent
      target n r B A W H etaKick) :
    initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤ 2 := by
  have hzEntry : z ∈ fullEntryEvent n r B A W H := hz.1
  have houtput := fullEntryEvent_decoded_outputBlock_bounds B A W H z hzEntry
  have hBnonneg : 0 ≤ B := (abs_nonneg _).trans houtput.1
  have hindex : 0 < n := Nat.pos_of_ne_zero hn
  have hAnonneg : 0 ≤ A :=
    (abs_nonneg _).trans (houtput.2 ⟨0, hindex⟩)
  have htargetBias :
      ‖initializationPostFirstKickTargetBiasResidual target z‖ ≤ 9 / 8 :=
    target.norm_initializationPostFirstKickTargetBiasResidual_le_of_normalized
      B A W H hB htarget z hzEntry
  have hinitialized :
      ‖initializationPostFirstKickOutputInitialAmplitudeField target etaKick z‖ ≤ 3 / 4 :=
    le_of_not_gt hz.2
  have hbias := fullEntryEvent_norm_initializationPostFirstKickOutputBiasCorrection_le
    B A W H hBnonneg hAnonneg z hzEntry target etaKick
  have hamplitude :=
    fullEntryEvent_norm_initializationPostFirstKickOutputAmplitudeCorrection_le
      B A W H hBnonneg hAnonneg z hzEntry target etaKick
  have hcorrectionNorms :
      ‖initializationPostFirstKickOutputBiasCorrection target etaKick z‖ +
          ‖initializationPostFirstKickOutputAmplitudeCorrection target etaKick z‖ ≤ 1 / 8 := by
    calc
      ‖initializationPostFirstKickOutputBiasCorrection target etaKick z‖ +
          ‖initializationPostFirstKickOutputAmplitudeCorrection target etaKick z‖ ≤
          |etaKick| * (B + (n : ℝ) * A + target.coefficientSum) +
            |etaKick| * ((n : ℝ) * (B + (n : ℝ) * A + target.coefficientSum)) :=
        add_le_add hbias hamplitude
      _ = |etaKick| * ((n : ℝ) + 1) *
          (B + (n : ℝ) * A + target.coefficientSum) := by ring
      _ ≤ 1 / 8 := hcorrections
  exact initializedMMNNPostEntryLoss_zero_le_two_of_component_norms
    target hn etaKick etaInfinity z htargetBias hinitialized hcorrectionNorms

end

end MMNNTrain
