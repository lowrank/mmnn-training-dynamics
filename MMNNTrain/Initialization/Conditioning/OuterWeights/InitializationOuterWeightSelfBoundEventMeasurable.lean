import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightUniformProjectedEnergySelfBound
import MMNNTrain.Initialization.Fields.Score.InitializationExactScoreNonAmplitudeSpectralEvent

/-!
# Measurability of the self-bounded outer-row event

The new event is the older strict projected-energy event at zero row charge
and twice the finite-net threshold.  Its existing open-set proof therefore
applies without a second continuity argument.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

theorem initializationOuterWeightUniformProjectedEnergySelfBoundBadEvent_eq_sharp
    (n r : ℕ) (threshold : ℝ) :
    initializationOuterWeightUniformProjectedEnergySelfBoundBadEvent n r threshold =
      initializationOuterWeightUniformProjectedEnergySharpBadEvent n r 0
        (2 * threshold) := by
  ext z
  simp only [initializationOuterWeightUniformProjectedEnergySelfBoundBadEvent,
    initializationOuterWeightUniformProjectedEnergySharpBadEvent, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨w, hw, hlarge⟩
    refine ⟨w, hw, ?_⟩
    convert hlarge using 1; ring
  · rintro ⟨w, hw, hlarge⟩
    refine ⟨w, hw, ?_⟩
    convert hlarge using 1; ring

theorem measurableSet_initializationOuterWeightUniformProjectedEnergySelfBoundBadEvent
    (n r : ℕ) (threshold : ℝ) :
    MeasurableSet
      (initializationOuterWeightUniformProjectedEnergySelfBoundBadEvent n r threshold) := by
  rw [initializationOuterWeightUniformProjectedEnergySelfBoundBadEvent_eq_sharp]
  exact measurableSet_initializationOuterWeightUniformProjectedEnergySharpBadEvent
    n r 0 (2 * threshold)

/-- The same one-net failure budget holds after exposing the non-amplitude
environment; this can replace the older row-truncated spectral event there. -/
theorem nonAmplitudeOuterWeightUniformProjectedEnergySelfBound_badEvent_measureReal_le
    (n r : ℕ) (hr : 0 < r) {δ : ℝ} (hδ : 0 < δ) :
    ((initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r)).real
      (nonAmplitudeOuterWeightUniformProjectedEnergySharpBadEvent n r 0
        (2 * initializationOuterWeightProjectedEnergyNetThreshold n r δ)) ≤ δ := by
  rw [Measure.real, measure_map_nonAmplitudeOuterWeightUniformProjectedEnergySharpBadEvent_eq]
  rw [← initializationOuterWeightUniformProjectedEnergySelfBoundBadEvent_eq_sharp]
  exact initializationOuterWeightUniformProjectedEnergySelfBound_badEvent_measureReal_le
    n r hr hδ

#print axioms measurableSet_initializationOuterWeightUniformProjectedEnergySelfBoundBadEvent
#print axioms nonAmplitudeOuterWeightUniformProjectedEnergySelfBound_badEvent_measureReal_le

end

end MMNNTrain
