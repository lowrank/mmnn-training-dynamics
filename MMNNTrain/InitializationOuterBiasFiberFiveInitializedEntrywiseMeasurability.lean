import MMNNTrain.InitializationOuterBiasFiberFiveInitializedEntrywiseTail
import MMNNTrain.InitializationOuterBiasFiberFiveInitializedMeasurability

/-!
Null measurability of the initialized centered five-mode entrywise bad event.

The initialized centered entries are currently available only almost everywhere
for the initialization law, so this records the corresponding exact
null-measurable event rather than asserting ambient set measurability.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The literal initialized finite-five centered entrywise bad event is
null-measurable for the initialization probability law. -/
theorem nullMeasurableSet_initializationFiniteFiveCenteredRowGramEntryBadEvent
    (n r : ℕ) (ε : ℝ) :
    NullMeasurableSet (initializationFiniteFiveCenteredRowGramEntryBadEvent
      (n := n) (r := r) ε)
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) := by
  rw [initializationFiniteFiveCenteredRowGramEntryBadEvent]
  apply NullMeasurableSet.iUnion
  intro i
  apply NullMeasurableSet.iUnion
  intro j
  change NullMeasurableSet
    ((fun z : InitializationCoordinate n r → ℝ ↦
      sourceTrigonometricFiveNormalizedRowCenteredDeviation
        (outerBiasVectorEnvironmentTuple n r z) (initializationOuterBiasVector n r z) i j) ⁻¹'
      {x | ε < |x|})
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
  exact AEMeasurable.nullMeasurableSet_preimage
    (aemeasurable_initializationSourceTrigonometricFiveNormalizedRowCenteredDeviation n r i j)
    (measurableSet_lt measurable_const continuous_abs.measurable)

end

end MMNNTrain
