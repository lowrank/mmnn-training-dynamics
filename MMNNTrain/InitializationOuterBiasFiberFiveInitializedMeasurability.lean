import MMNNTrain.InitializationOuterBiasFiberFiveCenteredConditionalLaw

/-!
Almost-everywhere measurability of the actual initialized centered five-mode
Gram entry.

This is the initialization-law interface inherited directly from the exact
conditional distribution.  No tail or population-margin assertion is made.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The actual initialized centered five-mode Gram deviation is measurable
almost everywhere for the initialization probability law. -/
theorem aemeasurable_initializationSourceTrigonometricFiveNormalizedRowCenteredDeviation
    (n r : ℕ) (i j : Fin 5) :
    AEMeasurable (fun z : InitializationCoordinate n r → ℝ ↦
      sourceTrigonometricFiveNormalizedRowCenteredDeviation
        (outerBiasVectorEnvironmentTuple n r z) (initializationOuterBiasVector n r z) i j)
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) := by
  have h :=
    initialization_sourceTrigonometricFiveNormalizedRowCenteredDeviation_hasCondDistrib n r i j
  exact h.aemeasurable_snd

end

end MMNNTrain
