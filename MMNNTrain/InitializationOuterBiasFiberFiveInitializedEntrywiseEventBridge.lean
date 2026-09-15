import MMNNTrain.InitializationOuterBiasFiberFiveInitializedEntrywiseTail

/-!
Literal event bridge for the initialized centered five-mode Gram matrix.

The frozen initialized union is identified with the generic finite Gram
entry-deviation event around the zero matrix.  This is only bookkeeping: the
matrix remains centered by its environment-dependent fiber means.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The frozen initialized centered-entry union is exactly the literal generic
`5 × 5` Gram entry-deviation event around zero. -/
theorem initializationFiniteFiveCenteredRowGramEntryBadEvent_eq_finiteFiveGramEntryDeviation
    {n r : ℕ} (ε : ℝ) :
    initializationFiniteFiveCenteredRowGramEntryBadEvent (n := n) (r := r) ε =
      finiteFiveGramEntryDeviationBadEvent
        (initializationSourceTrigonometricFiveNormalizedRowCenteredDeviationMatrix
          (n := n) (r := r)) 0 ε := by
  rw [initializationFiniteFiveCenteredRowGramEntryBadEvent]
  rw [finiteFiveGramEntryDeviationBadEvent]
  simp only [initializationSourceTrigonometricFiveNormalizedRowCenteredDeviationMatrix,
    Matrix.zero_apply, sub_zero]

/-- Membership in the frozen initialized centered-entry union is equivalent
to membership in the corresponding generic Gram entry-deviation event. -/
theorem mem_initializationFiniteFiveCenteredRowGramEntryBadEvent_iff
    {n r : ℕ} (ε : ℝ) (z : InitializationCoordinate n r → ℝ) :
    z ∈ initializationFiniteFiveCenteredRowGramEntryBadEvent (n := n) (r := r) ε ↔
      z ∈ finiteFiveGramEntryDeviationBadEvent
        (initializationSourceTrigonometricFiveNormalizedRowCenteredDeviationMatrix
          (n := n) (r := r)) 0 ε := by
  rw [initializationFiniteFiveCenteredRowGramEntryBadEvent_eq_finiteFiveGramEntryDeviation]

end

end MMNNTrain
