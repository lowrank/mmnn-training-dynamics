import MMNNTrain.InitializationOuterWeightRowHiddenCoordinateConditionalTail
import MMNNTrain.InitializationOuterWeightRowParametricUnconditionalTail

/-!
The one-row unconditional handoff for an actual fixed-source hidden-coordinate
outer-weight functional.  Its only analytic input is an explicit uniform cap
on the already-constructed conditional kernel.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- Any explicit uniform cap for the fixed-source conditional outer-row kernel
transfers to the literal initialized hidden-coordinate weighted outer row. -/
theorem initialization_outerWeightRowHiddenCoordinateLinearFunctional_absTail_measure_le
    (n r : ℕ) (k : Fin n) (x : ℝ) {ε : ℝ} {c : ℝ≥0∞}
    (hkernel : ∀ e,
      initializationOuterWeightRowParametricLinearConditionalKernel n r k
        (outerWeightRowHiddenCoordinateCoefficient n r k x) e
        {y | ε ≤ |y|} ≤ c) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
      {z | ε ≤ |∑ i,
        hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x *
          z (.outerWeight k i)|} ≤ c := by
  rw [show {z : InitializationCoordinate n r → ℝ | ε ≤ |∑ i,
      hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x *
        z (.outerWeight k i)|} =
      {z | ε ≤ |∑ i,
        outerWeightRowHiddenCoordinateCoefficient n r k x
          (outerWeightRowEnvironmentTuple n r k z) i * z (.outerWeight k i)|} by
      ext z
      simp only [Set.mem_ofPred_eq]
      have hsum : (∑ i,
          hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x *
            z (.outerWeight k i)) =
          ∑ i, outerWeightRowHiddenCoordinateCoefficient n r k x
            (outerWeightRowEnvironmentTuple n r k z) i * z (.outerWeight k i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [outerWeightRowHiddenCoordinateCoefficient_apply_environment]
      rw [hsum]]
  exact initialization_outerWeightRowParametricLinearFunctional_absTail_measure_le
    n r k (outerWeightRowHiddenCoordinateCoefficient n r k x)
    (measurable_outerWeightRowHiddenCoordinateCoefficient n r k x) hkernel

end

end MMNNTrain
