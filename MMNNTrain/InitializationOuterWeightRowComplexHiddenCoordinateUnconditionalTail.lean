import MMNNTrain.InitializationComplexOuterWeightRowParametricUnconditionalTail
import MMNNTrain.InitializationOuterWeightRowComplexHiddenCoordinateCoefficient

/-!
The one-row unconditional handoff for the actual complex hidden-coordinate
outer-weight pairing at one fixed complex point.  It assumes, rather than
proves, a uniform cap for the associated conditional kernel.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- Any uniform ENNReal norm-tail cap for the fixed-point complex
hidden-coordinate conditional kernel transfers to the literal initialized
outer-weight pairing. -/
theorem initialization_outerWeightRowComplexHiddenCoordinateLinearFunctional_norm_tail_measure_le
    (n r : ℕ) (k : Fin n) (ζ : ℂ) {ε : ℝ} {c : ℝ≥0∞}
    (hkernel : ∀ e,
      initializationComplexOuterWeightRowParametricLinearConditionalKernel n r k
        (outerWeightRowComplexHiddenCoordinateCoefficient n r k ζ) e
        {y | ε ≤ ‖y‖} ≤ c) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
      {z | ε ≤ ‖∑ i, (z (.outerWeight k i) : ℂ) *
        complexHiddenCoordinate (decodeInitialization z).1
          (decodeInitialization z).2 i ζ‖} ≤ c := by
  rw [show {z : InitializationCoordinate n r → ℝ | ε ≤ ‖∑ i,
      (z (.outerWeight k i) : ℂ) *
        complexHiddenCoordinate (decodeInitialization z).1
          (decodeInitialization z).2 i ζ‖} =
      {z | ε ≤ ‖complexOuterWeightRowLinearFunctional r
        (outerWeightRowComplexHiddenCoordinateCoefficient n r k ζ
          (outerWeightRowEnvironmentTuple n r k z))
        (initializationOuterWeightRowVector n r k z)‖} by
      ext z
      simp only [Set.mem_ofPred_eq]
      unfold complexOuterWeightRowLinearFunctional initializationOuterWeightRowVector
      rw [outerWeightRowComplexHiddenCoordinateCoefficient_apply_environment]]
  exact initialization_complexOuterWeightRowParametricLinearFunctional_norm_tail_measure_le
    n r k (outerWeightRowComplexHiddenCoordinateCoefficient n r k ζ)
    (measurable_outerWeightRowComplexHiddenCoordinateCoefficient n r k ζ) hkernel

end

end MMNNTrain
