import MMNNTrain.InitializationComplexOuterWeightRowParametricLinearTail
import MMNNTrain.InitializationOuterWeightRowComplexHiddenCoordinateCoefficient

/-!
The conditional complex Gaussian law for one initialized outer-weight row
paired with the actual complex hidden-coordinate vector at one fixed point.
Only the complementary-environment conditional statement is made: there is
no unconditional integration, mesh union, outer sine/field, or adaptive
coefficient claim.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- Conditioning outside one outer-weight row yields the exact complex
linear law for its pairing with the actual complex hidden-coordinate vector
at the fixed point `ζ`. -/
theorem initialization_outerWeightRowComplexHiddenCoordinateLinearFunctional_hasCondDistrib
    (n r : ℕ) (k : Fin n) (ζ : ℂ) :
    HasCondDistrib
      (fun z : InitializationCoordinate n r → ℝ =>
        ∑ i, (z (.outerWeight k i) : ℂ) *
          complexHiddenCoordinate (decodeInitialization z).1
            (decodeInitialization z).2 i ζ)
      (outerWeightRowEnvironmentTuple n r k)
      (initializationComplexOuterWeightRowParametricLinearConditionalKernel n r k
        (outerWeightRowComplexHiddenCoordinateCoefficient n r k ζ))
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  rw [show (fun z : InitializationCoordinate n r → ℝ =>
      ∑ i, (z (.outerWeight k i) : ℂ) *
        complexHiddenCoordinate (decodeInitialization z).1
          (decodeInitialization z).2 i ζ) =
      (fun z => complexOuterWeightRowLinearFunctional r
        (outerWeightRowComplexHiddenCoordinateCoefficient n r k ζ
          (outerWeightRowEnvironmentTuple n r k z))
        (initializationOuterWeightRowVector n r k z)) by
      funext z
      unfold complexOuterWeightRowLinearFunctional initializationOuterWeightRowVector
      rw [outerWeightRowComplexHiddenCoordinateCoefficient_apply_environment]]
  exact initialization_complexOuterWeightRowParametricLinearFunctional_hasCondDistrib
    n r k (outerWeightRowComplexHiddenCoordinateCoefficient n r k ζ)
    (measurable_outerWeightRowComplexHiddenCoordinateCoefficient n r k ζ)

/-- Pointwise in the complementary outer-row environment, the fixed-point
complex hidden-coordinate pairing has the `ε / 2` real/imaginary norm tail
with its two literal environment-evaluated variance proxies. -/
theorem initializationOuterWeightRowComplexHiddenCoordinateConditionalKernel_norm_tail_measure_le
    (n r : ℕ) (k : Fin n) (ζ : ℂ)
    (e : (Finset.univ \ initializationOuterWeightRowCoordinates n r k :
      Finset (InitializationCoordinate n r)) → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (initializationComplexOuterWeightRowParametricLinearConditionalKernel n r k
      (outerWeightRowComplexHiddenCoordinateCoefficient n r k ζ) e).real
      {x | ε ≤ ‖x‖} ≤
      2 * Real.exp (-(ε / 2) ^ 2 /
        (2 * (complexOuterWeightRowRealVarianceProxy r
          (outerWeightRowComplexHiddenCoordinateCoefficient n r k ζ e) : ℝ))) +
      2 * Real.exp (-(ε / 2) ^ 2 /
        (2 * (complexOuterWeightRowImagVarianceProxy r
          (outerWeightRowComplexHiddenCoordinateCoefficient n r k ζ e) : ℝ))) := by
  exact initializationComplexOuterWeightRowParametricLinearConditionalKernel_norm_tail_measure_le
    n r k (outerWeightRowComplexHiddenCoordinateCoefficient n r k ζ)
    (measurable_outerWeightRowComplexHiddenCoordinateCoefficient n r k ζ) e hε

end

end MMNNTrain
