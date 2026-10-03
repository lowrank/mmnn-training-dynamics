import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightRowHiddenCoordinateConditionalTail
import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightRowParametricGaussianPhase

/-!
The exact conditional Gaussian cosine factor for a difference of two
initialized outer phases in one fixed output row.

Only the initially sampled outer-weight row is integrated here.  The
hidden-coordinate difference is read from its complementary finite
environment, so this is a raw-product identity and makes no shell,
population, ridge, or adaptive-dynamics assertion.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The complementary-environment coefficient vector for the difference of
two hidden-coordinate evaluations. -/
def outerWeightRowHiddenCoordinateDifferenceCoefficient
    (n r : ℕ) (k : Fin n) (x y : ℝ) :
    ((Finset.univ \ initializationOuterWeightRowCoordinates n r k :
      Finset (InitializationCoordinate n r)) → ℝ) → Fin r → ℝ :=
  fun e i => outerWeightRowHiddenCoordinateCoefficient n r k x e i -
    outerWeightRowHiddenCoordinateCoefficient n r k y e i

/-- The hidden-coordinate difference coefficient is measurable in the
complementary outer-row environment. -/
theorem measurable_outerWeightRowHiddenCoordinateDifferenceCoefficient
    (n r : ℕ) (k : Fin n) (x y : ℝ) :
    Measurable (outerWeightRowHiddenCoordinateDifferenceCoefficient n r k x y) := by
  apply measurable_pi_lambda _
  intro i
  exact ((measurable_pi_apply i).comp
    (measurable_outerWeightRowHiddenCoordinateCoefficient n r k x)).sub
    ((measurable_pi_apply i).comp
      (measurable_outerWeightRowHiddenCoordinateCoefficient n r k y))

/-- Reading the difference coefficient from a sample's row environment
recovers the literal difference of hidden coordinates. -/
theorem outerWeightRowHiddenCoordinateDifferenceCoefficient_apply_environment
    (n r : ℕ) (k : Fin n) (x y : ℝ)
    (z : InitializationCoordinate n r → ℝ) (i : Fin r) :
    outerWeightRowHiddenCoordinateDifferenceCoefficient n r k x y
      (outerWeightRowEnvironmentTuple n r k z) i =
      hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x -
        hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i y := by
  unfold outerWeightRowHiddenCoordinateDifferenceCoefficient
  rw [outerWeightRowHiddenCoordinateCoefficient_apply_environment,
    outerWeightRowHiddenCoordinateCoefficient_apply_environment]

/-- The difference of two raw initialized outer phases cancels the row's
outer bias and is exactly the row-linear functional with the hidden-coordinate
difference coefficients. -/
theorem initialization_outerPhase_sub_eq_outerWeightRowHiddenCoordinateDifference
    (n r : ℕ) (k : Fin n) (x y : ℝ)
    (z : InitializationCoordinate n r → ℝ) :
    outerPhase (decodeInitialization z).1 (decodeInitialization z).2 k x -
      outerPhase (decodeInitialization z).1 (decodeInitialization z).2 k y =
      outerWeightRowLinearFunctional r
        (outerWeightRowHiddenCoordinateDifferenceCoefficient n r k x y
          (outerWeightRowEnvironmentTuple n r k z))
        (initializationOuterWeightRowVector n r k z) := by
  unfold outerPhase hiddenCurve outerWeightRowLinearFunctional
    initializationOuterWeightRowVector
  simp only [decodeInitialization_outerBias, decodeInitialization_outerWeight]
  calc
    z (.outerBias k) + ∑ i, z (.outerWeight k i) *
          hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x -
        (z (.outerBias k) + ∑ i, z (.outerWeight k i) *
          hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i y) =
        (∑ i, z (.outerWeight k i) *
          hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x) -
          ∑ i, z (.outerWeight k i) *
            hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i y := by ring
    _ = ∑ i, (hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x -
          hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i y) *
          z (.outerWeight k i) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [outerWeightRowHiddenCoordinateDifferenceCoefficient_apply_environment]

/-- The raw initialized outer-phase difference has the explicit parametric
conditional law obtained by integrating only its outer-weight row. -/
theorem initialization_outerPhase_sub_hasCondDistrib_outerWeightRow
    (n r : ℕ) (k : Fin n) (x y : ℝ) :
    HasCondDistrib
      (fun z : InitializationCoordinate n r → ℝ =>
        outerPhase (decodeInitialization z).1 (decodeInitialization z).2 k x -
          outerPhase (decodeInitialization z).1 (decodeInitialization z).2 k y)
      (outerWeightRowEnvironmentTuple n r k)
      (initializationOuterWeightRowParametricLinearConditionalKernel n r k
        (outerWeightRowHiddenCoordinateDifferenceCoefficient n r k x y))
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  rw [show (fun z : InitializationCoordinate n r → ℝ =>
      outerPhase (decodeInitialization z).1 (decodeInitialization z).2 k x -
        outerPhase (decodeInitialization z).1 (decodeInitialization z).2 k y) =
      (fun z => outerWeightRowLinearFunctional r
        (outerWeightRowHiddenCoordinateDifferenceCoefficient n r k x y
          (outerWeightRowEnvironmentTuple n r k z))
        (initializationOuterWeightRowVector n r k z)) by
      funext z
      exact initialization_outerPhase_sub_eq_outerWeightRowHiddenCoordinateDifference
        n r k x y z]
  exact initialization_outerWeightRowParametricLinearFunctional_hasCondDistrib n r k
    (outerWeightRowHiddenCoordinateDifferenceCoefficient n r k x y)
    (measurable_outerWeightRowHiddenCoordinateDifferenceCoefficient n r k x y)

/-- Pointwise in the complementary outer-row environment, the conditional
cosine moment of the actual initialized outer-phase difference is its exact
Gaussian damping factor. -/
theorem initializationOuterWeightRowHiddenCoordinateDifferenceConditionalKernel_integral_cos
    (n r : ℕ) (k : Fin n) (x y : ℝ)
    (e : (Finset.univ \ initializationOuterWeightRowCoordinates n r k :
      Finset (InitializationCoordinate n r)) → ℝ) :
    ∫ u, Real.cos u
      ∂initializationOuterWeightRowParametricLinearConditionalKernel n r k
        (outerWeightRowHiddenCoordinateDifferenceCoefficient n r k x y) e =
      Real.exp (-(((outerWeightVariance r : ℝ) * ∑ i,
        (outerWeightRowHiddenCoordinateDifferenceCoefficient n r k x y e i) ^ 2) / 2)) := by
  simpa using
    (initializationOuterWeightRowParametricLinearConditionalKernel_integral_cos_add
      n r k (outerWeightRowHiddenCoordinateDifferenceCoefficient n r k x y)
      (measurable_outerWeightRowHiddenCoordinateDifferenceCoefficient n r k x y)
      (fun _ => 0) e)

end

end MMNNTrain
