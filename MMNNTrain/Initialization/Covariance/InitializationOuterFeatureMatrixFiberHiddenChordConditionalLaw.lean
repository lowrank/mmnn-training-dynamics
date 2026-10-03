import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberRowPopulationCovariance
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformFixedBlockHiddenChordMatrixConditionalLaw

/-!
The hidden-coordinate chord as a random common-environment observable.

This identifies the chord in the fixed-fiber outer-row covariance formula
with the existing conditional Gaussian hidden-chord kernel.  It does not give
a source-uniform lower tail or a covariance convergence estimate.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The hidden-coordinate chord determined by a common outer-feature
environment. -/
def outerFeatureMatrixFiberHiddenCoordinateChord {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (x y : ℝ) : Fin r → ℝ :=
  fun i ↦ outerFeatureMatrixFiberHiddenCoordinate e i x -
    outerFeatureMatrixFiberHiddenCoordinate e i y

/-- The fixed-fiber hidden-coordinate chord is measurable in the common
environment. -/
theorem measurable_outerFeatureMatrixFiberHiddenCoordinateChord
    {n r : ℕ} (x y : ℝ) :
    Measurable (fun e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ ↦
      outerFeatureMatrixFiberHiddenCoordinateChord e x y) := by
  apply measurable_pi_lambda
  intro i
  exact (measurable_outerFeatureMatrixFiberHiddenCoordinate i x).sub
    (measurable_outerFeatureMatrixFiberHiddenCoordinate i y)

/-- Evaluating a fixed-fiber hidden coordinate at the environment extracted
from a raw sample recovers the literal initialized hidden coordinate. -/
theorem outerFeatureMatrixFiberHiddenCoordinate_apply_environment
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) (i : Fin r) (x : ℝ) :
    outerFeatureMatrixFiberHiddenCoordinate (outerFeatureMatrixEnvironmentTuple n r z) i x =
      hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x := by
  rfl

/-- The common-environment hidden chord at a raw sample is its literal
initialized hidden-coordinate chord. -/
theorem outerFeatureMatrixFiberHiddenCoordinateChord_apply_environment
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) (x y : ℝ) :
    outerFeatureMatrixFiberHiddenCoordinateChord
        (outerFeatureMatrixEnvironmentTuple n r z) x y =
      fun i ↦ hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x -
        hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i y := by
  funext i
  unfold outerFeatureMatrixFiberHiddenCoordinateChord
  rw [outerFeatureMatrixFiberHiddenCoordinate_apply_environment,
    outerFeatureMatrixFiberHiddenCoordinate_apply_environment]

/-- Conditional on the uniformly initialized fixed block, the hidden chord
appearing in the fixed-fiber covariance formula has the exact existing
parametric Gaussian kernel. -/
theorem initialization_outerFeatureMatrixFiberHiddenCoordinateChord_hasCondDistrib_uniformFixedBlock
    (n r : ℕ) (x y : ℝ) :
    HasCondDistrib
      (fun z : InitializationCoordinate n r → ℝ ↦
        outerFeatureMatrixFiberHiddenCoordinateChord
          (outerFeatureMatrixEnvironmentTuple n r z) x y)
      (initializationUniformFixedBlock n r)
      (uniformFixedBlockHiddenCoordinateChordVectorConditionalKernel n r x y)
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) := by
  rw [show (fun z : InitializationCoordinate n r → ℝ ↦
      outerFeatureMatrixFiberHiddenCoordinateChord
        (outerFeatureMatrixEnvironmentTuple n r z) x y) =
      (fun z ↦ fun i =>
        hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x -
          hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i y) by
        funext z
        exact outerFeatureMatrixFiberHiddenCoordinateChord_apply_environment z x y]
  exact initialization_hiddenCoordinateChordVector_hasCondDistrib_uniformFixedBlock n r x y

/-- The fixed-fiber outer-row covariance is the Gaussian damping factor of
the common-environment hidden chord with its conditional Gaussian law. -/
theorem outerFeatureMatrixFiberRow_sine_covariance_eq_gaussian_chord
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (k : Fin n) (x y : ℝ) :
    (∫ p, Real.sin (p.1 + outerFeatureMatrixRowPhaseOffset e k p.2 x) *
      Real.sin (p.1 + outerFeatureMatrixRowPhaseOffset e k p.2 y)
      ∂((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k))) =
      Real.exp (-((outerWeightVariance r : ℝ) * ∑ i,
        (outerFeatureMatrixFiberHiddenCoordinateChord e x y i) ^ 2 / 2)) / 2 := by
  simpa only [outerFeatureMatrixFiberHiddenCoordinateChord] using
    outerFeatureMatrixFiberRow_sine_covariance_eq_gaussian e k x y

end

end MMNNTrain
