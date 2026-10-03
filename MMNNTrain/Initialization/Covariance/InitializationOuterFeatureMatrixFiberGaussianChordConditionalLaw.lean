import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberGaussianChordKernel
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformFixedBlockHiddenChordQuadraticProfile

/-!
The Gaussian hidden-chord kernel as a conditional distribution over its common
uniform fixed block.  This makes the exact conditional population mean
available without replacing the random fixed block by a deterministic proxy.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- Conditional Gaussian-chord kernel obtained by damping the conditional
hidden-coordinate chord vector. -/
def uniformFixedBlockGaussianChordConditionalKernel (n r : ℕ) (x y : ℝ) :
    Kernel (UniformFixedBlock n) ℝ :=
  (uniformFixedBlockHiddenCoordinateChordVectorConditionalKernel n r x y).map
    (fun v ↦ Real.exp (-((outerWeightVariance r : ℝ) * ∑ i, v i ^ 2 / 2)) / 2)

/-- The actual fixed-fiber Gaussian chord has the displayed conditional
distribution given the common uniformly initialized block. -/
theorem initialization_outerFeatureMatrixFiberGaussianChordKernel_hasCondDistrib_uniformFixedBlock
    (n r : ℕ) (x y : ℝ) :
    HasCondDistrib
      (fun z : InitializationCoordinate n r → ℝ ↦
        outerFeatureMatrixFiberGaussianChordKernel
          (outerFeatureMatrixEnvironmentTuple n r z) x y)
      (initializationUniformFixedBlock n r)
      (uniformFixedBlockGaussianChordConditionalKernel n r x y)
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) := by
  let f : (Fin r → ℝ) → ℝ := fun v ↦
    Real.exp (-((outerWeightVariance r : ℝ) * ∑ i, v i ^ 2 / 2)) / 2
  have hf : Measurable f := by
    dsimp only [f]
    fun_prop
  let _ : IsSFiniteKernel
      (uniformFixedBlockHiddenCoordinateChordVectorConditionalKernel n r x y) := by
    unfold uniformFixedBlockHiddenCoordinateChordVectorConditionalKernel
    infer_instance
  change HasCondDistrib
    (f ∘ fun z : InitializationCoordinate n r → ℝ ↦
      outerFeatureMatrixFiberHiddenCoordinateChord
        (outerFeatureMatrixEnvironmentTuple n r z) x y)
    (initializationUniformFixedBlock n r)
    ((uniformFixedBlockHiddenCoordinateChordVectorConditionalKernel n r x y).map f)
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
  exact
    (initialization_outerFeatureMatrixFiberHiddenCoordinateChord_hasCondDistrib_uniformFixedBlock
      n r x y).comp_left hf

/-- At a fixed uniform block, the conditional mean of the actual Gaussian
chord equals its explicit hidden-row Gaussian product profile. -/
theorem uniformFixedBlockGaussianChordConditionalKernel_integral_id
    (n r : ℕ) (x y : ℝ) (u : UniformFixedBlock n) :
    ∫ t, t ∂uniformFixedBlockGaussianChordConditionalKernel n r x y u =
      (∏ _ : Fin r, (Real.sqrt (1 + (outerWeightVariance r : ℝ) *
        (Real.toNNReal ((trainableVariance n : ℝ) * ∑ j,
          (Real.sin (u.1 j * x + u.2.1 j) -
            Real.sin (u.1 j * y + u.2.1 j)) ^ 2) : ℝ)))⁻¹) / 2 := by
  let f : (Fin r → ℝ) → ℝ := fun v ↦
    Real.exp (-((outerWeightVariance r : ℝ) * ∑ i, v i ^ 2 / 2)) / 2
  have hf : Measurable f := by
    dsimp only [f]
    fun_prop
  rw [uniformFixedBlockGaussianChordConditionalKernel, Kernel.map_apply _ hf]
  change ∫ t, id t ∂Measure.map f
    (uniformFixedBlockHiddenCoordinateChordVectorConditionalKernel n r x y u) = _
  rw [integral_map hf.aemeasurable measurable_id.aestronglyMeasurable]
  change ∫ v, Real.exp (-((outerWeightVariance r : ℝ) * ∑ i, v i ^ 2 / 2)) / 2
      ∂uniformFixedBlockHiddenCoordinateChordVectorConditionalKernel n r x y u = _
  rw [integral_div]
  rw [uniformFixedBlockHiddenCoordinateChordVector_conditional_quadraticProfile
    n r x y (outerWeightVariance r) (by positivity) u]

end

end MMNNTrain
