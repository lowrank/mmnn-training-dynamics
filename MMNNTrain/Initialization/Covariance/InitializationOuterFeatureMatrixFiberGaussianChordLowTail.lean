import MMNNTrain.Scaffold.Probability.Conditioning.ConditionalKernelTailIntegrationUniform
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformFixedBlockGaussianChordConditionalLowTailUniform

/-!
Unconditional transport of the uniform Gaussian hidden-chord lower tail.

The deterministic variance envelope makes the conditional Chernoff charge
uniform, so the exact conditional law transports it without an exceptional
common-environment event.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- The actual initialized Gaussian-chord lower-tail event at an energy
threshold. -/
def initializationOuterFeatureMatrixFiberGaussianChordLowTailEvent
    (n r : ℕ) (x y threshold : ℝ) : Set (InitializationCoordinate n r → ℝ) :=
  {z | outerFeatureMatrixFiberGaussianChordKernel
    (outerFeatureMatrixEnvironmentTuple n r z) x y <
      uniformFixedBlockGaussianChordHighTailLevel r threshold}

/-- The literal initialized Gaussian chord has the uniform lower tail induced
by the bounded sine-chord variance envelope. -/
theorem initialization_outerFeatureMatrixFiberGaussianChordLowTail_measureReal_le
    {n r : ℕ} (hn : n ≠ 0) (hr : 0 < r) (x y threshold : ℝ) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (initializationOuterFeatureMatrixFiberGaussianChordLowTailEvent n r x y threshold) ≤
      Real.exp (-threshold / 4) *
        ∏ _ : Fin r, (Real.sqrt (1 / 3 : ℝ))⁻¹ := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X : (InitializationCoordinate n r → ℝ) → UniformFixedBlock n :=
    initializationUniformFixedBlock n r
  let Y : (InitializationCoordinate n r → ℝ) → ℝ := fun z ↦
    outerFeatureMatrixFiberGaussianChordKernel
      (outerFeatureMatrixEnvironmentTuple n r z) x y
  let κ : Kernel (UniformFixedBlock n) ℝ :=
    uniformFixedBlockGaussianChordConditionalKernel n r x y
  let B : Set ℝ := {t | t < uniformFixedBlockGaussianChordHighTailLevel r threshold}
  let q : ℝ := Real.exp (-threshold / 4) *
    ∏ _ : Fin r, (Real.sqrt (1 / 3 : ℝ))⁻¹
  let _ : IsProbabilityMeasure μ := by
    dsimp only [μ]
    infer_instance
  let _ : IsFiniteKernel
      (uniformFixedBlockHiddenCoordinateChordVectorConditionalKernel n r x y) := by
    unfold uniformFixedBlockHiddenCoordinateChordVectorConditionalKernel
    infer_instance
  let _ : IsFiniteKernel κ := by
    dsimp only [κ, uniformFixedBlockGaussianChordConditionalKernel]
    infer_instance
  have hB : MeasurableSet B := measurableSet_Iio
  have hq : 0 ≤ q := by
    dsimp only [q]
    exact mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun i hi ↦
      inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hcond : HasCondDistrib Y X κ μ := by
    simpa only [μ, X, Y, κ] using
      initialization_outerFeatureMatrixFiberGaussianChordKernel_hasCondDistrib_uniformFixedBlock
        n r x y
  have hkernel (u : UniformFixedBlock n) : κ u B ≤ ENNReal.ofReal q := by
    have htail := uniformFixedBlockGaussianChordConditionalKernel_lowTail_measureReal_le_uniform
      hn hr x y threshold u
    rw [Measure.real] at htail
    apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal hq]
    simpa only [κ, B, q] using htail
  have hmeasure := HasCondDistrib.measure_preimage_le_of_forall hcond hB hkernel
  change μ.real (Y ⁻¹' B) ≤ q
  rw [Measure.real]
  calc
    (μ (Y ⁻¹' B)).toReal ≤ (ENNReal.ofReal q).toReal :=
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeasure
    _ = q := ENNReal.toReal_ofReal hq

end

end MMNNTrain
