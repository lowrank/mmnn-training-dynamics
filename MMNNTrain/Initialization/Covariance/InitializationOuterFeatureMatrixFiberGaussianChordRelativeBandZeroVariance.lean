import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberGaussianChordZeroVariance

/-!
The conditional Gaussian-chord tail with its zero-variance fiber retained.

Positive-variance fibers use the relative Chernoff band.  Zero-variance
fibers are exact atoms at their conditional mean, so they need not be charged
as failures of the positive-variance environment.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- The positive-variance relative band directly bounds the centered fiber
tail once its radius and charge have uniform values. -/
theorem uniformFixedBlockGaussianChordConditionalKernel_relativeBand_absTail_measureReal_le
    {n r : ℕ} (hr : 0 < r) (x y delta epsilon C : ℝ) (hdelta : 0 ≤ delta)
    (hdelta_lt_one : delta < 1) (u : UniformFixedBlock n)
    (hvariance : 0 < uniformFixedBlockGaussianChordRowVariance n x y u)
    (hradius : uniformFixedBlockGaussianChordRelativeBandRadius n r x y delta u ≤ epsilon)
    (hcharge : uniformFixedBlockGaussianChordRelativeBandCharge n r x y delta u ≤ C) :
    (uniformFixedBlockGaussianChordConditionalKernel n r x y u).real
      {t | epsilon < |t - uniformFixedBlockGaussianChordConditionalMean n r x y u|} ≤ C := by
  let _ : IsFiniteKernel
      (uniformFixedBlockHiddenCoordinateChordVectorConditionalKernel n r x y) := by
    unfold uniformFixedBlockHiddenCoordinateChordVectorConditionalKernel
    infer_instance
  let _ : IsFiniteKernel (uniformFixedBlockGaussianChordConditionalKernel n r x y) := by
    unfold uniformFixedBlockGaussianChordConditionalKernel
    infer_instance
  have hband :=
    uniformFixedBlockGaussianChordConditionalKernel_relativeBand_compl_measureReal_le_named
      n r hr x y delta hdelta hdelta_lt_one u hvariance
  have hcontain : uniformFixedBlockGaussianChordConditionalMean n r x y u - epsilon ≤
        uniformFixedBlockGaussianChordRelativeBandLowerEndpoint n r x y delta u ∧
      uniformFixedBlockGaussianChordRelativeBandUpperEndpoint n r x y delta u ≤
        uniformFixedBlockGaussianChordConditionalMean n r x y u + epsilon := by
    unfold uniformFixedBlockGaussianChordRelativeBandRadius at hradius
    constructor <;> linarith [le_max_left
      (uniformFixedBlockGaussianChordConditionalMean n r x y u -
        uniformFixedBlockGaussianChordRelativeBandLowerEndpoint n r x y delta u)
      (uniformFixedBlockGaussianChordRelativeBandUpperEndpoint n r x y delta u -
        uniformFixedBlockGaussianChordConditionalMean n r x y u), le_max_right
      (uniformFixedBlockGaussianChordConditionalMean n r x y u -
        uniformFixedBlockGaussianChordRelativeBandLowerEndpoint n r x y delta u)
      (uniformFixedBlockGaussianChordRelativeBandUpperEndpoint n r x y delta u -
        uniformFixedBlockGaussianChordConditionalMean n r x y u)]
  refine (measureReal_mono ?_).trans (hband.trans hcharge)
  intro t ht
  simp only [Set.mem_ofPred_eq] at ht
  simp only [Set.mem_compl_iff, Set.mem_Icc]
  intro hinterval
  apply (not_le_of_gt ht)
  apply abs_le.mpr
  constructor <;> linarith [hcontain.1, hcontain.2, hinterval.1, hinterval.2]

/-- The raw initialized Gaussian chord has the relative-band tail on positive
fibers, while zero-variance fibers contribute no centered deviation. -/
theorem initialization_outerFeatureMatrixFiberGaussianChord_relativeBand_absTail_on_or_zero
    {n r : ℕ} (hr : 0 < r) (x y delta epsilon C : ℝ) (hdelta : 0 ≤ delta)
    (hdelta_lt_one : delta < 1) (hepsilon : 0 ≤ epsilon) (hC : 0 ≤ C)
    (A : Set (UniformFixedBlock n)) (hA : MeasurableSet A)
    (hvariance : ∀ u ∈ A, 0 < uniformFixedBlockGaussianChordRowVariance n x y u)
    (hradius : ∀ u ∈ A,
      uniformFixedBlockGaussianChordRelativeBandRadius n r x y delta u ≤ epsilon)
    (hcharge : ∀ u ∈ A,
      uniformFixedBlockGaussianChordRelativeBandCharge n r x y delta u ≤ C) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      {z | epsilon < |outerFeatureMatrixFiberGaussianChordKernel
        (outerFeatureMatrixEnvironmentTuple n r z) x y -
          uniformFixedBlockGaussianChordConditionalMean n r x y
            (initializationUniformFixedBlock n r z)|} ≤
      ((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationUniformFixedBlock n r)).real
        (A ∪ {u | uniformFixedBlockGaussianChordRowVariance n x y u = 0})ᶜ + C := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X : (InitializationCoordinate n r → ℝ) → UniformFixedBlock n :=
    initializationUniformFixedBlock n r
  let Y : (InitializationCoordinate n r → ℝ) → ℝ := fun z ↦
    outerFeatureMatrixFiberGaussianChordKernel
      (outerFeatureMatrixEnvironmentTuple n r z) x y
  let κ : Kernel (UniformFixedBlock n) ℝ :=
    uniformFixedBlockGaussianChordConditionalKernel n r x y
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
  have hzero : MeasurableSet
      {u | uniformFixedBlockGaussianChordRowVariance n x y u = 0} :=
    MeasurableSet.preimage (measurableSet_singleton 0)
      (measurable_uniformFixedBlockGaussianChordRowVariance n x y)
  have hcond : HasCondDistrib Y X κ μ := by
    simpa only [μ, X, Y, κ] using
      initialization_outerFeatureMatrixFiberGaussianChordKernel_hasCondDistrib_uniformFixedBlock
        n r x y
  have htail (u : UniformFixedBlock n)
      (hu : u ∈ A ∪ {u | uniformFixedBlockGaussianChordRowVariance n x y u = 0}) :
      (κ u).real
        {t | epsilon < |t - uniformFixedBlockGaussianChordConditionalMean n r x y u|} ≤ C := by
    rcases hu with hu | hu
    · exact uniformFixedBlockGaussianChordConditionalKernel_relativeBand_absTail_measureReal_le
        hr x y delta epsilon C hdelta hdelta_lt_one u (hvariance u hu)
        (hradius u hu) (hcharge u hu)
    · rw [uniformFixedBlockGaussianChordConditionalKernel_absTail_measureReal_eq_zero
      x y epsilon u hepsilon hu]
      exact hC
  have hmeasure := MMNNTrain.HasCondDistrib.measureReal_preimage_abs_sub_gt_le_on hcond
    (hA.union hzero) (uniformFixedBlockGaussianChordConditionalMean n r x y)
    (measurable_uniformFixedBlockGaussianChordConditionalMean n r x y) epsilon C hC htail
  simpa only [μ, X, Y, κ] using hmeasure

end

end MMNNTrain
