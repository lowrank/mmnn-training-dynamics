import MMNNTrain.Scaffold.Probability.Conditioning.ConditionalKernelParametricBandTail
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformFixedBlockGaussianChordConditionalBandTail

/-!
Transport of the variance-sensitive Gaussian-chord band to initialized MMNN.

The conditional hidden-row estimate is converted to the actual initialized
chord on any measurable environment where its variance, radius, and Chernoff
charge have uniform bounds.  The zero-variance environment and a concrete
profile-based choice of that environment remain separate analytic steps.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- The variance of one conditional hidden-coordinate chord row. -/
def uniformFixedBlockGaussianChordRowVariance
    (n : ℕ) (x y : ℝ) (u : UniformFixedBlock n) : ℝ :=
  (Real.toNNReal ((trainableVariance n : ℝ) * ∑ j,
    (Real.sin (u.1 j * x + u.2.1 j) - Real.sin (u.1 j * y + u.2.1 j)) ^ 2) : ℝ)

/-- The exact conditional mean of the fixed-block Gaussian chord. -/
def uniformFixedBlockGaussianChordConditionalMean
    (n r : ℕ) (x y : ℝ) (u : UniformFixedBlock n) : ℝ :=
  (∏ _ : Fin r, (Real.sqrt (1 + (outerWeightVariance r : ℝ) *
    uniformFixedBlockGaussianChordRowVariance n x y u))⁻¹) / 2

/-- The lower chord endpoint obtained from the upper relative-energy endpoint. -/
def uniformFixedBlockGaussianChordRelativeBandLowerEndpoint
    (n r : ℕ) (x y delta : ℝ) (u : UniformFixedBlock n) : ℝ :=
  uniformFixedBlockGaussianChordHighTailLevel r
    ((1 + delta) * (r : ℝ) * uniformFixedBlockGaussianChordRowVariance n x y u)

/-- The upper chord endpoint obtained from the lower relative-energy endpoint. -/
def uniformFixedBlockGaussianChordRelativeBandUpperEndpoint
    (n r : ℕ) (x y delta : ℝ) (u : UniformFixedBlock n) : ℝ :=
  uniformFixedBlockGaussianChordHighTailLevel r
    ((1 - delta) * (r : ℝ) * uniformFixedBlockGaussianChordRowVariance n x y u)

/-- The deterministic radius needed to contain the relative chord band about
its conditional mean. -/
def uniformFixedBlockGaussianChordRelativeBandRadius
    (n r : ℕ) (x y delta : ℝ) (u : UniformFixedBlock n) : ℝ :=
  max
    (uniformFixedBlockGaussianChordConditionalMean n r x y u -
      uniformFixedBlockGaussianChordRelativeBandLowerEndpoint n r x y delta u)
    (uniformFixedBlockGaussianChordRelativeBandUpperEndpoint n r x y delta u -
      uniformFixedBlockGaussianChordConditionalMean n r x y u)

/-- The exact two-sided Chernoff charge of the relative fixed-block chord band. -/
def uniformFixedBlockGaussianChordRelativeBandCharge
    (n r : ℕ) (x y delta : ℝ) (u : UniformFixedBlock n) : ℝ :=
  Real.exp (-((delta / ((1 + delta) * uniformFixedBlockGaussianChordRowVariance n x y u)) *
    ((1 + delta) * (r : ℝ) * uniformFixedBlockGaussianChordRowVariance n x y u) / 2)) *
      ∏ _ : Fin r, (Real.sqrt (1 -
        (delta / ((1 + delta) * uniformFixedBlockGaussianChordRowVariance n x y u)) *
          uniformFixedBlockGaussianChordRowVariance n x y u))⁻¹ +
    Real.exp ((delta / ((1 - delta) * uniformFixedBlockGaussianChordRowVariance n x y u)) *
      ((1 - delta) * (r : ℝ) * uniformFixedBlockGaussianChordRowVariance n x y u) / 2) *
      ∏ _ : Fin r, (Real.sqrt (1 +
        (delta / ((1 - delta) * uniformFixedBlockGaussianChordRowVariance n x y u)) *
          uniformFixedBlockGaussianChordRowVariance n x y u))⁻¹

/-- The fixed-block row variance is measurable in the common uniform block. -/
theorem measurable_uniformFixedBlockGaussianChordRowVariance
    (n : ℕ) (x y : ℝ) :
    Measurable (uniformFixedBlockGaussianChordRowVariance n x y) := by
  unfold uniformFixedBlockGaussianChordRowVariance
  fun_prop

/-- The explicit fixed-block conditional mean is measurable. -/
theorem measurable_uniformFixedBlockGaussianChordConditionalMean
    (n r : ℕ) (x y : ℝ) :
    Measurable (uniformFixedBlockGaussianChordConditionalMean n r x y) := by
  unfold uniformFixedBlockGaussianChordConditionalMean
  apply Measurable.div
  · refine Finset.measurable_prod (Finset.univ : Finset (Fin r)) fun _ _ ↦ ?_
    exact (measurable_const.add
      ((measurable_uniformFixedBlockGaussianChordRowVariance n x y).const_mul
        (outerWeightVariance r : ℝ))).sqrt.inv
  · exact measurable_const

/-- The exact displayed conditional mean agrees with the conditional kernel integral. -/
theorem uniformFixedBlockGaussianChordConditionalMean_eq_integral
    (n r : ℕ) (x y : ℝ) (u : UniformFixedBlock n) :
    uniformFixedBlockGaussianChordConditionalMean n r x y u =
      ∫ t, t ∂uniformFixedBlockGaussianChordConditionalKernel n r x y u := by
  rw [uniformFixedBlockGaussianChordConditionalKernel_integral_id]
  rfl

/-- The relative fixed-block Chernoff theorem with named endpoints and charge. -/
theorem uniformFixedBlockGaussianChordConditionalKernel_relativeBand_compl_measureReal_le_named
    (n r : ℕ) (hr : 0 < r) (x y delta : ℝ) (hdelta : 0 ≤ delta)
    (hdelta_lt_one : delta < 1) (u : UniformFixedBlock n)
    (hvariance : 0 < uniformFixedBlockGaussianChordRowVariance n x y u) :
    (uniformFixedBlockGaussianChordConditionalKernel n r x y u).real
      (Set.Icc
        (uniformFixedBlockGaussianChordRelativeBandLowerEndpoint n r x y delta u)
        (uniformFixedBlockGaussianChordRelativeBandUpperEndpoint n r x y delta u))ᶜ ≤
      uniformFixedBlockGaussianChordRelativeBandCharge n r x y delta u := by
  simpa only [uniformFixedBlockGaussianChordRelativeBandLowerEndpoint,
    uniformFixedBlockGaussianChordRelativeBandUpperEndpoint,
    uniformFixedBlockGaussianChordRelativeBandCharge,
    uniformFixedBlockGaussianChordRowVariance] using
    uniformFixedBlockGaussianChordConditionalKernel_relativeBand_compl_measureReal_le
      n r hr x y delta hdelta hdelta_lt_one u hvariance

/-- The actual initialized Gaussian chord's deviation from its conditional
mean is controlled on a measurable positive-variance environment. -/
theorem initialization_outerFeatureMatrixFiberGaussianChord_relativeBand_absTail_measureReal_le_on
    {n r : ℕ} (hr : 0 < r) (x y delta epsilon C : ℝ) (hdelta : 0 ≤ delta)
    (hdelta_lt_one : delta < 1) (hC : 0 ≤ C) (A : Set (UniformFixedBlock n))
    (hA : MeasurableSet A)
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
          (initializationUniformFixedBlock n r)).real Aᶜ + C := by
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
  have hcond : HasCondDistrib Y X κ μ := by
    simpa only [μ, X, Y, κ] using
      initialization_outerFeatureMatrixFiberGaussianChordKernel_hasCondDistrib_uniformFixedBlock
        n r x y
  have hband (u : UniformFixedBlock n) (hu : u ∈ A) :
      (κ u).real
        (Set.Icc
          (uniformFixedBlockGaussianChordRelativeBandLowerEndpoint n r x y delta u)
          (uniformFixedBlockGaussianChordRelativeBandUpperEndpoint n r x y delta u))ᶜ ≤ C :=
    (uniformFixedBlockGaussianChordConditionalKernel_relativeBand_compl_measureReal_le_named
      n r hr x y delta hdelta hdelta_lt_one u (hvariance u hu)).trans (hcharge u hu)
  have hcontain (u : UniformFixedBlock n) (hu : u ∈ A) :
      uniformFixedBlockGaussianChordConditionalMean n r x y u - epsilon ≤
          uniformFixedBlockGaussianChordRelativeBandLowerEndpoint n r x y delta u ∧
        uniformFixedBlockGaussianChordRelativeBandUpperEndpoint n r x y delta u ≤
          uniformFixedBlockGaussianChordConditionalMean n r x y u + epsilon := by
    have hradius := hradius u hu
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
  have htail := MMNNTrain.HasCondDistrib.measureReal_preimage_abs_sub_gt_le_of_band_on hcond hA
    (uniformFixedBlockGaussianChordConditionalMean n r x y)
    (uniformFixedBlockGaussianChordRelativeBandLowerEndpoint n r x y delta)
    (uniformFixedBlockGaussianChordRelativeBandUpperEndpoint n r x y delta)
    (measurable_uniformFixedBlockGaussianChordConditionalMean n r x y) epsilon C hC hband hcontain
  simpa only [μ, X, Y, κ] using htail

end

end MMNNTrain
