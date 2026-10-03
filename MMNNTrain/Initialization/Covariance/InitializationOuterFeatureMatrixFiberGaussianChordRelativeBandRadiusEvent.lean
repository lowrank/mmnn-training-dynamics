import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberGaussianChordRelativeBandCharge

/-!
The canonical positive-variance radius event for a Gaussian-chord band.

After the relative Chernoff charge has canceled its variance dependence, the
only common-block exceptional event is where the radius exceeds its selected
tolerance.  This module packages that event and exposes the exact raw-tail
reduction which the empirical sine-square profile must subsequently bound.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- The positive-variance common-block event on which the relative-band
radius is at most `epsilon`. -/
def uniformFixedBlockGaussianChordRelativeBandRadiusGoodEvent
    (n r : ℕ) (x y delta epsilon : ℝ) : Set (UniformFixedBlock n) :=
  {u | 0 < uniformFixedBlockGaussianChordRowVariance n x y u ∧
    uniformFixedBlockGaussianChordRelativeBandRadius n r x y delta u ≤ epsilon}

/-- Every fixed-block Gaussian-chord row variance is nonnegative. -/
theorem uniformFixedBlockGaussianChordRowVariance_nonneg
    (n : ℕ) (x y : ℝ) (u : UniformFixedBlock n) :
    0 ≤ uniformFixedBlockGaussianChordRowVariance n x y u := by
  unfold uniformFixedBlockGaussianChordRowVariance
  exact NNReal.zero_le_coe

/-- The relative-band radius is measurable in the common uniform block. -/
theorem measurable_uniformFixedBlockGaussianChordRelativeBandRadius
    (n r : ℕ) (x y delta : ℝ) :
    Measurable (uniformFixedBlockGaussianChordRelativeBandRadius n r x y delta) := by
  have hvariance := measurable_uniformFixedBlockGaussianChordRowVariance n x y
  have hmean := measurable_uniformFixedBlockGaussianChordConditionalMean n r x y
  have hlevel (c : ℝ) :
      Measurable (fun u ↦ uniformFixedBlockGaussianChordHighTailLevel r
        (c * (r : ℝ) * uniformFixedBlockGaussianChordRowVariance n x y u)) := by
    unfold uniformFixedBlockGaussianChordHighTailLevel
    fun_prop
  unfold uniformFixedBlockGaussianChordRelativeBandRadius
    uniformFixedBlockGaussianChordRelativeBandLowerEndpoint
    uniformFixedBlockGaussianChordRelativeBandUpperEndpoint
  exact (hmean.sub (hlevel (1 + delta))).max ((hlevel (1 - delta)).sub hmean)

/-- The canonical positive-variance radius good event is measurable. -/
theorem measurableSet_uniformFixedBlockGaussianChordRelativeBandRadiusGoodEvent
    (n r : ℕ) (x y delta epsilon : ℝ) :
    MeasurableSet
      (uniformFixedBlockGaussianChordRelativeBandRadiusGoodEvent n r x y delta epsilon) := by
  unfold uniformFixedBlockGaussianChordRelativeBandRadiusGoodEvent
  exact (measurableSet_Ioi.preimage
    (measurable_uniformFixedBlockGaussianChordRowVariance n x y)).inter
      (measurableSet_Iic.preimage
        (measurable_uniformFixedBlockGaussianChordRelativeBandRadius n r x y delta))

/-- The raw centered tail reduces exactly to positive-variance blocks whose
relative-band radius exceeds `epsilon`, plus the variance-free Chernoff charge. -/
theorem initialization_outerFeatureMatrixFiberGaussianChord_relativeBand_radiusTail_measureReal_le
    {n r : ℕ} (hr : 0 < r) (x y delta epsilon : ℝ) (hdelta : 0 ≤ delta)
    (hdelta_lt_one : delta < 1) (hepsilon : 0 ≤ epsilon) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      {z | epsilon < |outerFeatureMatrixFiberGaussianChordKernel
        (outerFeatureMatrixEnvironmentTuple n r z) x y -
          uniformFixedBlockGaussianChordConditionalMean n r x y
            (initializationUniformFixedBlock n r z)|} ≤
      ((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationUniformFixedBlock n r)).real
        {u | 0 < uniformFixedBlockGaussianChordRowVariance n x y u ∧
          epsilon < uniformFixedBlockGaussianChordRelativeBandRadius n r x y delta u} +
        uniformFixedBlockGaussianChordRelativeBandUniversalCharge r delta := by
  let A := uniformFixedBlockGaussianChordRelativeBandRadiusGoodEvent n r x y delta epsilon
  have hA : MeasurableSet A := by
    simpa only [A] using
      measurableSet_uniformFixedBlockGaussianChordRelativeBandRadiusGoodEvent n r x y delta
        epsilon
  have hvariance : ∀ u ∈ A, 0 < uniformFixedBlockGaussianChordRowVariance n x y u := by
    intro u hu
    exact hu.1
  have hradius : ∀ u ∈ A,
      uniformFixedBlockGaussianChordRelativeBandRadius n r x y delta u ≤ epsilon := by
    intro u hu
    exact hu.2
  have hset :
      (A ∪ {u | uniformFixedBlockGaussianChordRowVariance n x y u = 0})ᶜ =
        {u | 0 < uniformFixedBlockGaussianChordRowVariance n x y u ∧
          epsilon < uniformFixedBlockGaussianChordRelativeBandRadius n r x y delta u} := by
    ext u
    constructor
    · intro hu
      simp only [mem_compl_iff, mem_union, mem_ofPred_eq, not_or] at hu
      have hpositive : 0 < uniformFixedBlockGaussianChordRowVariance n x y u :=
        lt_of_le_of_ne (uniformFixedBlockGaussianChordRowVariance_nonneg n x y u) (Ne.symm hu.2)
      refine ⟨hpositive, ?_⟩
      exact lt_of_not_ge fun hradius ↦ hu.1 ⟨hpositive, hradius⟩
    · rintro ⟨hpositive, hradius⟩
      simp only [mem_compl_iff, mem_union, mem_ofPred_eq, not_or]
      exact ⟨fun hgood ↦ not_lt_of_ge hgood.2 hradius, ne_of_gt hpositive⟩
  have htail :=
    initialization_outerFeatureMatrixFiberGaussianChord_relativeBand_radiusTail_on_or_zero
      hr x y delta epsilon hdelta hdelta_lt_one hepsilon A hA hvariance hradius
  rw [hset] at htail
  exact htail

end

end MMNNTrain
