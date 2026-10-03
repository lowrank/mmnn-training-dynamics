import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberGaussianChordRelativeBandRadiusEvent
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformFixedBlockGaussianChordProfile

/-!
The relative Gaussian-chord radius exception on the raw initialization space.

The fixed-block variance is exactly the trainable variance times the existing
empirical sine-square profile.  This moves the remaining radius exception from
the pushed-forward common-block law back to the raw profile probability space.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- The raw initialization event on which a positive Gaussian-chord variance
has relative-band radius greater than `epsilon`. -/
def initializationOuterFeatureMatrixFiberGaussianChordRelativeBandRadiusTailEvent
    (n r : ℕ) (x y delta epsilon : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  {z | 0 < (Real.toNNReal ((trainableVariance n : ℝ) *
      initializationUniformFixedBlockHiddenChordProfile n r x y z) : ℝ) ∧
    epsilon < uniformFixedBlockGaussianChordRelativeBandRadius n r x y delta
      (initializationUniformFixedBlock n r z)}

/-- Decoding the common uniform block identifies its row variance with the
existing empirical sine-square profile. -/
theorem uniformFixedBlockGaussianChordRowVariance_initialization_eq_profile
    (n r : ℕ) (x y : ℝ) (z : InitializationCoordinate n r → ℝ) :
    uniformFixedBlockGaussianChordRowVariance n x y
      (initializationUniformFixedBlock n r z) =
      (Real.toNNReal ((trainableVariance n : ℝ) *
        initializationUniformFixedBlockHiddenChordProfile n r x y z) : ℝ) := by
  rfl

/-- The raw centered Gaussian-chord tail is controlled by the literal
empirical-profile radius exception and the variance-free Chernoff charge. -/
theorem initialization_outerFeatureMatrixFiberGaussianChord_relativeBand_radiusTail_le_profile
    {n r : ℕ} (hr : 0 < r) (x y delta epsilon : ℝ) (hdelta : 0 ≤ delta)
    (hdelta_lt_one : delta < 1) (hepsilon : 0 ≤ epsilon) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      {z | epsilon < |outerFeatureMatrixFiberGaussianChordKernel
        (outerFeatureMatrixEnvironmentTuple n r z) x y -
          uniformFixedBlockGaussianChordConditionalMean n r x y
            (initializationUniformFixedBlock n r z)|} ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandRadiusTailEvent
          n r x y delta epsilon) +
        uniformFixedBlockGaussianChordRelativeBandUniversalCharge r delta := by
  let B : Set (UniformFixedBlock n) :=
    {u | 0 < uniformFixedBlockGaussianChordRowVariance n x y u ∧
      epsilon < uniformFixedBlockGaussianChordRelativeBandRadius n r x y delta u}
  have hB : MeasurableSet B :=
    (measurableSet_Ioi.preimage
      (measurable_uniformFixedBlockGaussianChordRowVariance n x y)).inter
      (measurableSet_Ioi.preimage
        (measurable_uniformFixedBlockGaussianChordRelativeBandRadius n r x y delta))
  have htail :=
    initialization_outerFeatureMatrixFiberGaussianChord_relativeBand_radiusTail_measureReal_le
      (n := n) hr x y delta epsilon hdelta hdelta_lt_one hepsilon
  have hmap :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
          (initializationUniformFixedBlock n r) B =
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandRadiusTailEvent
            n r x y delta epsilon) := by
    rw [Measure.map_apply (measurable_initializationUniformFixedBlock n r) hB]
    apply congrArg (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
    ext z
    change
      (0 < uniformFixedBlockGaussianChordRowVariance n x y
        (initializationUniformFixedBlock n r z) ∧
        epsilon < uniformFixedBlockGaussianChordRelativeBandRadius n r x y delta
          (initializationUniformFixedBlock n r z)) ↔
        (0 < (Real.toNNReal ((trainableVariance n : ℝ) *
          initializationUniformFixedBlockHiddenChordProfile n r x y z) : ℝ) ∧
        epsilon < uniformFixedBlockGaussianChordRelativeBandRadius n r x y delta
          (initializationUniformFixedBlock n r z))
    rw [uniformFixedBlockGaussianChordRowVariance_initialization_eq_profile]
  change _ ≤
    (((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationUniformFixedBlock n r) B).toReal) + _ at htail
  rw [hmap] at htail
  exact htail

end

end MMNNTrain
