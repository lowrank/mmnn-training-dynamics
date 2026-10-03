import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberGaussianChordHighTail
import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberGaussianChordLowTail
import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberGaussianChordReferencePositivity

/-!
A fixed-pair, reference-centered tail for the actual initialized Gaussian
chord.  The energy-level parameterization is inverted at the two positive
reference offsets, so the already proved upper and lower energy tails become
one literal absolute-deviation estimate.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- The energy threshold whose Gaussian-chord level is a prescribed positive
number. -/
def initializationOuterFeatureMatrixFiberGaussianChordEnergyThresholdOfLevel
    (r : ℕ) (level : ℝ) : ℝ :=
  -(2 / (outerWeightVariance r : ℝ)) * Real.log (2 * level)

/-- The Gaussian-chord energy-level map is inverted by the logarithmic
threshold at every positive level and positive rank. -/
theorem uniformFixedBlockGaussianChordHighTailLevel_energyThresholdOfLevel
    (r : ℕ) (hr : 0 < r) (level : ℝ) (hlevel : 0 < level) :
    uniformFixedBlockGaussianChordHighTailLevel r
        (initializationOuterFeatureMatrixFiberGaussianChordEnergyThresholdOfLevel r level) =
      level := by
  have hrReal : 0 < (r : ℝ) := by exact_mod_cast hr
  have hvariance : 0 < (outerWeightVariance r : ℝ) := by
    rw [outerWeightVariance_coe]
    positivity
  have htwoLevel : 0 < 2 * level := by positivity
  have hexponent :
      -((outerWeightVariance r : ℝ) *
        (-(2 / (outerWeightVariance r : ℝ)) * Real.log (2 * level)) / 2) =
      Real.log (2 * level) := by
    field_simp [hvariance.ne']
  rw [uniformFixedBlockGaussianChordHighTailLevel,
    initializationOuterFeatureMatrixFiberGaussianChordEnergyThresholdOfLevel, hexponent,
    Real.exp_log htwoLevel]
  ring

/-- The literal actual Gaussian chord differs from its deterministic reference
by more than the displayed tolerance at one fixed source pair. -/
def initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailEvent
    (n r : ℕ) (x y deviation : ℝ) : Set (InitializationCoordinate n r → ℝ) :=
  {z | deviation <
    |outerFeatureMatrixFiberGaussianChordKernel
        (outerFeatureMatrixEnvironmentTuple n r z) x y -
      initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y|}

/-- The exact fixed-pair charge obtained by applying the existing profile
upper tail and uniform lower tail at the two reference-centered levels. -/
def initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailCharge
    (n r : ℕ) (x y profileEpsilon deviation : ℝ) : ℝ :=
  2 * Real.exp (-profileEpsilon ^ 2 / (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
    boundedIntervalSubgaussianVariance 0 4)) +
    2 * Real.exp ((outerWeightVariance r : ℝ) *
      initializationOuterFeatureMatrixFiberGaussianChordEnergyThresholdOfLevel r
        (initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y +
          deviation) / 2) *
      (initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y +
        initializationUniformFixedBlockGaussianChordProfileReferenceTailRadius n r x y
          profileEpsilon) +
    Real.exp (-initializationOuterFeatureMatrixFiberGaussianChordEnergyThresholdOfLevel r
      (initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y -
        deviation) / 4) *
      ∏ _ : Fin r, (Real.sqrt (1 / 3 : ℝ))⁻¹

/-- At a fixed source pair, the actual initialized Gaussian chord has a
reference-centered two-sided tail.  Positivity of the reference and a
tolerance strictly below it make both inverse energy levels available. -/
theorem initialization_outerFeatureMatrixFiberGaussianChordReferenceAbsTail_measureReal_le
    {n r : ℕ} (k : Fin n) (hn : n ≠ 0) (hr : 0 < r)
    (x y profileEpsilon deviation : ℝ) (hprofileEpsilon : 0 ≤ profileEpsilon)
    (hdeviation : 0 ≤ deviation)
    (hdeviation_lt_reference : deviation <
      initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailEvent
        n r x y deviation) ≤
      initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailCharge
        n r x y profileEpsilon deviation := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let R := initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y
  let upperThreshold :=
    initializationOuterFeatureMatrixFiberGaussianChordEnergyThresholdOfLevel r (R + deviation)
  let lowerThreshold :=
    initializationOuterFeatureMatrixFiberGaussianChordEnergyThresholdOfLevel r (R - deviation)
  let upper : Set (InitializationCoordinate n r → ℝ) :=
    {z | R + deviation <
      outerFeatureMatrixFiberGaussianChordKernel
        (outerFeatureMatrixEnvironmentTuple n r z) x y}
  let lower : Set (InitializationCoordinate n r → ℝ) :=
    {z | outerFeatureMatrixFiberGaussianChordKernel
        (outerFeatureMatrixEnvironmentTuple n r z) x y < R - deviation}
  have hreferencePos : 0 < R := by
    dsimp only [R]
    exact initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_pos k x y
  have hupperLevelPos : 0 < R + deviation := by linarith
  have hlowerLevelPos : 0 < R - deviation := by
    dsimp only [R]
    linarith
  have hupperLevel : uniformFixedBlockGaussianChordHighTailLevel r upperThreshold =
      R + deviation := by
    dsimp only [upperThreshold]
    exact uniformFixedBlockGaussianChordHighTailLevel_energyThresholdOfLevel
      r hr (R + deviation) hupperLevelPos
  have hlowerLevel : uniformFixedBlockGaussianChordHighTailLevel r lowerThreshold =
      R - deviation := by
    dsimp only [lowerThreshold]
    exact uniformFixedBlockGaussianChordHighTailLevel_energyThresholdOfLevel
      r hr (R - deviation) hlowerLevelPos
  have hsplit : initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailEvent
      n r x y deviation ⊆ upper ∪ lower := by
    intro z hz
    change deviation <
      |outerFeatureMatrixFiberGaussianChordKernel
          (outerFeatureMatrixEnvironmentTuple n r z) x y - R| at hz
    by_cases hsign : 0 ≤ outerFeatureMatrixFiberGaussianChordKernel
        (outerFeatureMatrixEnvironmentTuple n r z) x y - R
    · left
      change R + deviation <
        outerFeatureMatrixFiberGaussianChordKernel
          (outerFeatureMatrixEnvironmentTuple n r z) x y
      rw [abs_of_nonneg hsign] at hz
      linarith
    · right
      change outerFeatureMatrixFiberGaussianChordKernel
          (outerFeatureMatrixEnvironmentTuple n r z) x y < R - deviation
      rw [abs_of_neg (lt_of_not_ge hsign)] at hz
      linarith
  have hupperSubset : upper ⊆ initializationOuterFeatureMatrixFiberGaussianChordHighTailEvent
      n r x y upperThreshold := by
    intro z hz
    change R + deviation <
      outerFeatureMatrixFiberGaussianChordKernel
        (outerFeatureMatrixEnvironmentTuple n r z) x y at hz
    change uniformFixedBlockGaussianChordHighTailLevel r upperThreshold <
      outerFeatureMatrixFiberGaussianChordKernel
        (outerFeatureMatrixEnvironmentTuple n r z) x y
    rw [hupperLevel]
    exact hz
  have hlowerSubset : lower ⊆ initializationOuterFeatureMatrixFiberGaussianChordLowTailEvent
      n r x y lowerThreshold := by
    intro z hz
    change outerFeatureMatrixFiberGaussianChordKernel
        (outerFeatureMatrixEnvironmentTuple n r z) x y < R - deviation at hz
    change outerFeatureMatrixFiberGaussianChordKernel
        (outerFeatureMatrixEnvironmentTuple n r z) x y <
      uniformFixedBlockGaussianChordHighTailLevel r lowerThreshold
    rw [hlowerLevel]
    exact hz
  have hupperBound : μ.real upper ≤
      2 * Real.exp (-profileEpsilon ^ 2 / (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
        boundedIntervalSubgaussianVariance 0 4)) +
        2 * Real.exp ((outerWeightVariance r : ℝ) * upperThreshold / 2) *
          (R + initializationUniformFixedBlockGaussianChordProfileReferenceTailRadius n r x y
            profileEpsilon) := by
    calc
      μ.real upper ≤ μ.real
          (initializationOuterFeatureMatrixFiberGaussianChordHighTailEvent
            n r x y upperThreshold) :=
        measureReal_mono hupperSubset (measure_ne_top _ _)
      _ ≤ 2 * Real.exp (-profileEpsilon ^ 2 / (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
          boundedIntervalSubgaussianVariance 0 4)) +
          2 * Real.exp ((outerWeightVariance r : ℝ) * upperThreshold / 2) *
            (R + initializationUniformFixedBlockGaussianChordProfileReferenceTailRadius n r x y
              profileEpsilon) := by
        dsimp only [μ, R]
        exact initialization_outerFeatureMatrixFiberGaussianChordHighTail_measureReal_le_reference
          k hr x y profileEpsilon upperThreshold hprofileEpsilon
  have hlowerBound : μ.real lower ≤
      Real.exp (-lowerThreshold / 4) * ∏ _ : Fin r, (Real.sqrt (1 / 3 : ℝ))⁻¹ := by
    calc
      μ.real lower ≤ μ.real
          (initializationOuterFeatureMatrixFiberGaussianChordLowTailEvent
            n r x y lowerThreshold) :=
        measureReal_mono hlowerSubset (measure_ne_top _ _)
      _ ≤ Real.exp (-lowerThreshold / 4) * ∏ _ : Fin r, (Real.sqrt (1 / 3 : ℝ))⁻¹ := by
        dsimp only [μ]
        exact initialization_outerFeatureMatrixFiberGaussianChordLowTail_measureReal_le
          hn hr x y lowerThreshold
  change μ.real
      (initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailEvent
        n r x y deviation) ≤ _
  calc
    μ.real (initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailEvent
        n r x y deviation) ≤ μ.real (upper ∪ lower) :=
      measureReal_mono hsplit (measure_ne_top _ _)
    _ ≤ μ.real upper + μ.real lower := measureReal_union_le _ _
    _ ≤ (2 * Real.exp (-profileEpsilon ^ 2 / (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
          boundedIntervalSubgaussianVariance 0 4)) +
          2 * Real.exp ((outerWeightVariance r : ℝ) * upperThreshold / 2) *
            (R + initializationUniformFixedBlockGaussianChordProfileReferenceTailRadius n r x y
              profileEpsilon)) +
        Real.exp (-lowerThreshold / 4) * ∏ _ : Fin r, (Real.sqrt (1 / 3 : ℝ))⁻¹ := by
      gcongr
    _ = initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailCharge
        n r x y profileEpsilon deviation := by
      rfl

end

end MMNNTrain
