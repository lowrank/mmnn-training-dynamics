import MMNNTrain.Scaffold.Probability.Conditioning.ConditionalKernelTailIntegrationOnEvent
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformFixedBlockGaussianChordConditionalTail

/-!
Transport of the conditional Gaussian-chord high tail to the actual initialized
fixed-fiber chord.  The result charges only the exceptional uniform-block
profile event; it does not yet make a source-grid or continuum claim.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- The actual initialized fixed-fiber Gaussian chord high-tail event. -/
def initializationOuterFeatureMatrixFiberGaussianChordHighTailEvent
    (n r : ℕ) (x y threshold : ℝ) : Set (InitializationCoordinate n r → ℝ) :=
  {z | uniformFixedBlockGaussianChordHighTailLevel r threshold <
    outerFeatureMatrixFiberGaussianChordKernel
      (outerFeatureMatrixEnvironmentTuple n r z) x y}

/-- The conditional Gaussian-chord high-tail charge is twice the exponential
factor times its literal conditional mean. -/
theorem uniformFixedBlockGaussianChordConditionalKernel_highTail_measureReal_le_mean
    (n r : ℕ) (hr : 0 < r) (x y threshold : ℝ) (u : UniformFixedBlock n) :
    (uniformFixedBlockGaussianChordConditionalKernel n r x y u).real
      {t | uniformFixedBlockGaussianChordHighTailLevel r threshold < t} ≤
      2 * Real.exp ((outerWeightVariance r : ℝ) * threshold / 2) *
        ∫ t, t ∂uniformFixedBlockGaussianChordConditionalKernel n r x y u := by
  calc
    (uniformFixedBlockGaussianChordConditionalKernel n r x y u).real
        {t | uniformFixedBlockGaussianChordHighTailLevel r threshold < t} ≤
        Real.exp ((outerWeightVariance r : ℝ) * threshold / 2) *
          ∏ _ : Fin r, (Real.sqrt (1 + (outerWeightVariance r : ℝ) *
            (Real.toNNReal ((trainableVariance n : ℝ) * ∑ j,
              (Real.sin (u.1 j * x + u.2.1 j) -
                Real.sin (u.1 j * y + u.2.1 j)) ^ 2) : ℝ)))⁻¹ :=
      uniformFixedBlockGaussianChordConditionalKernel_highTail_measureReal_le
        n r hr x y threshold u
    _ = 2 * Real.exp ((outerWeightVariance r : ℝ) * threshold / 2) *
        ∫ t, t ∂uniformFixedBlockGaussianChordConditionalKernel n r x y u := by
      rw [uniformFixedBlockGaussianChordConditionalKernel_integral_id]
      ring

/-- A profile upper bound outside its excess event transports the conditional
Gaussian-chord high tail to the actual initialized fixed-fiber chord. -/
theorem initialization_outerFeatureMatrixFiberGaussianChordHighTail_measureReal_le_profile_excess
    (n r : ℕ) (hr : 0 < r) (x y threshold q : ℝ) (hq : 0 ≤ q) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (initializationOuterFeatureMatrixFiberGaussianChordHighTailEvent n r x y threshold) ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        {z | q < initializationUniformFixedBlockGaussianChordProfile n r x y z} +
      2 * Real.exp ((outerWeightVariance r : ℝ) * threshold / 2) * q := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X : (InitializationCoordinate n r → ℝ) → UniformFixedBlock n :=
    initializationUniformFixedBlock n r
  let Y : (InitializationCoordinate n r → ℝ) → ℝ := fun z ↦
    outerFeatureMatrixFiberGaussianChordKernel
      (outerFeatureMatrixEnvironmentTuple n r z) x y
  let κ : Kernel (UniformFixedBlock n) ℝ :=
    uniformFixedBlockGaussianChordConditionalKernel n r x y
  let p : UniformFixedBlock n → ℝ := fun u ↦
    (∏ _ : Fin r, (Real.sqrt (1 + (outerWeightVariance r : ℝ) *
      (Real.toNNReal ((trainableVariance n : ℝ) * ∑ j,
        (Real.sin (u.1 j * x + u.2.1 j) -
          Real.sin (u.1 j * y + u.2.1 j)) ^ 2) : ℝ)))⁻¹) / 2
  let A : Set (UniformFixedBlock n) := {u | p u ≤ q}
  let B : Set ℝ := {t | uniformFixedBlockGaussianChordHighTailLevel r threshold < t}
  let c : ℝ≥0∞ := ENNReal.ofReal
    (2 * Real.exp ((outerWeightVariance r : ℝ) * threshold / 2) * q)
  let _ : IsProbabilityMeasure μ := by
    dsimp only [μ]
    infer_instance
  let _ : IsProbabilityMeasure
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationHiddenWeightMatrix n r)) :=
    Measure.isProbabilityMeasure_map (measurable_initializationHiddenWeightMatrix n r).aemeasurable
  let _ : IsFiniteKernel
      (uniformFixedBlockHiddenCoordinateChordVectorConditionalKernel n r x y) := by
    unfold uniformFixedBlockHiddenCoordinateChordVectorConditionalKernel
    infer_instance
  let _ : IsFiniteKernel κ := by
    dsimp only [κ, uniformFixedBlockGaussianChordConditionalKernel]
    infer_instance
  let _ : IsProbabilityMeasure (μ.map X) := by
    exact Measure.isProbabilityMeasure_map
      (measurable_initializationUniformFixedBlock n r).aemeasurable
  have hp : Measurable p := by
    dsimp only [p]
    fun_prop
  have hA : MeasurableSet A := measurableSet_Iic.preimage hp
  have hB : MeasurableSet B := measurableSet_Ioi
  have hc_nonneg : 0 ≤ 2 * Real.exp ((outerWeightVariance r : ℝ) * threshold / 2) * q :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) hq
  have hc : c ≠ ∞ := by
    exact ENNReal.ofReal_ne_top
  have hcReal : c.toReal =
      2 * Real.exp ((outerWeightVariance r : ℝ) * threshold / 2) * q := by
    simp only [c, ENNReal.toReal_ofReal hc_nonneg]
  have hkernel : ∀ u ∈ A, κ u B ≤ c := by
    intro u hu
    have htail : (κ u).real B ≤ 2 * Real.exp ((outerWeightVariance r : ℝ) * threshold / 2) *
        p u := by
      calc
        (κ u).real B ≤ Real.exp ((outerWeightVariance r : ℝ) * threshold / 2) *
            ∏ _ : Fin r, (Real.sqrt (1 + (outerWeightVariance r : ℝ) *
              (Real.toNNReal ((trainableVariance n : ℝ) * ∑ j,
                (Real.sin (u.1 j * x + u.2.1 j) -
                  Real.sin (u.1 j * y + u.2.1 j)) ^ 2) : ℝ)))⁻¹ :=
          uniformFixedBlockGaussianChordConditionalKernel_highTail_measureReal_le
            n r hr x y threshold u
        _ = 2 * Real.exp ((outerWeightVariance r : ℝ) * threshold / 2) * p u := by
          dsimp only [p]
          ring
    have hcharge : 2 * Real.exp ((outerWeightVariance r : ℝ) * threshold / 2) * p u ≤
        2 * Real.exp ((outerWeightVariance r : ℝ) * threshold / 2) * q := by
      exact mul_le_mul_of_nonneg_left hu (mul_nonneg (by norm_num) (Real.exp_pos _).le)
    apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) hc).mp
    rw [hcReal]
    exact htail.trans hcharge
  have hcond : HasCondDistrib Y X κ μ := by
    simpa only [μ, X, Y, κ] using
      initialization_outerFeatureMatrixFiberGaussianChordKernel_hasCondDistrib_uniformFixedBlock
        n r x y
  have hmeasure := HasCondDistrib.measure_preimage_le_measure_map_compl_add_of_forall_on
    hcond hA hB hkernel
  have hmap : μ.map X Aᶜ =
      μ {z | q < initializationUniformFixedBlockGaussianChordProfile n r x y z} := by
    rw [Measure.map_apply (measurable_initializationUniformFixedBlock n r) hA.compl]
    apply congrArg μ
    ext z
    change ¬p (X z) ≤ q ↔ q < initializationUniformFixedBlockGaussianChordProfile n r x y z
    rw [not_le]
    rfl
  have hright : μ.map X Aᶜ + c ≠ ∞ := by
    apply ENNReal.add_ne_top.mpr
    exact ⟨measure_ne_top _ _, hc⟩
  change μ.real (Y ⁻¹' B) ≤
    μ.real {z | q < initializationUniformFixedBlockGaussianChordProfile n r x y z} +
    2 * Real.exp ((outerWeightVariance r : ℝ) * threshold / 2) * q
  rw [Measure.real]
  calc
    (μ (Y ⁻¹' B)).toReal ≤ (μ.map X Aᶜ + c).toReal :=
      (ENNReal.toReal_le_toReal (measure_ne_top _ _) hright).mpr hmeasure
    _ = (μ.map X Aᶜ).toReal + c.toReal :=
      ENNReal.toReal_add (measure_ne_top _ _) hc
    _ = (μ {z | q < initializationUniformFixedBlockGaussianChordProfile n r x y z}).toReal +
        2 * Real.exp ((outerWeightVariance r : ℝ) * threshold / 2) * q := by
      rw [hmap, hcReal]

/-- The fixed-pair profile reference tail gives an unconditional high-tail
bound for the actual initialized Gaussian chord. -/
theorem initialization_outerFeatureMatrixFiberGaussianChordHighTail_measureReal_le_reference
    {n r : ℕ} (k : Fin n) (hr : 0 < r) (x y epsilon threshold : ℝ)
    (hepsilon : 0 ≤ epsilon) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (initializationOuterFeatureMatrixFiberGaussianChordHighTailEvent n r x y threshold) ≤
      2 * Real.exp (-epsilon ^ 2 / (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
        boundedIntervalSubgaussianVariance 0 4)) +
      2 * Real.exp ((outerWeightVariance r : ℝ) * threshold / 2) *
        (initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y +
          initializationUniformFixedBlockGaussianChordProfileReferenceTailRadius n r x y
            epsilon) := by
  let D := initializationUniformFixedBlockGaussianChordProfileReferenceTailRadius n r x y epsilon
  let q := initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y + D
  let δ := 2 * Real.exp (-epsilon ^ 2 / (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
    boundedIntervalSubgaussianVariance 0 4))
  have hfactor : initializationUniformFixedBlockGaussianChordProfileFactor n r
      (initializationUniformFixedBlockHiddenChordProfileMean n r x y + epsilon) ≤
      initializationUniformFixedBlockGaussianChordProfileFactor n r
        (initializationUniformFixedBlockHiddenChordProfileMean n r x y - epsilon) := by
    apply initializationUniformFixedBlockGaussianChordProfileFactor_antitone n r
    linarith
  have hD : 0 ≤ D := by
    dsimp only [D, initializationUniformFixedBlockGaussianChordProfileReferenceTailRadius]
    apply add_nonneg
    · exact sub_nonneg.mpr hfactor
    · positivity
  have hq : 0 ≤ q := by
    dsimp only [q]
    exact add_nonneg
      (initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_nonneg n r x y) hD
  have hprofile :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        {z | q < initializationUniformFixedBlockGaussianChordProfile n r x y z} ≤ δ := by
    calc
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        {z | q < initializationUniformFixedBlockGaussianChordProfile n r x y z} ≤
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real
          {z | D < |initializationUniformFixedBlockGaussianChordProfile n r x y z -
            initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y|} := by
          apply measureReal_mono ?_ (measure_ne_top _ _)
          intro z hz
          change q < initializationUniformFixedBlockGaussianChordProfile n r x y z at hz
          change D < |initializationUniformFixedBlockGaussianChordProfile n r x y z -
            initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y|
          have hdiff : D < initializationUniformFixedBlockGaussianChordProfile n r x y z -
              initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y := by
            dsimp only [q] at hz
            linarith
          exact lt_of_lt_of_le hdiff (le_abs_self _)
      _ ≤ δ := by
        simpa only [D, δ] using
          initializationUniformFixedBlockGaussianChordProfile_reference_absTail_measureReal_lt_le
            k x y epsilon hepsilon
  calc
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
        (initializationOuterFeatureMatrixFiberGaussianChordHighTailEvent n r x y threshold) ≤
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real
          {z | q < initializationUniformFixedBlockGaussianChordProfile n r x y z} +
        2 * Real.exp ((outerWeightVariance r : ℝ) * threshold / 2) * q := by
      simpa only [q] using
        initialization_outerFeatureMatrixFiberGaussianChordHighTail_measureReal_le_profile_excess
          n r hr x y threshold q hq
    _ ≤ δ + 2 * Real.exp ((outerWeightVariance r : ℝ) * threshold / 2) * q := by
      gcongr
    _ = 2 * Real.exp (-epsilon ^ 2 / (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
        boundedIntervalSubgaussianVariance 0 4)) +
      2 * Real.exp ((outerWeightVariance r : ℝ) * threshold / 2) *
        (initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y +
          initializationUniformFixedBlockGaussianChordProfileReferenceTailRadius n r x y
            epsilon) := by
      rfl

end

end MMNNTrain
