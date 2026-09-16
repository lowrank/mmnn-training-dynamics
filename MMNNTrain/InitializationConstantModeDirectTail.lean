import MMNNTrain.InitializationConstantModeCovariance
import MMNNTrain.InitializationOuterFeatureMatrixFiberGaussianChordLowTailMesh
import MMNNTrain.InitializationOuterFeatureMatrixFiberFiveInitializedEntrywiseTail

/-!
An economical scalar lower tail for the constant output direction.  It uses
only the zeroth five-test coordinate, rather than a five-by-five determinant.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

private theorem ae_mem_unitInterval_normalizedIntervalMeasure_constantDirect :
    ∀ᵐ x ∂normalizedIntervalMeasure, x ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [normalizedIntervalMeasure]
  exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) (1 / 2 : ENNReal)

/-- Avoiding the compactified Gaussian-chord lower tail gives a scalar lower
bound for the fixed-fiber mean of the constant five-test coordinate. -/
theorem initializationOuterFeatureMatrixFiberFiveMean_zero_zero_lower_of_not_mem_lowTail
    {n r N : ℕ} (hn : n ≠ 0) (z : InitializationCoordinate n r → ℝ)
    (threshold tau : ℝ)
    (hgood : z ∉ initializationOuterFeatureMatrixFiberGaussianChordCompactifiedLowTailEvent
      n r N threshold tau) :
    (n : ℝ) *
        (uniformFixedBlockGaussianChordHighTailLevel r threshold -
          initializationOuterFeatureMatrixFiberGaussianChordMeshExcess n r N tau) ≤
      initializationOuterFeatureMatrixFiberFiveMeanMatrix z 0 0 := by
  let _ : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
    rw [normalizedIntervalMeasure_univ]
    norm_num⟩
  let level : ℝ := uniformFixedBlockGaussianChordHighTailLevel r threshold -
    initializationOuterFeatureMatrixFiberGaussianChordMeshExcess n r N tau
  let K : ℝ × ℝ → ℝ := fun p ↦ outerFeatureMatrixFiberGaussianChordKernel
    (outerFeatureMatrixEnvironmentTuple n r z) p.1 p.2
  have hpoint (x y : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1)
      (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
      level ≤ K (x, y) := by
    apply le_of_not_gt
    intro hlt
    apply hgood
    exact ⟨x, hx, y, hy, hlt⟩
  have hK : Integrable K (normalizedIntervalMeasure.prod normalizedIntervalMeasure) := by
    simpa only [K, trigonometricFiveTest_zero, mul_one] using
      integrable_outerFeatureMatrixFiberGaussianChordKernel_weighted
        (outerFeatureMatrixEnvironmentTuple n r z) (0 : Fin 5) 0
  have hinner (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
      level ≤ ∫ y, K (x, y) ∂normalizedIntervalMeasure := by
    have hKx : Integrable (fun y ↦ K (x, y)) normalizedIntervalMeasure := by
      apply Integrable.of_mem_Icc 0 (1 / 2)
      · exact ((measurable_outerFeatureMatrixFiberGaussianChordKernel_source
          (outerFeatureMatrixEnvironmentTuple n r z)).comp
            (measurable_const.prodMk measurable_id)).aemeasurable
      · filter_upwards with y
        exact ⟨outerFeatureMatrixFiberGaussianChordKernel_nonneg
          (outerFeatureMatrixEnvironmentTuple n r z) x y,
          outerFeatureMatrixFiberGaussianChordKernel_le_half
            (outerFeatureMatrixEnvironmentTuple n r z) x y⟩
    calc
      level = ∫ _y : ℝ, level ∂normalizedIntervalMeasure := by
        rw [integral_const]
        change level = (normalizedIntervalMeasure Set.univ).toReal • level
        rw [normalizedIntervalMeasure_univ]
        norm_num
      _ ≤ ∫ y, K (x, y) ∂normalizedIntervalMeasure :=
        integral_mono_ae (integrable_const level) hKx (by
          filter_upwards [ae_mem_unitInterval_normalizedIntervalMeasure_constantDirect] with y hy
          exact hpoint x y hx hy)
  have hdouble :
      level ≤ ∫ x, ∫ y, K (x, y) ∂normalizedIntervalMeasure
        ∂normalizedIntervalMeasure := by
    calc
      level = ∫ _x : ℝ, level ∂normalizedIntervalMeasure := by
        rw [integral_const]
        change level = (normalizedIntervalMeasure Set.univ).toReal • level
        rw [normalizedIntervalMeasure_univ]
        norm_num
      _ ≤ ∫ x, ∫ y, K (x, y) ∂normalizedIntervalMeasure
          ∂normalizedIntervalMeasure :=
        integral_mono_ae (integrable_const level) hK.integral_prod_left (by
          filter_upwards [ae_mem_unitInterval_normalizedIntervalMeasure_constantDirect] with x hx
          exact hinner x hx)
  change (n : ℝ) * level ≤ outerFeatureMatrixFiberTrigonometricFiveNormalizedRowMean
    (outerFeatureMatrixEnvironmentTuple n r z) 0 0
  rw [outerFeatureMatrixFiberTrigonometricFiveNormalizedRowMean_eq_gaussianChordKernel_integral
    hn (outerFeatureMatrixEnvironmentTuple n r z) 0 0]
  simpa only [K, trigonometricFiveTest_zero, mul_one] using
    mul_le_mul_of_nonneg_left hdouble (Nat.cast_nonneg n)

/-- A lower bound for the constant-coordinate fiber mean and one centered
entry deviation lower bound give a literal constant covariance lower bound. -/
theorem constantCovariance_lower_of_fiveMean_zero_zero_lower
    {n r : ℕ} (hn : n ≠ 0) (z : InitializationCoordinate n r → ℝ)
    {level epsilon : ℝ}
    (hmean : (n : ℝ) * level ≤ initializationOuterFeatureMatrixFiberFiveMeanMatrix z 0 0)
    (hcentered :
      -epsilon ≤ initializationOuterFeatureMatrixFiberFiveCenteredDeviationMatrix z 0 0) :
    (n : ℝ) * inner ℝ (normalizedOutputFeatureCovariance (decodeInitialization z).1
      (decodeInitialization z).2 RealTrigPolynomial.oneL2) RealTrigPolynomial.oneL2 ≥
      (n : ℝ) * level - epsilon := by
  have hentry :=
    initializationOuterFeatureMatrixFiberFiveNormalizedRowGram_zero_zero_eq_constantCovariance hn z
  have hdeviation := initializationOuterFeatureMatrixFiberFiveNormalizedRowGram_sub_mean_eq_centered
    z (0 : Fin 5) 0
  rw [← hentry]
  linarith

/-- The low Gaussian-chord event and the single centered zeroth-coordinate
lower deviation cover the constant covariance lower-tail event. -/
theorem constantCovarianceLowerTailEvent_subset_lowTail_union_centered
    {n r N : ℕ} (hn : n ≠ 0) (threshold tau epsilon : ℝ) :
    {z | (n : ℝ) * inner ℝ (normalizedOutputFeatureCovariance (decodeInitialization z).1
        (decodeInitialization z).2 RealTrigPolynomial.oneL2) RealTrigPolynomial.oneL2 <
          (n : ℝ) *
            (uniformFixedBlockGaussianChordHighTailLevel r threshold -
              initializationOuterFeatureMatrixFiberGaussianChordMeshExcess n r N tau) - epsilon} ⊆
      initializationOuterFeatureMatrixFiberGaussianChordCompactifiedLowTailEvent
          n r N threshold tau ∪
        {z | outerFeatureMatrixFiberTrigonometricFiveNormalizedRowCenteredDeviation
          (outerFeatureMatrixEnvironmentTuple n r z) (initializationOuterFeatureMatrix n r z) 0 0 ≤
            -epsilon} := by
  intro z hz
  by_cases htail : z ∈ initializationOuterFeatureMatrixFiberGaussianChordCompactifiedLowTailEvent
      n r N threshold tau
  · exact Or.inl htail
  · right
    change outerFeatureMatrixFiberTrigonometricFiveNormalizedRowCenteredDeviation
        (outerFeatureMatrixEnvironmentTuple n r z) (initializationOuterFeatureMatrix n r z) 0 0 ≤
      -epsilon
    apply le_of_not_gt
    intro hcentered
    apply not_lt_of_ge
      (constantCovariance_lower_of_fiveMean_zero_zero_lower hn z
        (initializationOuterFeatureMatrixFiberFiveMean_zero_zero_lower_of_not_mem_lowTail
          hn z threshold tau htail)
        hcentered.le)
    exact hz

/-- The constant covariance lower tail has one compactified Gaussian-chord
charge and one scalar centered Hoeffding charge, without a five-by-five union. -/
theorem measureReal_constantCovarianceLowerTail_le
    {n r N : ℕ} (hn : n ≠ 0) (hr : 0 < r) (hN : 0 < N)
    (threshold tau epsilon : ℝ) (htau : 0 ≤ tau) (hepsilon : 0 ≤ epsilon) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      {z | (n : ℝ) * inner ℝ (normalizedOutputFeatureCovariance (decodeInitialization z).1
        (decodeInitialization z).2 RealTrigPolynomial.oneL2) RealTrigPolynomial.oneL2 <
          (n : ℝ) *
            (uniformFixedBlockGaussianChordHighTailLevel r threshold -
              initializationOuterFeatureMatrixFiberGaussianChordMeshExcess n r N tau) - epsilon} ≤
      (∑ _x ∈ compactifiedChordSourceGrid N, ∑ _y : compactifiedChordSourceGrid N,
        Real.exp (-threshold / 4) *
          ∏ _ : Fin r, (Real.sqrt (1 / 3 : ℝ))⁻¹ +
        2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2))) +
        Real.exp (-epsilon ^ 2 /
          (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1)) := by
  have hlow := initialization_outerFeatureMatrixFiberGaussianChordCompactifiedLowTail_measureReal_le
    hn hr hN threshold tau htau
  have hcentered :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        {z | outerFeatureMatrixFiberTrigonometricFiveNormalizedRowCenteredDeviation
          (outerFeatureMatrixEnvironmentTuple n r z) (initializationOuterFeatureMatrix n r z) 0 0 ≤
            -epsilon} ≤
        Real.exp (-epsilon ^ 2 /
          (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1)) := by
    change ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | outerFeatureMatrixFiberTrigonometricFiveNormalizedRowCenteredDeviation
        (outerFeatureMatrixEnvironmentTuple n r z) (initializationOuterFeatureMatrix n r z) 0 0 ≤
          -epsilon}).toReal ≤ _
    calc
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          {z | outerFeatureMatrixFiberTrigonometricFiveNormalizedRowCenteredDeviation
            (outerFeatureMatrixEnvironmentTuple n r z)
              (initializationOuterFeatureMatrix n r z) 0 0 ≤
              -epsilon}).toReal ≤
          (ENNReal.ofReal (Real.exp (-epsilon ^ 2 /
            (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1)))).toReal :=
        (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr
          (initializationOuterFeatureMatrixFiberFiveCenteredDeviation_measure_Iic_neg_le
            hn (0 : Fin 5) 0 hepsilon)
      _ = _ := ENNReal.toReal_ofReal (Real.exp_pos _).le
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        {z | (n : ℝ) * inner ℝ (normalizedOutputFeatureCovariance (decodeInitialization z).1
          (decodeInitialization z).2 RealTrigPolynomial.oneL2) RealTrigPolynomial.oneL2 <
            (n : ℝ) *
              (uniformFixedBlockGaussianChordHighTailLevel r threshold -
                initializationOuterFeatureMatrixFiberGaussianChordMeshExcess n r N tau) - epsilon} ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          (initializationOuterFeatureMatrixFiberGaussianChordCompactifiedLowTailEvent
            n r N threshold tau ∪
            {z | outerFeatureMatrixFiberTrigonometricFiveNormalizedRowCenteredDeviation
              (outerFeatureMatrixEnvironmentTuple n r z) (initializationOuterFeatureMatrix n r z)
                0 0 ≤ -epsilon}) :=
      measureReal_mono
        (constantCovarianceLowerTailEvent_subset_lowTail_union_centered
          hn threshold tau epsilon)
        (measure_ne_top _ _)
    _ ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          (initializationOuterFeatureMatrixFiberGaussianChordCompactifiedLowTailEvent
            n r N threshold tau) +
          (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
            {z | outerFeatureMatrixFiberTrigonometricFiveNormalizedRowCenteredDeviation
              (outerFeatureMatrixEnvironmentTuple n r z) (initializationOuterFeatureMatrix n r z)
                0 0 ≤ -epsilon} :=
      measureReal_union_le _ _
    _ ≤ _ := add_le_add hlow hcentered

end

end MMNNTrain
