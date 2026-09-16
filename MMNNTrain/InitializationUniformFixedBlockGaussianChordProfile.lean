import MMNNTrain.InitializationOuterFeatureMatrixFiberGaussianChordConditionalLaw
import MMNNTrain.InitializationOuterFeatureMatrixFiberGaussianChordReferenceRaw
import MMNNTrain.InitializationUniformFixedBlockHiddenChordProfileHoeffding

/-!
The uniform-block Gaussian chord mean as a monotone scalar function of its
empirical sine-square profile.  This transfers the exact profile Hoeffding
tail to a conditional-mean interval without a derivative estimate.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- The conditional Gaussian-chord mean factor for a nonnegative quadratic
profile value.  The `toNNReal` also gives a harmless total extension to all
real scalar inputs, useful for deterministic interval endpoints. -/
def initializationUniformFixedBlockGaussianChordProfileFactor
    (n r : ℕ) (s : ℝ) : ℝ :=
  (∏ _ : Fin r, (Real.sqrt (1 + (outerWeightVariance r : ℝ) *
    (Real.toNNReal ((trainableVariance n : ℝ) * s) : ℝ)))⁻¹) / 2

/-- The conditional Gaussian-chord population mean, viewed on a raw
initialization sample through its uniform-block sine-square profile. -/
def initializationUniformFixedBlockGaussianChordProfile
    (n r : ℕ) (x y : ℝ) (z : InitializationCoordinate n r → ℝ) : ℝ :=
  initializationUniformFixedBlockGaussianChordProfileFactor n r
    (initializationUniformFixedBlockHiddenChordProfile n r x y z)

/-- Enlarging the sine-square profile can only decrease the conditional
Gaussian-chord mean factor. -/
theorem initializationUniformFixedBlockGaussianChordProfileFactor_antitone
    (n r : ℕ) : Antitone (initializationUniformFixedBlockGaussianChordProfileFactor n r) := by
  intro s t hst
  unfold initializationUniformFixedBlockGaussianChordProfileFactor
  apply div_le_div_of_nonneg_right
  · apply Finset.prod_le_prod
    · intro i hi
      exact inv_nonneg.mpr (Real.sqrt_nonneg _)
    · intro i hi
      have hscaled : (trainableVariance n : ℝ) * s ≤ (trainableVariance n : ℝ) * t :=
        mul_le_mul_of_nonneg_left hst NNReal.zero_le_coe
      have htoNN : Real.toNNReal ((trainableVariance n : ℝ) * s) ≤
          Real.toNNReal ((trainableVariance n : ℝ) * t) := Real.toNNReal_mono hscaled
      have hto : (Real.toNNReal ((trainableVariance n : ℝ) * s) : ℝ) ≤
          (Real.toNNReal ((trainableVariance n : ℝ) * t) : ℝ) := by
        exact_mod_cast htoNN
      have hbase : 1 + (outerWeightVariance r : ℝ) *
          (Real.toNNReal ((trainableVariance n : ℝ) * s) : ℝ) ≤
          1 + (outerWeightVariance r : ℝ) *
            (Real.toNNReal ((trainableVariance n : ℝ) * t) : ℝ) := by
        gcongr
      apply (inv_le_inv₀ (Real.sqrt_pos.2 (by positivity))
        (Real.sqrt_pos.2 (by positivity))).mpr
      exact Real.sqrt_le_sqrt hbase
  · norm_num

/-- The raw scalar Gaussian profile is exactly the conditional mean of the
actual fixed-fiber Gaussian chord given the uniform fixed block. -/
theorem initializationUniformFixedBlockGaussianChordProfile_eq_conditionalMean
    (n r : ℕ) (x y : ℝ) (z : InitializationCoordinate n r → ℝ) :
    initializationUniformFixedBlockGaussianChordProfile n r x y z =
      ∫ t, t ∂uniformFixedBlockGaussianChordConditionalKernel n r x y
        (initializationUniformFixedBlock n r z) := by
  rw [uniformFixedBlockGaussianChordConditionalKernel_integral_id]
  rfl

/-- The conditional Gaussian-chord mean lies in the monotone profile interval
outside only the two-sided Hoeffding failure event of its sine-square profile. -/
theorem initializationUniformFixedBlockGaussianChordProfile_interval_compl_measureReal_le
    (n r : ℕ) (x y epsilon : ℝ) (hepsilon : 0 ≤ epsilon) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      {z | initializationUniformFixedBlockGaussianChordProfile n r x y z ∉
        Set.Icc
          (initializationUniformFixedBlockGaussianChordProfileFactor n r
            (initializationUniformFixedBlockHiddenChordProfileMean n r x y + epsilon))
          (initializationUniformFixedBlockGaussianChordProfileFactor n r
            (initializationUniformFixedBlockHiddenChordProfileMean n r x y - epsilon))} ≤
      2 * Real.exp (-epsilon ^ 2 / (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
        boundedIntervalSubgaussianVariance 0 4)) := by
  have htail := initializationUniformFixedBlockHiddenChordProfile_absTail_measureReal_le
    n r x y epsilon hepsilon
  apply (measureReal_mono ?_).trans htail
  intro z hz
  simp only [Set.mem_ofPred_eq] at hz ⊢
  by_contra hfar
  have hnear : |initializationUniformFixedBlockHiddenChordProfile n r x y z -
      initializationUniformFixedBlockHiddenChordProfileMean n r x y| < epsilon :=
    lt_of_not_ge hfar
  have hnear' := (abs_lt.mp hnear)
  have hlower : initializationUniformFixedBlockHiddenChordProfileMean n r x y - epsilon ≤
      initializationUniformFixedBlockHiddenChordProfile n r x y z := by
    linarith [hnear'.1]
  have hupper : initializationUniformFixedBlockHiddenChordProfile n r x y z ≤
      initializationUniformFixedBlockHiddenChordProfileMean n r x y + epsilon := by
    linarith [hnear'.2]
  apply hz
  change initializationUniformFixedBlockGaussianChordProfileFactor n r
      (initializationUniformFixedBlockHiddenChordProfile n r x y z) ∈ Set.Icc _ _
  constructor
  · exact initializationUniformFixedBlockGaussianChordProfileFactor_antitone n r hupper
  · exact initializationUniformFixedBlockGaussianChordProfileFactor_antitone n r hlower

/-- The same profile interval is a high-probability interval for the literal
conditional mean of the actual Gaussian chord. -/
theorem initialization_uniformFixedBlockGaussianChordConditionalMean_interval_compl_measureReal_le
    (n r : ℕ) (x y epsilon : ℝ) (hepsilon : 0 ≤ epsilon) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      {z | (∫ t, t ∂uniformFixedBlockGaussianChordConditionalKernel n r x y
        (initializationUniformFixedBlock n r z)) ∉
        Set.Icc
          (initializationUniformFixedBlockGaussianChordProfileFactor n r
            (initializationUniformFixedBlockHiddenChordProfileMean n r x y + epsilon))
          (initializationUniformFixedBlockGaussianChordProfileFactor n r
            (initializationUniformFixedBlockHiddenChordProfileMean n r x y - epsilon))} ≤
      2 * Real.exp (-epsilon ^ 2 / (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
        boundedIntervalSubgaussianVariance 0 4)) := by
  rw [show {z | (∫ t, t ∂uniformFixedBlockGaussianChordConditionalKernel n r x y
      (initializationUniformFixedBlock n r z)) ∉ Set.Icc
        (initializationUniformFixedBlockGaussianChordProfileFactor n r
          (initializationUniformFixedBlockHiddenChordProfileMean n r x y + epsilon))
        (initializationUniformFixedBlockGaussianChordProfileFactor n r
          (initializationUniformFixedBlockHiddenChordProfileMean n r x y - epsilon))} =
      {z | initializationUniformFixedBlockGaussianChordProfile n r x y z ∉ Set.Icc
        (initializationUniformFixedBlockGaussianChordProfileFactor n r
          (initializationUniformFixedBlockHiddenChordProfileMean n r x y + epsilon))
        (initializationUniformFixedBlockGaussianChordProfileFactor n r
          (initializationUniformFixedBlockHiddenChordProfileMean n r x y - epsilon))} by
    ext z
    change (∫ t, t ∂uniformFixedBlockGaussianChordConditionalKernel n r x y
      (initializationUniformFixedBlock n r z)) ∉ Set.Icc _ _ ↔
      initializationUniformFixedBlockGaussianChordProfile n r x y z ∉ Set.Icc _ _
    rw [← initializationUniformFixedBlockGaussianChordProfile_eq_conditionalMean]]
  exact initializationUniformFixedBlockGaussianChordProfile_interval_compl_measureReal_le
    n r x y epsilon hepsilon

/-- The deterministic Gaussian-chord reference is exactly the expectation of
the conditional uniform-block Gaussian profile. -/
theorem initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_eq_integral_profile
    {n r : ℕ} (k : Fin n) (x y : ℝ) :
    initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y =
      ∫ z, initializationUniformFixedBlockGaussianChordProfile n r x y z
        ∂(initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let U := initializationUniformFixedBlock n r
  let p : UniformFixedBlock n → ℝ := fun u =>
    (∏ _ : Fin r, (Real.sqrt (1 + (outerWeightVariance r : ℝ) *
      (Real.toNNReal ((trainableVariance n : ℝ) * ∑ j,
        (Real.sin (u.1 j * x + u.2.1 j) -
          Real.sin (u.1 j * y + u.2.1 j)) ^ 2) : ℝ)))⁻¹) / 2
  have hU : Measurable U := measurable_initializationUniformFixedBlock n r
  have hp : Measurable p := by
    dsimp only [p]
    fun_prop
  calc
    initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y =
        ∫ z, outerFeature (decodeInitialization z).1 (decodeInitialization z).2 k x *
          outerFeature (decodeInitialization z).1 (decodeInitialization z).2 k y ∂μ := by
            simpa only [μ] using
              initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_eq_rawCovariance
                k x y
    _ = ∫ u, p u ∂Measure.map U μ := by
      simpa only [μ, U, p, uniformFixedBlockHiddenChordCoefficient] using
        initialization_outerFeature_sameRow_population_covariance_fixedBlock_quadraticProfile
          k x y
    _ = ∫ z, p (U z) ∂μ := by
      rw [integral_map hU.aemeasurable hp.aestronglyMeasurable]
    _ = ∫ z, initializationUniformFixedBlockGaussianChordProfile n r x y z ∂μ := by
      apply integral_congr_ae
      filter_upwards with z
      rfl

end

end MMNNTrain
