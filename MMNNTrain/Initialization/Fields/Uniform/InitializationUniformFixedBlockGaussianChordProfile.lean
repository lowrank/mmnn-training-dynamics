import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberGaussianChordConditionalLaw
import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberGaussianChordReferenceRaw
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformFixedBlockHiddenChordProfileHoeffding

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

/-- The scalar Gaussian-chord profile factor is nonnegative. -/
theorem initializationUniformFixedBlockGaussianChordProfileFactor_nonneg
    (n r : ℕ) (s : ℝ) :
    0 ≤ initializationUniformFixedBlockGaussianChordProfileFactor n r s := by
  unfold initializationUniformFixedBlockGaussianChordProfileFactor
  exact div_nonneg (Finset.prod_nonneg fun _ _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _))
    (by norm_num)

/-- The scalar Gaussian-chord profile factor is at most one half. -/
theorem initializationUniformFixedBlockGaussianChordProfileFactor_le_half
    (n r : ℕ) (s : ℝ) :
    initializationUniformFixedBlockGaussianChordProfileFactor n r s ≤ 1 / 2 := by
  unfold initializationUniformFixedBlockGaussianChordProfileFactor
  apply div_le_div_of_nonneg_right
  · apply Finset.prod_le_one
    · intro _ _
      exact inv_nonneg.mpr (Real.sqrt_nonneg _)
    · intro _ _
      apply (inv_le_one₀ (Real.sqrt_pos.2 (by positivity))).mpr
      rw [Real.one_le_sqrt]
      exact le_add_of_nonneg_right (mul_nonneg NNReal.zero_le_coe NNReal.zero_le_coe)
  · norm_num

/-- The raw sine-square profile is measurable under the initialization law. -/
theorem measurable_initializationUniformFixedBlockHiddenChordProfile
    (n r : ℕ) (x y : ℝ) :
    Measurable (initializationUniformFixedBlockHiddenChordProfile n r x y) := by
  unfold initializationUniformFixedBlockHiddenChordProfile
  apply Finset.measurable_sum
  intro j _
  exact measurable_initializationUniformFixedBlockHiddenChordProfileSummand n r x y j

/-- The conditional Gaussian-chord profile is measurable on raw initialization samples. -/
theorem measurable_initializationUniformFixedBlockGaussianChordProfile
    (n r : ℕ) (x y : ℝ) :
    Measurable (initializationUniformFixedBlockGaussianChordProfile n r x y) := by
  unfold initializationUniformFixedBlockGaussianChordProfile
  change Measurable (initializationUniformFixedBlockGaussianChordProfileFactor n r ∘
    initializationUniformFixedBlockHiddenChordProfile n r x y)
  apply Measurable.comp
  · unfold initializationUniformFixedBlockGaussianChordProfileFactor
    fun_prop
  · exact measurable_initializationUniformFixedBlockHiddenChordProfile n r x y

/-- The raw conditional Gaussian-chord profile is nonnegative. -/
theorem initializationUniformFixedBlockGaussianChordProfile_nonneg
    (n r : ℕ) (x y : ℝ) (z : InitializationCoordinate n r → ℝ) :
    0 ≤ initializationUniformFixedBlockGaussianChordProfile n r x y z :=
  initializationUniformFixedBlockGaussianChordProfileFactor_nonneg n r _

/-- The raw conditional Gaussian-chord profile is at most one half. -/
theorem initializationUniformFixedBlockGaussianChordProfile_le_half
    (n r : ℕ) (x y : ℝ) (z : InitializationCoordinate n r → ℝ) :
    initializationUniformFixedBlockGaussianChordProfile n r x y z ≤ 1 / 2 :=
  initializationUniformFixedBlockGaussianChordProfileFactor_le_half n r _

/-- The raw conditional Gaussian-chord profile is integrable under initialization. -/
theorem integrable_initializationUniformFixedBlockGaussianChordProfile
    (n r : ℕ) (x y : ℝ) :
    Integrable (initializationUniformFixedBlockGaussianChordProfile n r x y)
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) := by
  apply Integrable.of_mem_Icc 0 (1 / 2)
    (measurable_initializationUniformFixedBlockGaussianChordProfile n r x y).aemeasurable
  filter_upwards with z
  exact ⟨initializationUniformFixedBlockGaussianChordProfile_nonneg n r x y z,
    initializationUniformFixedBlockGaussianChordProfile_le_half n r x y z⟩

/-- A bounded random variable whose exceptional set is controlled has its
expectation in the corresponding interval widened by the exceptional mass. -/
theorem integral_mem_Icc_of_mem_Icc_compl_measureReal_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → ℝ) (a b C δ : ℝ) (hf : Measurable f) (hC_nonneg : 0 ≤ C)
    (hzero : ∀ z, 0 ≤ f z) (hle_C : ∀ z, f z ≤ C) (ha_C : a ≤ C) (hb_nonneg : 0 ≤ b)
    (hbad : μ.real {z | f z ∉ Set.Icc a b} ≤ δ) :
    ∫ z, f z ∂μ ∈ Set.Icc (a - C * δ) (b + C * δ) := by
  let bad : Set Ω := {z | f z ∉ Set.Icc a b}
  have hbad_meas : MeasurableSet bad := by
    change MeasurableSet ((f ⁻¹' Set.Icc a b)ᶜ)
    exact (measurableSet_Icc.preimage hf).compl
  change μ.real bad ≤ δ at hbad
  let g : Ω → ℝ := bad.indicator fun _ ↦ C
  have hg_int : Integrable g μ := by
    dsimp only [g]
    rw [integrable_indicator_iff hbad_meas]
    exact integrableOn_const
  have hf_int : Integrable f μ := by
    apply Integrable.of_mem_Icc 0 C hf.aemeasurable
    filter_upwards with z
    exact ⟨hzero z, hle_C z⟩
  have hlower : ∀ z, a - g z ≤ f z := by
    intro z
    by_cases hz : z ∈ bad
    · have ha : a - C ≤ 0 := sub_nonpos.mpr ha_C
      simpa [g, hz] using ha.trans (hzero z)
    · have hgood : f z ∈ Set.Icc a b := by simpa [bad] using hz
      simpa [g, hz] using hgood.1
  have hupper : ∀ z, f z ≤ b + g z := by
    intro z
    by_cases hz : z ∈ bad
    · have hC : C ≤ b + C := by linarith
      simpa [g, hz] using (hle_C z).trans hC
    · have hgood : f z ∈ Set.Icc a b := by simpa [bad] using hz
      simpa [g, hz] using hgood.2
  have hleft_int : Integrable (fun z ↦ a - g z) μ :=
    (integrable_const (μ := μ) a).sub hg_int
  have hright_int : Integrable (fun z ↦ b + g z) μ :=
    (integrable_const (μ := μ) b).add hg_int
  have hmono_lower : (∫ z, a - g z ∂μ) ≤ ∫ z, f z ∂μ :=
    integral_mono_ae hleft_int hf_int (Filter.Eventually.of_forall hlower)
  have hmono_upper : (∫ z, f z ∂μ) ≤ ∫ z, b + g z ∂μ :=
    integral_mono_ae hf_int hright_int (Filter.Eventually.of_forall hupper)
  have hg : (∫ z, g z ∂μ) = μ.real bad * C := by
    dsimp only [g]
    rw [integral_indicator_const C hbad_meas]
    simp only [smul_eq_mul]
  have hleft : (∫ z, a - g z ∂μ) = a - μ.real bad * C := by
    rw [integral_sub (integrable_const (μ := μ) a) hg_int, hg]
    simp
  have hright : (∫ z, b + g z ∂μ) = b + μ.real bad * C := by
    rw [integral_add (integrable_const (μ := μ) b) hg_int, hg]
    simp
  have hmass : C * μ.real bad ≤ C * δ := mul_le_mul_of_nonneg_left hbad hC_nonneg
  constructor
  · calc
      a - C * δ ≤ a - μ.real bad * C := by nlinarith
      _ = ∫ z, a - g z ∂μ := by rw [hleft]
      _ ≤ ∫ z, f z ∂μ := hmono_lower
  · calc
      ∫ z, f z ∂μ ≤ ∫ z, b + g z ∂μ := hmono_upper
      _ = b + μ.real bad * C := hright
      _ ≤ b + C * δ := by nlinarith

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

/-- A profile interval with exceptional mass `delta` centers the deterministic
Gaussian-chord reference after widening each endpoint by `delta / 2`. -/
theorem initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_mem_Icc_of_profile_compl
    {n r : ℕ} (k : Fin n) (x y a b delta : ℝ) (ha : a ≤ 1 / 2) (hb : 0 ≤ b)
    (hbad : (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      {z | initializationUniformFixedBlockGaussianChordProfile n r x y z ∉ Set.Icc a b} ≤ delta) :
    initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y ∈
      Set.Icc (a - (1 / 2) * delta) (b + (1 / 2) * delta) := by
  rw [initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_eq_integral_profile k x y]
  exact integral_mem_Icc_of_mem_Icc_compl_measureReal_le
    (initializationProbabilitySpace n r)
    (initializationUniformFixedBlockGaussianChordProfile n r x y)
    a b (1 / 2) delta (measurable_initializationUniformFixedBlockGaussianChordProfile n r x y)
    (by norm_num) (initializationUniformFixedBlockGaussianChordProfile_nonneg n r x y)
    (initializationUniformFixedBlockGaussianChordProfile_le_half n r x y) ha hb hbad

/-- The fixed-pair profile Hoeffding event gives a fully deterministic interval
for the Gaussian-chord reference, widened only by half its failure charge. -/
theorem initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_mem_Icc_profileHoeffding
    {n r : ℕ} (k : Fin n) (x y epsilon : ℝ) (hepsilon : 0 ≤ epsilon) :
    initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y ∈
      Set.Icc
        (initializationUniformFixedBlockGaussianChordProfileFactor n r
          (initializationUniformFixedBlockHiddenChordProfileMean n r x y + epsilon) -
          (1 / 2) * (2 * Real.exp (-epsilon ^ 2 / (2 * ∑ _j ∈
            (Finset.univ : Finset (Fin n)), boundedIntervalSubgaussianVariance 0 4))))
        (initializationUniformFixedBlockGaussianChordProfileFactor n r
          (initializationUniformFixedBlockHiddenChordProfileMean n r x y - epsilon) +
          (1 / 2) * (2 * Real.exp (-epsilon ^ 2 / (2 * ∑ _j ∈
            (Finset.univ : Finset (Fin n)), boundedIntervalSubgaussianVariance 0 4)))) := by
  apply initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_mem_Icc_of_profile_compl
    k x y
  · exact initializationUniformFixedBlockGaussianChordProfileFactor_le_half n r _
  · exact initializationUniformFixedBlockGaussianChordProfileFactor_nonneg n r _
  · exact initializationUniformFixedBlockGaussianChordProfile_interval_compl_measureReal_le
      n r x y epsilon hepsilon

/-- The explicit one-pair radius resulting from profile concentration and
centering at the deterministic Gaussian-chord reference. -/
def initializationUniformFixedBlockGaussianChordProfileReferenceTailRadius
    (n r : ℕ) (x y epsilon : ℝ) : ℝ :=
  initializationUniformFixedBlockGaussianChordProfileFactor n r
      (initializationUniformFixedBlockHiddenChordProfileMean n r x y - epsilon) -
    initializationUniformFixedBlockGaussianChordProfileFactor n r
      (initializationUniformFixedBlockHiddenChordProfileMean n r x y + epsilon) +
    (1 / 2) * (2 * Real.exp (-epsilon ^ 2 / (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
      boundedIntervalSubgaussianVariance 0 4)))

/-- The conditional Gaussian-chord profile has a fixed-pair tail around the
deterministic reference.  The radius is its profile interval width plus half
the already compiled Hoeffding failure charge. -/
theorem initializationUniformFixedBlockGaussianChordProfile_reference_absTail_measureReal_lt_le
    {n r : ℕ} (k : Fin n) (x y epsilon : ℝ) (hepsilon : 0 ≤ epsilon) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      {z | initializationUniformFixedBlockGaussianChordProfileReferenceTailRadius n r x y epsilon <
        |initializationUniformFixedBlockGaussianChordProfile n r x y z -
          initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y|} ≤
      2 * Real.exp (-epsilon ^ 2 / (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
        boundedIntervalSubgaussianVariance 0 4)) := by
  let L := initializationUniformFixedBlockGaussianChordProfileFactor n r
    (initializationUniformFixedBlockHiddenChordProfileMean n r x y + epsilon)
  let U := initializationUniformFixedBlockGaussianChordProfileFactor n r
    (initializationUniformFixedBlockHiddenChordProfileMean n r x y - epsilon)
  let c := 2 * Real.exp (-epsilon ^ 2 / (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
    boundedIntervalSubgaussianVariance 0 4))
  let D := U - L + (1 / 2) * c
  have hbad : (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      {z | initializationUniformFixedBlockGaussianChordProfile n r x y z ∉ Set.Icc L U} ≤ c := by
    simpa only [L, U, c] using
      initializationUniformFixedBlockGaussianChordProfile_interval_compl_measureReal_le
        n r x y epsilon hepsilon
  have href : initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y ∈
      Set.Icc (L - (1 / 2) * c) (U + (1 / 2) * c) := by
    simpa only [L, U, c] using
      initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_mem_Icc_profileHoeffding
        k x y epsilon hepsilon
  change (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      {z | D < |initializationUniformFixedBlockGaussianChordProfile n r x y z -
        initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y|} ≤ c
  apply (measureReal_mono ?_).trans hbad
  intro z hz
  simp only [Set.mem_ofPred_eq] at hz ⊢
  by_contra hgood
  have hprofile : initializationUniformFixedBlockGaussianChordProfile n r x y z ∈ Set.Icc L U := by
    simpa using hgood
  have hlower : -D ≤ initializationUniformFixedBlockGaussianChordProfile n r x y z -
      initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y := by
    dsimp only [D]
    linarith [hprofile.1, href.2]
  have hupper : initializationUniformFixedBlockGaussianChordProfile n r x y z -
      initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y ≤ D := by
    dsimp only [D]
    linarith [hprofile.2, href.1]
  exact (not_lt_of_ge (abs_le.mpr ⟨hlower, hupper⟩)) hz

end

end MMNNTrain
