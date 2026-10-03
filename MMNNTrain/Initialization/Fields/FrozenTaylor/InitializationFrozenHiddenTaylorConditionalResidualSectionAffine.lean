import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorConditionalCovarianceEnergyBridge
import MMNNTrain.Initialization.Fields.Residual.InitializationResidualL2FiniteTestGaussian

/-!
The affine dependence of a frozen residual section on standardized output
amplitudes.  This foundational layer deliberately excludes finite-test
Gaussian small-ball arguments.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- A frozen sine row multiplied by one fixed test section. -/
def frozenHiddenTaylorConditionalSineSection (n r M : ℕ) (e : NonAmplitudeEnvironment n r)
    (v : ℝ → ℝ) (k : Fin n) : ℝ → ℝ :=
  fun x ↦ outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature n r M
    (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
    (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) k x * v x

/-- A continuous section makes each frozen sine row times that section continuous. -/
theorem continuous_frozenHiddenTaylorConditionalSineSection
    (n r M : ℕ) (e : NonAmplitudeEnvironment n r) {v : ℝ → ℝ} (hv : Continuous v) (k : Fin n) :
    Continuous (frozenHiddenTaylorConditionalSineSection n r M e v k) := by
  unfold frozenHiddenTaylorConditionalSineSection
  exact (continuous_outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature n r M
    (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
    (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) k).mul hv

/-- Every frozen sine section has a normalized-source `L²` representative. -/
theorem frozenHiddenTaylorConditionalSineSection_memLpTwo
    (n r M : ℕ) (e : NonAmplitudeEnvironment n r) {v : ℝ → ℝ} (hv : Continuous v) (k : Fin n) :
    MemLp (frozenHiddenTaylorConditionalSineSection n r M e v k) 2 normalizedIntervalMeasure := by
  have hcontinuous : Continuous (frozenHiddenTaylorConditionalSineSection n r M e v k) :=
    continuous_frozenHiddenTaylorConditionalSineSection n r M e hv k
  rw [memLp_two_iff_integrable_sq hcontinuous.aestronglyMeasurable]
  rw [normalizedIntervalMeasure]
  exact (hcontinuous.pow 2).integrableOn_Icc.smul_measure (by norm_num)

/-- The normalized `L²` realization of a frozen sine section. -/
def frozenHiddenTaylorConditionalSineSectionL2 (n r M : ℕ) (e : NonAmplitudeEnvironment n r)
    (v : ℝ → ℝ) (hv : Continuous v) (k : Fin n) : Lp ℝ 2 normalizedIntervalMeasure :=
  (frozenHiddenTaylorConditionalSineSection_memLpTwo n r M e hv k).toLp
    (frozenHiddenTaylorConditionalSineSection n r M e v k)

/-- A bounded section keeps every normalized frozen sine section within the
same `L²` envelope. -/
theorem frozenHiddenTaylorConditionalSineSectionL2_norm_le_of_bound
    (n r M : ℕ) (e : NonAmplitudeEnvironment n r) (v : ℝ → ℝ) (hv : Continuous v)
    {sectionCap : ℝ} (hsectionCap : 0 ≤ sectionCap)
    (hsection : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |v x| ≤ sectionCap) (k : Fin n) :
    ‖frozenHiddenTaylorConditionalSineSectionL2 n r M e v hv k‖ ≤ sectionCap := by
  let hmem := frozenHiddenTaylorConditionalSineSection_memLpTwo n r M e hv k
  let _ : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
    rw [normalizedIntervalMeasure_univ]
    norm_num⟩
  have hIcc : ∀ᵐ x ∂normalizedIntervalMeasure, x ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [normalizedIntervalMeasure]
    exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) (1 / 2 : ENNReal)
  change ‖hmem.toLp (frozenHiddenTaylorConditionalSineSection n r M e v k)‖ ≤ sectionCap
  refine (Lp.norm_le_of_ae_bound (f := hmem.toLp
    (frozenHiddenTaylorConditionalSineSection n r M e v k)) hsectionCap ?_).trans_eq ?_
  · filter_upwards [hmem.coeFn_toLp, hIcc] with x hLp hx
    rw [hLp, Real.norm_eq_abs]
    unfold frozenHiddenTaylorConditionalSineSection
    rw [abs_mul]
    have hsine : |outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature n r M
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
        (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) k x| ≤ 1 := by
      unfold outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature
      exact Real.abs_sin_le_one _
    calc
      |outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature n r M
          (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
          (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) k x| *
          |v x| ≤ 1 * |v x| :=
        mul_le_mul_of_nonneg_right hsine (abs_nonneg _)
      _ ≤ 1 * sectionCap :=
        mul_le_mul_of_nonneg_left (hsection x hx) (by norm_num)
      _ = sectionCap := by ring
  · have hmass : measureUnivNNReal normalizedIntervalMeasure = 1 := by
      change (normalizedIntervalMeasure Set.univ).toNNReal = 1
      rw [normalizedIntervalMeasure_univ]
      norm_num
    simp [hmass]

/-- The `L²` sine-section representative has its defining pointwise value a.e. -/
theorem frozenHiddenTaylorConditionalSineSectionL2_coeFn_ae
    (n r M : ℕ) (e : NonAmplitudeEnvironment n r) (v : ℝ → ℝ) (hv : Continuous v) (k : Fin n) :
    frozenHiddenTaylorConditionalSineSectionL2 n r M e v hv k =ᵐ[normalizedIntervalMeasure]
      frozenHiddenTaylorConditionalSineSection n r M e v k :=
  (frozenHiddenTaylorConditionalSineSection_memLpTwo n r M e hv k).coeFn_toLp

/-- The deterministic linear part of a frozen residual section in Euclidean standardized
amplitude coordinates. -/
noncomputable def frozenHiddenTaylorConditionalResidualSectionAmplitudeLinearMap
    (n r M : ℕ) (e : NonAmplitudeEnvironment n r) (v : ℝ → ℝ) (hv : Continuous v) :
    InitialAmplitudeEuclideanSpace n →L[ℝ] Lp ℝ 2 normalizedIntervalMeasure :=
  (Real.sqrt (n : ℝ))⁻¹ • ∑ k,
    ContinuousLinearMap.smulRight
      ((ContinuousLinearMap.proj k : (Fin n → ℝ) →L[ℝ] ℝ).comp
        (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap)
      (frozenHiddenTaylorConditionalSineSectionL2 n r M e v hv k)

/-- Evaluation of the deterministic amplitude-linear section map is the expected finite sum. -/
theorem frozenHiddenTaylorConditionalResidualSectionAmplitudeLinearMap_apply
    (n r M : ℕ) (e : NonAmplitudeEnvironment n r) (v : ℝ → ℝ) (hv : Continuous v)
    (xi : InitialAmplitudeEuclideanSpace n) :
    frozenHiddenTaylorConditionalResidualSectionAmplitudeLinearMap n r M e v hv xi =
      (Real.sqrt (n : ℝ))⁻¹ • ∑ k,
        (EuclideanSpace.equiv (Fin n) ℝ xi k) •
          frozenHiddenTaylorConditionalSineSectionL2 n r M e v hv k := by
  simp [frozenHiddenTaylorConditionalResidualSectionAmplitudeLinearMap,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply]

/-- A standard Euclidean amplitude coordinate selects one normalized frozen sine-section column. -/
theorem frozenResidualAmplitudeMap_basisFun
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (v : ℝ → ℝ) (hv : Continuous v)
    (k : Fin n) :
    frozenHiddenTaylorConditionalResidualSectionAmplitudeLinearMap n r M e v hv
        (EuclideanSpace.basisFun (Fin n) ℝ k) =
      (Real.sqrt (n : ℝ))⁻¹ • frozenHiddenTaylorConditionalSineSectionL2 n r M e v hv k := by
  rw [frozenHiddenTaylorConditionalResidualSectionAmplitudeLinearMap_apply]
  have hcoordinate : (EuclideanSpace.equiv (Fin n) ℝ)
      (EuclideanSpace.basisFun (Fin n) ℝ k) = Pi.single k 1 := by
    rw [EuclideanSpace.basisFun_apply]
    rfl
  rw [hcoordinate]
  simp [Pi.single_apply]

/-- The literal fixed-environment residual section is affine in standardized amplitude. -/
theorem frozenHiddenTaylorConditionalResidualSectionL2_eq_offset_add_amplitudeLinearMap
    {n r M : ℕ} (_hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (xi : InitialAmplitudeEuclideanSpace n) (target v : ℝ → ℝ)
    (htarget : Continuous target) (hv : Continuous v) :
    frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv =
      frozenHiddenTaylorConditionalResidualSectionL2 n r M e 0 target v htarget hv +
        frozenHiddenTaylorConditionalResidualSectionAmplitudeLinearMap n r M e v hv xi := by
  rw [frozenHiddenTaylorConditionalResidualSectionAmplitudeLinearMap_apply]
  have hxi : frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv =ᵐ[
      normalizedIntervalMeasure]
      outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSection n r M
        (outerWeightMatrixEnvironmentTuple n r
          (nonAmplitudeEnvironmentAmplitudeLift n r e
            (physicalInitialAmplitudeOfEuclidean xi)))
        (initializationOuterWeightMatrix n r
          (nonAmplitudeEnvironmentAmplitudeLift n r e
            (physicalInitialAmplitudeOfEuclidean xi))) target v := by
    simpa only [frozenHiddenTaylorConditionalResidualSectionL2] using
      outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2_coeFn_ae n r M
        (outerWeightMatrixEnvironmentTuple n r
          (nonAmplitudeEnvironmentAmplitudeLift n r e
            (physicalInitialAmplitudeOfEuclidean xi)))
        (initializationOuterWeightMatrix n r
          (nonAmplitudeEnvironmentAmplitudeLift n r e
            (physicalInitialAmplitudeOfEuclidean xi))) target v htarget hv
  have hzero : frozenHiddenTaylorConditionalResidualSectionL2 n r M e 0 target v htarget hv =ᵐ[
      normalizedIntervalMeasure]
      outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSection n r M
        (outerWeightMatrixEnvironmentTuple n r
          (nonAmplitudeEnvironmentAmplitudeLift n r e
            (physicalInitialAmplitudeOfEuclidean 0)))
        (initializationOuterWeightMatrix n r
          (nonAmplitudeEnvironmentAmplitudeLift n r e
            (physicalInitialAmplitudeOfEuclidean 0))) target v := by
    simpa only [frozenHiddenTaylorConditionalResidualSectionL2] using
      outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2_coeFn_ae n r M
        (outerWeightMatrixEnvironmentTuple n r
          (nonAmplitudeEnvironmentAmplitudeLift n r e
            (physicalInitialAmplitudeOfEuclidean 0)))
        (initializationOuterWeightMatrix n r
          (nonAmplitudeEnvironmentAmplitudeLift n r e
            (physicalInitialAmplitudeOfEuclidean 0))) target v htarget hv
  have hsines : (∑ k, (EuclideanSpace.equiv (Fin n) ℝ xi k) •
      frozenHiddenTaylorConditionalSineSectionL2 n r M e v hv k :
      Lp ℝ 2 normalizedIntervalMeasure) =ᵐ[normalizedIntervalMeasure]
      fun x ↦ ∑ k, (EuclideanSpace.equiv (Fin n) ℝ xi k) *
        frozenHiddenTaylorConditionalSineSection n r M e v k x := by
    refine (Lp.coeFn_finsetSum _ _).trans ?_
    have hsum :
        (∑ k, ↑↑((EuclideanSpace.equiv (Fin n) ℝ xi k) •
          frozenHiddenTaylorConditionalSineSectionL2 n r M e v hv k)) =ᵐ[
          normalizedIntervalMeasure]
        ∑ k, (EuclideanSpace.equiv (Fin n) ℝ xi k) •
          frozenHiddenTaylorConditionalSineSection n r M e v k := by
      apply eventuallyEq_sum
      intro k _
      apply (Lp.coeFn_smul (EuclideanSpace.equiv (Fin n) ℝ xi k)
        (frozenHiddenTaylorConditionalSineSectionL2 n r M e v hv k)).trans
      exact (frozenHiddenTaylorConditionalSineSectionL2_coeFn_ae n r M e v hv k).const_smul
        (EuclideanSpace.equiv (Fin n) ℝ xi k)
    refine hsum.trans (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply Lp.ext
  filter_upwards [hxi, Lp.coeFn_add
      (frozenHiddenTaylorConditionalResidualSectionL2 n r M e 0 target v htarget hv)
      ((Real.sqrt (n : ℝ))⁻¹ • ∑ k, (EuclideanSpace.equiv (Fin n) ℝ xi k) •
        frozenHiddenTaylorConditionalSineSectionL2 n r M e v hv k),
    Lp.coeFn_smul (Real.sqrt (n : ℝ))⁻¹
      (∑ k, (EuclideanSpace.equiv (Fin n) ℝ xi k) •
        frozenHiddenTaylorConditionalSineSectionL2 n r M e v hv k), hsines, hzero] with
      x hxi hadd hscale hsines hzero
  rw [hxi, hadd, Pi.add_apply, hzero, hscale, Pi.smul_apply, hsines]
  unfold outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSection
  rw [frozenHiddenTaylorResidual_amplitudeLift_eq_affine,
    frozenHiddenTaylorResidual_amplitudeLift_eq_affine]
  unfold frozenHiddenTaylorAffineResidual physicalInitialAmplitudeOfEuclidean
    frozenHiddenTaylorConditionalSineSection
  simp only [Pi.smul_apply, smul_eq_mul]
  simp
  rw [add_mul, Finset.sum_mul, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Every standardized output-amplitude coordinate is centered. -/
theorem initialization_standardizedOutputAmplitude_mean_basic
    (n r : ℕ) (hn : n ≠ 0) (k : Fin n) :
    ∫ z, initializationStandardizedOutputAmplitudeVector n r z k
      ∂(initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) = 0 := by
  rw [(initialization_standardizedOutputAmplitude_hasLaw n r hn k).integral_eq]
  simp

end

end MMNNTrain
