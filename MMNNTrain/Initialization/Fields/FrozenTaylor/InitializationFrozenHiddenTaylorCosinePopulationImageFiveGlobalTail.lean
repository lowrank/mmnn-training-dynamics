import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorCosinePopulationImageFiveTail
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorFiberCovarianceConditionalLaw
import MMNNTrain.Scaffold.Probability.Conditioning.ConditionalKernelTailIntegrationUniform
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# Initialization-level strong cosine-image concentration

The five-test strong-image estimate is uniform in the common non-outer-feature
environment.  This module packages the corresponding measurable conditional
kernel and integrates the fixed-fibre estimate back to the original
initialization probability space.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

private instance : MeasurableSpace (Lp ℝ 2 normalizedIntervalMeasure) :=
  borel (Lp ℝ 2 normalizedIntervalMeasure)

private instance : BorelSpace (Lp ℝ 2 normalizedIntervalMeasure) := ⟨rfl⟩

/-- The centered row-average cosine image for all five fixed source tests. -/
def outerFeatureMatrixFiberFrozenHiddenTaylorCosineFiveCenteredPopulationImage
    (n r M : ℕ) :
    frozenCovarianceEnvironment n r × (Fin n → frozenCovarianceOuterRow r) →
      Fin 5 → Lp ℝ 2 normalizedIntervalMeasure :=
  fun er i ↦ (n : ℝ)⁻¹ • ∑ k,
    outerFeatureMatrixFiberFrozenHiddenTaylorCosineCenteredPopulationImage
      M er.1 (trigonometricFiveTestL2 i) k er.2

/-- The joint one-row rank-one image is measurable in the common environment
and in the complete outer row. -/
theorem measurable_uncurry_outerFeatureMatrixFiberFrozenHiddenTaylorCosinePopulationImageIntegrand
    {n r M : ℕ} (f : Lp ℝ 2 normalizedIntervalMeasure) (k : Fin n) :
    Measurable (fun ep : frozenCovarianceEnvironment n r × frozenCovarianceOuterRow r ↦
      outerFeatureMatrixFiberFrozenHiddenTaylorCosinePopulationImageIntegrand
        M ep.1 k f ep.2) := by
  unfold outerFeatureMatrixFiberFrozenHiddenTaylorCosinePopulationImageIntegrand
  have hfeature :=
    measurable_uncurry_outerFeatureMatrixFiberFrozenHiddenTaylorCosineFeatureL2
      (n := n) (r := r) (M := M) k
  exact (Measurable.inner (𝕜 := ℝ) hfeature measurable_const).smul hfeature

/-- The one-row population cosine image is measurable in the common
environment. -/
theorem measurable_outerFeatureMatrixFiberFrozenHiddenTaylorCosinePopulationImage
    {n r M : ℕ} (f : Lp ℝ 2 normalizedIntervalMeasure) (k : Fin n) :
    Measurable (fun e : frozenCovarianceEnvironment n r ↦
      outerFeatureMatrixFiberFrozenHiddenTaylorCosinePopulationImage M e k f) := by
  let _ : IsProbabilityMeasure
      (outerFeatureMatrixFrozenHiddenTaylorCosineRowMeasure n r k) := by
    unfold outerFeatureMatrixFrozenHiddenTaylorCosineRowMeasure
    exact Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  unfold outerFeatureMatrixFiberFrozenHiddenTaylorCosinePopulationImage
  exact
    (measurable_uncurry_outerFeatureMatrixFiberFrozenHiddenTaylorCosinePopulationImageIntegrand
      (n := n) (r := r) (M := M) f k).stronglyMeasurable.integral_prod_right'.measurable

/-- One centered row image is jointly measurable in the common environment
and the complete row array. -/
theorem measurable_uncurry_outerFeatureMatrixFiberFrozenHiddenTaylorCosineCenteredPopulationImage
    {n r M : ℕ} (f : Lp ℝ 2 normalizedIntervalMeasure) (k : Fin n) :
    Measurable (fun er : frozenCovarianceEnvironment n r ×
        (Fin n → frozenCovarianceOuterRow r) ↦
      outerFeatureMatrixFiberFrozenHiddenTaylorCosineCenteredPopulationImage
        M er.1 f k er.2) := by
  unfold outerFeatureMatrixFiberFrozenHiddenTaylorCosineCenteredPopulationImage
  exact
    (measurable_uncurry_outerFeatureMatrixFiberFrozenHiddenTaylorCosinePopulationImageIntegrand
      (n := n) (r := r) (M := M) f k).comp
        (measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd)) |>.sub
      ((measurable_outerFeatureMatrixFiberFrozenHiddenTaylorCosinePopulationImage
        (n := n) (r := r) (M := M) f k).comp measurable_fst)

/-- The simultaneous five-test centered cosine image is jointly measurable. -/
theorem measurable_outerFeatureMatrixFiberFrozenHiddenTaylorCosineFiveCenteredPopulationImage
    (n r M : ℕ) :
    Measurable
      (outerFeatureMatrixFiberFrozenHiddenTaylorCosineFiveCenteredPopulationImage n r M) := by
  unfold outerFeatureMatrixFiberFrozenHiddenTaylorCosineFiveCenteredPopulationImage
  apply measurable_pi_lambda
  intro i
  have hsum : Measurable (fun er : frozenCovarianceEnvironment n r ×
      (Fin n → frozenCovarianceOuterRow r) ↦ ∑ k,
        outerFeatureMatrixFiberFrozenHiddenTaylorCosineCenteredPopulationImage
          M er.1 (trigonometricFiveTestL2 i) k er.2) :=
    Finset.measurable_sum Finset.univ fun k _ ↦
      measurable_uncurry_outerFeatureMatrixFiberFrozenHiddenTaylorCosineCenteredPopulationImage
        (n := n) (r := r) (M := M) (trigonometricFiveTestL2 i) k
  exact Measurable.smul
    (measurable_const : Measurable (fun _ : frozenCovarianceEnvironment n r ×
      (Fin n → frozenCovarianceOuterRow r) ↦ (n : ℝ)⁻¹)) hsum

/-- The Borel set on which at least one of the five Hilbert-valued image
errors has norm at least `epsilon`. -/
def frozenHiddenTaylorCosineFiveStrongImageBadSet (epsilon : ℝ) :
    Set (Fin 5 → Lp ℝ 2 normalizedIntervalMeasure) :=
  ⋃ i : Fin 5, {v | epsilon ≤ ‖v i‖}

theorem measurableSet_frozenHiddenTaylorCosineFiveStrongImageBadSet (epsilon : ℝ) :
    MeasurableSet (frozenHiddenTaylorCosineFiveStrongImageBadSet epsilon) := by
  unfold frozenHiddenTaylorCosineFiveStrongImageBadSet
  apply MeasurableSet.iUnion
  intro i
  exact measurableSet_le measurable_const ((measurable_pi_apply i).norm)

/-- Conditional law of the simultaneous five-test centered row-average
images on the common-environment fibre. -/
def initializationFrozenHiddenTaylorCosineFiveCenteredPopulationImageConditionalKernel
    (n r M : ℕ) :
    Kernel (frozenCovarianceEnvironment n r)
      (Fin 5 → Lp ℝ 2 normalizedIntervalMeasure) :=
  ((Kernel.id ×ₖ Kernel.const (frozenCovarianceEnvironment n r)
    (outerFeatureMatrixFiberRowMeasure n r)).map
      (outerFeatureMatrixFiberFrozenHiddenTaylorCosineFiveCenteredPopulationImage n r M))

/-- Evaluation of the conditional kernel is the pushforward of the exact
complete-row product law. -/
theorem initializationFrozenHiddenTaylorCosineFiveCenteredPopulationImageConditionalKernel_apply
    (n r M : ℕ) (e : frozenCovarianceEnvironment n r) :
    initializationFrozenHiddenTaylorCosineFiveCenteredPopulationImageConditionalKernel
        n r M e =
      (outerFeatureMatrixFiberRowMeasure n r).map
        (fun rows ↦
          outerFeatureMatrixFiberFrozenHiddenTaylorCosineFiveCenteredPopulationImage
            n r M (e, rows)) := by
  let _ : ∀ k : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let _ : IsProbabilityMeasure (outerFeatureMatrixFiberRowMeasure n r) := by
    unfold outerFeatureMatrixFiberRowMeasure
    infer_instance
  unfold initializationFrozenHiddenTaylorCosineFiveCenteredPopulationImageConditionalKernel
  rw [Kernel.map_apply _
    (measurable_outerFeatureMatrixFiberFrozenHiddenTaylorCosineFiveCenteredPopulationImage
      n r M), Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod]
  have hmk : Measurable (Prod.mk e : (Fin n → frozenCovarianceOuterRow r) →
      frozenCovarianceEnvironment n r × (Fin n → frozenCovarianceOuterRow r)) :=
    measurable_const.prodMk measurable_id
  rw [Measure.map_map
    (measurable_outerFeatureMatrixFiberFrozenHiddenTaylorCosineFiveCenteredPopulationImage
      n r M) hmk]
  rfl

/-- The five-image conditional kernel is Markov. -/
theorem initializationFrozenHiddenTaylorCosineFiveCenteredPopulationImageConditionalKernel_isMarkovKernel
    (n r M : ℕ) :
    IsMarkovKernel
      (initializationFrozenHiddenTaylorCosineFiveCenteredPopulationImageConditionalKernel
        n r M) := by
  let _ : ∀ k : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let _ : IsProbabilityMeasure (outerFeatureMatrixFiberRowMeasure n r) := by
    unfold outerFeatureMatrixFiberRowMeasure
    infer_instance
  unfold initializationFrozenHiddenTaylorCosineFiveCenteredPopulationImageConditionalKernel
  exact Kernel.IsMarkovKernel.map _
    (measurable_outerFeatureMatrixFiberFrozenHiddenTaylorCosineFiveCenteredPopulationImage
      n r M)

/-- The initialized five-test centered images have the exact common-environment
conditional product-row law. -/
theorem initialization_frozenHiddenTaylorCosineFiveCenteredPopulationImage_hasCondDistrib
    (n r M : ℕ) :
    HasCondDistrib
      (fun z : InitializationCoordinate n r → ℝ ↦
        outerFeatureMatrixFiberFrozenHiddenTaylorCosineFiveCenteredPopulationImage
          n r M (outerFeatureMatrixEnvironmentTuple n r z,
            initializationOuterFeatureMatrix n r z))
      (outerFeatureMatrixEnvironmentTuple n r)
      (initializationFrozenHiddenTaylorCosineFiveCenteredPopulationImageConditionalKernel
        n r M)
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) := by
  unfold initializationFrozenHiddenTaylorCosineFiveCenteredPopulationImageConditionalKernel
  unfold outerFeatureMatrixFiberRowMeasure
  rw [← initialization_outerFeatureMatrix_map_eq_pi_rowPair n r]
  exact IndepFun.hasCondDistrib_parametric_map
    (initialization_outerFeatureMatrix_indepFun_environment n r)
    (by
      unfold outerFeatureMatrixEnvironmentTuple
      exact measurable_pi_lambda _ fun q ↦
        measurable_pi_apply (q : InitializationCoordinate n r))
    (measurable_initializationOuterFeatureMatrix n r)
    (outerFeatureMatrixFiberFrozenHiddenTaylorCosineFiveCenteredPopulationImage n r M)
    (measurable_outerFeatureMatrixFiberFrozenHiddenTaylorCosineFiveCenteredPopulationImage
      n r M)

/-- Every fixed common-environment conditional kernel inherits the simultaneous
five-test strong-image tail. -/
theorem initializationFrozenHiddenTaylorCosineFiveCenteredPopulationImageConditionalKernel_measureReal_badSet_le
    {n r M : ℕ} (hn : n ≠ 0) (e : frozenCovarianceEnvironment n r)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (initializationFrozenHiddenTaylorCosineFiveCenteredPopulationImageConditionalKernel
      n r M e).real (frozenHiddenTaylorCosineFiveStrongImageBadSet epsilon) ≤
        20 / ((n : ℝ) * epsilon ^ 2) := by
  let _ : ∀ k : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let _ : IsProbabilityMeasure (outerFeatureMatrixFiberRowMeasure n r) := by
    unfold outerFeatureMatrixFiberRowMeasure
    infer_instance
  rw [initializationFrozenHiddenTaylorCosineFiveCenteredPopulationImageConditionalKernel_apply]
  change ((outerFeatureMatrixFiberRowMeasure n r).map
    (fun rows ↦ outerFeatureMatrixFiberFrozenHiddenTaylorCosineFiveCenteredPopulationImage
      n r M (e, rows)) (frozenHiddenTaylorCosineFiveStrongImageBadSet epsilon)).toReal ≤ _
  have hmap : Measurable (fun rows : Fin n → frozenCovarianceOuterRow r ↦
      outerFeatureMatrixFiberFrozenHiddenTaylorCosineFiveCenteredPopulationImage
        n r M (e, rows)) := by
    change Measurable
      (outerFeatureMatrixFiberFrozenHiddenTaylorCosineFiveCenteredPopulationImage n r M ∘
        fun rows : Fin n → frozenCovarianceOuterRow r ↦ (e, rows))
    exact
      (measurable_outerFeatureMatrixFiberFrozenHiddenTaylorCosineFiveCenteredPopulationImage
        n r M).comp (measurable_const.prodMk measurable_id)
  rw [Measure.map_apply hmap
    (measurableSet_frozenHiddenTaylorCosineFiveStrongImageBadSet epsilon)]
  have hpre :
      (fun rows ↦ outerFeatureMatrixFiberFrozenHiddenTaylorCosineFiveCenteredPopulationImage
        n r M (e, rows)) ⁻¹' frozenHiddenTaylorCosineFiveStrongImageBadSet epsilon =
      ⋃ i : Fin 5, {rows | epsilon ≤ ‖
        frozenHiddenTaylorConditionalCosineCovariance n r M
            (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e rows))
            (trigonometricFiveTestL2 i) -
          (n : ℝ)⁻¹ • ∑ k,
            outerFeatureMatrixFiberFrozenHiddenTaylorCosinePopulationImage M e k
              (trigonometricFiveTestL2 i)‖} := by
    ext rows
    simp only [Set.mem_preimage, frozenHiddenTaylorCosineFiveStrongImageBadSet,
      Set.mem_iUnion, Set.mem_ofPred_eq,
      outerFeatureMatrixFiberFrozenHiddenTaylorCosineFiveCenteredPopulationImage]
    constructor <;> rintro ⟨i, hi⟩ <;> refine ⟨i, ?_⟩
    · rw [frozenHiddenTaylorConditionalCosineCovariance_apply_sub_populationImageAverage_eq
        (n := n) (r := r) (M := M) e rows (trigonometricFiveTestL2 i)]
      exact hi
    · rw [frozenHiddenTaylorConditionalCosineCovariance_apply_sub_populationImageAverage_eq
        (n := n) (r := r) (M := M) e rows (trigonometricFiveTestL2 i)] at hi
      exact hi
  rw [hpre]
  exact
    measureReal_iUnion_norm_frozenHiddenTaylorConditionalCosineCovariance_fiveTest_sub_populationImageAverage_ge_le
      (M := M) hn e hepsilon

/-- The initialized simultaneous five-test strong-image bad event. -/
def initializationFrozenHiddenTaylorCosineFiveStrongImageBadEvent
    (n r M : ℕ) (epsilon : ℝ) : Set (InitializationCoordinate n r → ℝ) :=
  ⋃ i : Fin 5, {z | epsilon ≤ ‖
    frozenHiddenTaylorConditionalCosineCovariance n r M
        (nonAmplitudeEnvironmentTuple n r z) (trigonometricFiveTestL2 i) -
      (n : ℝ)⁻¹ • ∑ k,
        outerFeatureMatrixFiberFrozenHiddenTaylorCosinePopulationImage M
          (outerFeatureMatrixEnvironmentTuple n r z) k (trigonometricFiveTestL2 i)‖}

/-- The fixed-fibre five-test strong cosine-image estimate transports to the
original initialization probability space with the same exact charge. -/
theorem measureReal_initializationFrozenHiddenTaylorCosineFiveStrongImageBadEvent_le
    {n r M : ℕ} (hn : n ≠ 0) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      (initializationFrozenHiddenTaylorCosineFiveStrongImageBadEvent n r M epsilon) ≤
        20 / ((n : ℝ) * epsilon ^ 2) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X : (InitializationCoordinate n r → ℝ) → frozenCovarianceEnvironment n r :=
    outerFeatureMatrixEnvironmentTuple n r
  let Y : (InitializationCoordinate n r → ℝ) →
      Fin 5 → Lp ℝ 2 normalizedIntervalMeasure := fun z ↦
    outerFeatureMatrixFiberFrozenHiddenTaylorCosineFiveCenteredPopulationImage
      n r M (X z, initializationOuterFeatureMatrix n r z)
  let κ := initializationFrozenHiddenTaylorCosineFiveCenteredPopulationImageConditionalKernel
    n r M
  let B := frozenHiddenTaylorCosineFiveStrongImageBadSet epsilon
  let q : ℝ := 20 / ((n : ℝ) * epsilon ^ 2)
  let c : ℝ≥0∞ := ENNReal.ofReal q
  let _ : IsMarkovKernel κ :=
    initializationFrozenHiddenTaylorCosineFiveCenteredPopulationImageConditionalKernel_isMarkovKernel
      n r M
  have hq : 0 ≤ q := by
    dsimp only [q]
    positivity
  have hc : c ≠ ∞ := ENNReal.ofReal_ne_top
  have hcReal : c.toReal = q := by
    simp only [c, ENNReal.toReal_ofReal hq]
  have hcond : HasCondDistrib Y X κ μ := by
    simpa only [Y, X, κ, μ] using
      initialization_frozenHiddenTaylorCosineFiveCenteredPopulationImage_hasCondDistrib n r M
  have hkernel (e : frozenCovarianceEnvironment n r) : κ e B ≤ c := by
    apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) hc).mp
    rw [hcReal]
    exact
      initializationFrozenHiddenTaylorCosineFiveCenteredPopulationImageConditionalKernel_measureReal_badSet_le
        (M := M) hn e hepsilon
  have hpreimage : μ (Y ⁻¹' B) ≤ c :=
    HasCondDistrib.measure_preimage_le_of_forall hcond
      (measurableSet_frozenHiddenTaylorCosineFiveStrongImageBadSet epsilon) hkernel
  have hactual :
      initializationFrozenHiddenTaylorCosineFiveStrongImageBadEvent n r M epsilon =
        Y ⁻¹' B := by
    ext z
    simp only [initializationFrozenHiddenTaylorCosineFiveStrongImageBadEvent, Y, X, B,
      Set.mem_preimage, frozenHiddenTaylorCosineFiveStrongImageBadSet,
      Set.mem_iUnion, Set.mem_ofPred_eq,
      outerFeatureMatrixFiberFrozenHiddenTaylorCosineFiveCenteredPopulationImage]
    constructor <;> rintro ⟨i, hi⟩ <;> refine ⟨i, ?_⟩
    · rw [← outerFeatureMatrixReassembly_environment_rows_eq (n := n) (r := r) z] at hi
      simp only [outerFeatureMatrixEnvironmentTuple_outerFeatureMatrixReassembly] at hi
      rwa [frozenHiddenTaylorConditionalCosineCovariance_apply_sub_populationImageAverage_eq]
        at hi
    · rw [← frozenHiddenTaylorConditionalCosineCovariance_apply_sub_populationImageAverage_eq]
        at hi
      simpa only [outerFeatureMatrixReassembly_environment_rows_eq,
        outerFeatureMatrixEnvironmentTuple_outerFeatureMatrixReassembly] using hi
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationFrozenHiddenTaylorCosineFiveStrongImageBadEvent n r M epsilon) =
      μ.real (Y ⁻¹' B) := by rw [hactual]
    _ = (μ (Y ⁻¹' B)).toReal := rfl
    _ ≤ c.toReal := (ENNReal.toReal_le_toReal (measure_ne_top _ _) hc).mpr hpreimage
    _ = 20 / ((n : ℝ) * epsilon ^ 2) := hcReal

end

end MMNNTrain
