import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorFiberCovarianceHoeffding
import MMNNTrain.Initialization.ProbabilityBounds.InitializationParametricConditionalLaw
import MMNNTrain.Initialization.SourceOutput.InitializationSourceHilbertJointMeasurability
import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixAnchorContinuity
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

set_option maxHeartbeats 100000

/-!
Conditional law of the literal fixed-direction frozen cosine covariance tail.

The scalar observable is the centered quadratic covariance statistic from the
literal frozen-Taylor row family.  This module makes its common-environment
conditional product law explicit; the population lower bound and the compact
uniformization remain separate analytic work.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

abbrev frozenCovarianceEnvironment (n r : ℕ) :=
  (Finset.univ \ initializationOuterFeatureCoordinates n r :
    Finset (InitializationCoordinate n r)) → ℝ

abbrev frozenCovarianceOuterRow (r : ℕ) := ℝ × (Fin r → ℝ)

def frozenCovarianceRowPick (n r : ℕ) (k : Fin n) :
    ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) ×
      (Fin n → ℝ × (Fin r → ℝ)) →
      ((Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) × (ℝ × (Fin r → ℝ)) :=
  fun er ↦ (er.1, er.2 k)

def frozenCovarianceCosineQuadraticRowSummandUncurry (n r M : ℕ)
    (f : Lp ℝ 2 normalizedIntervalMeasure) (k : Fin n) :
    ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) ×
      (Fin n → ℝ × (Fin r → ℝ)) → ℝ :=
  (fun ep ↦ outerFeatureMatrixFiberFrozenHiddenTaylorCosineQuadraticSummand
    M ep.1 f k ep.2) ∘ frozenCovarianceRowPick n r k

def frozenCovarianceCosineQuadraticRowSumUncurry (n r M : ℕ)
    (f : Lp ℝ 2 normalizedIntervalMeasure) :
    ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) ×
      (Fin n → ℝ × (Fin r → ℝ)) → ℝ :=
  fun er ↦ ∑ k, frozenCovarianceCosineQuadraticRowSummandUncurry n r M f k er

private instance : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
  rw [normalizedIntervalMeasure_univ]
  norm_num⟩

private instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

private instance : MeasurableSpace (Lp ℝ 2 normalizedIntervalMeasure) :=
  borel (Lp ℝ 2 normalizedIntervalMeasure)

private instance : BorelSpace (Lp ℝ 2 normalizedIntervalMeasure) := ⟨rfl⟩

/-- The row-local literal cosine feature, jointly measurable in the common
environment and one complete outer row. -/
private theorem continuous_uncurry_outerFeatureMatrixFiberFrozenHiddenTaylorCosineFeatureL2
    {n r M : ℕ} (k : Fin n) :
    Continuous
      (fun ep : frozenCovarianceEnvironment n r × frozenCovarianceOuterRow r ↦
        outerFeatureMatrixFiberFrozenHiddenTaylorCosineFeatureL2 M ep.1 k ep.2) := by
  have hreassembly : Continuous (fun ep :
      frozenCovarianceEnvironment n r × frozenCovarianceOuterRow r ↦
      outerFeatureMatrixReassembly n r ep.1 (outerFeatureMatrixConstantRows ep.2)) := by
    exact (continuous_uncurry_outerFeatureMatrixReassembly n r).comp
      (continuous_fst.prodMk (continuous_pi fun _ ↦ continuous_snd))
  have hnonAmplitude : Continuous (fun ep :
      frozenCovarianceEnvironment n r × frozenCovarianceOuterRow r ↦
      nonAmplitudeEnvironmentTuple n r
        (outerFeatureMatrixReassembly n r ep.1 (outerFeatureMatrixConstantRows ep.2))) :=
    (continuous_nonAmplitudeEnvironmentTuple n r).comp hreassembly
  have hdata : Continuous (fun ep :
      frozenCovarianceEnvironment n r × frozenCovarianceOuterRow r ↦
      ((outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r
        (nonAmplitudeEnvironmentTuple n r
          (outerFeatureMatrixReassembly n r ep.1 (outerFeatureMatrixConstantRows ep.2))))),
        initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r
          (nonAmplitudeEnvironmentTuple n r
            (outerFeatureMatrixReassembly n r ep.1
              (outerFeatureMatrixConstantRows ep.2)))))) :=
    (continuous_nonAmplitudeEnvironmentOuterWeightData n r).comp hnonAmplitude
  have hcont := (continuous_outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2
    (n := n) (r := r) (M := M) k).comp hdata
  unfold outerFeatureMatrixFiberFrozenHiddenTaylorCosineFeatureL2
  convert hcont using 1 <;> rfl

theorem measurable_uncurry_outerFeatureMatrixFiberFrozenHiddenTaylorCosineFeatureL2
    {n r M : ℕ} (k : Fin n) :
    Measurable
      (fun ep : frozenCovarianceEnvironment n r × frozenCovarianceOuterRow r ↦
        outerFeatureMatrixFiberFrozenHiddenTaylorCosineFeatureL2 M ep.1 k ep.2) :=
  (continuous_uncurry_outerFeatureMatrixFiberFrozenHiddenTaylorCosineFeatureL2 k).measurable

/-- One literal cosine covariance summand is jointly measurable in the common
environment and one complete outer row. -/
theorem measurable_uncurry_outerFeatureMatrixFiberFrozenHiddenTaylorCosineQuadraticSummand
    {n r M : ℕ} (f : Lp ℝ 2 normalizedIntervalMeasure) (k : Fin n) :
    Measurable
      (fun ep : frozenCovarianceEnvironment n r × frozenCovarianceOuterRow r ↦
        outerFeatureMatrixFiberFrozenHiddenTaylorCosineQuadraticSummand M ep.1 f k ep.2) := by
  unfold outerFeatureMatrixFiberFrozenHiddenTaylorCosineQuadraticSummand
  have hfeature :=
    continuous_uncurry_outerFeatureMatrixFiberFrozenHiddenTaylorCosineFeatureL2
      (n := n) (r := r) (M := M) k
  have hinner : Continuous (fun ep : frozenCovarianceEnvironment n r × frozenCovarianceOuterRow r ↦
      inner ℝ f (outerFeatureMatrixFiberFrozenHiddenTaylorCosineFeatureL2 M ep.1 k ep.2)) :=
    continuous_const.inner hfeature
  exact measurable_const.mul
    (hinner.measurable.pow_const 2)

set_option maxHeartbeats 2000000 in
lemma measurable_frozenCovarianceCosineQuadraticRowSummandUncurry
    {n r M : ℕ} (f : Lp ℝ 2 normalizedIntervalMeasure) (k : Fin n) :
    Measurable (frozenCovarianceCosineQuadraticRowSummandUncurry n r M f k) := by
  unfold frozenCovarianceCosineQuadraticRowSummandUncurry
  apply Measurable.comp
  · exact measurable_uncurry_outerFeatureMatrixFiberFrozenHiddenTaylorCosineQuadraticSummand
      (n := n) (r := r) (M := M) f k
  · change Measurable (fun er : ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) ×
      (Fin n → ℝ × (Fin r → ℝ)) ↦ (er.1, er.2 k))
    exact measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd)

/-- The literal covariance quadratic row sum, as a function of the common
environment and every complete outer row, is measurable. -/
theorem measurable_uncurry_outerFeatureMatrixFiberFrozenHiddenTaylorCosineQuadraticRowSum
    {n r M : ℕ} (f : Lp ℝ 2 normalizedIntervalMeasure) :
    Measurable (frozenCovarianceCosineQuadraticRowSumUncurry n r M f) := by
  unfold frozenCovarianceCosineQuadraticRowSumUncurry
  apply Finset.measurable_sum
  intro k hk
  exact measurable_frozenCovarianceCosineQuadraticRowSummandUncurry
    (n := n) (r := r) (M := M) f k

/-- The exact product-fibre mean of the literal covariance quadratic form is
measurable in the common environment. -/
theorem measurable_outerFeatureMatrixFiberFrozenHiddenTaylorCosineQuadraticMean
    {n r M : ℕ} (f : Lp ℝ 2 normalizedIntervalMeasure) :
    Measurable (fun e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ ↦
      outerFeatureMatrixFiberFrozenHiddenTaylorCosineQuadraticMean M e f) := by
  let _ : ∀ k : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let _ : IsFiniteMeasure (outerFeatureMatrixFiberRowMeasure n r) := by
    unfold outerFeatureMatrixFiberRowMeasure
    infer_instance
  unfold outerFeatureMatrixFiberFrozenHiddenTaylorCosineQuadraticMean
  exact (measurable_uncurry_outerFeatureMatrixFiberFrozenHiddenTaylorCosineQuadraticRowSum
    (n := n) (r := r) (M := M) f).stronglyMeasurable.integral_prod_right'.measurable

/-- The centered literal cosine covariance statistic is jointly measurable in
the common environment and full complete-row array. -/
theorem measurable_uncurry_outerFeatureMatrixFiberFrozenHiddenTaylorCosineQuadraticCenteredDeviation
    {n r M : ℕ} (f : Lp ℝ 2 normalizedIntervalMeasure) :
    Measurable
      (fun er : ((Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) × (Fin n → ℝ × (Fin r → ℝ)) ↦
        outerFeatureMatrixFiberFrozenHiddenTaylorCosineQuadraticCenteredDeviation M er.1 f
          er.2) := by
  unfold outerFeatureMatrixFiberFrozenHiddenTaylorCosineQuadraticCenteredDeviation
  exact (measurable_uncurry_outerFeatureMatrixFiberFrozenHiddenTaylorCosineQuadraticRowSum
    (n := n) (r := r) (M := M) f).sub
    ((measurable_outerFeatureMatrixFiberFrozenHiddenTaylorCosineQuadraticMean
      (n := n) (r := r) (M := M) f).comp
      measurable_fst)

/-- The common-environment conditional kernel of the centered literal frozen
cosine covariance quadratic statistic. -/
def initializationFrozenHiddenTaylorCosineQuadraticCenteredConditionalKernel
    (n r M : ℕ) (f : Lp ℝ 2 normalizedIntervalMeasure) :
    Kernel ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) ℝ :=
  ((Kernel.id ×ₖ Kernel.const
    ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (outerFeatureMatrixFiberRowMeasure n r)).map
    (fun er ↦
      outerFeatureMatrixFiberFrozenHiddenTaylorCosineQuadraticCenteredDeviation M er.1 f er.2))


/-- The literal covariance kernel evaluates to the exact complete-row product
law on each fixed common-environment fibre. -/
theorem initializationFrozenHiddenTaylorCosineQuadraticCenteredConditionalKernel_apply
    (n r M : ℕ) (f : Lp ℝ 2 normalizedIntervalMeasure)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) :
    initializationFrozenHiddenTaylorCosineQuadraticCenteredConditionalKernel n r M f e =
      (outerFeatureMatrixFiberRowMeasure n r).map
        (fun rows ↦
          outerFeatureMatrixFiberFrozenHiddenTaylorCosineQuadraticCenteredDeviation M e f
            rows) := by
  let _ : ∀ k : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let _ : IsProbabilityMeasure (outerFeatureMatrixFiberRowMeasure n r) := by
    unfold outerFeatureMatrixFiberRowMeasure
    infer_instance
  unfold initializationFrozenHiddenTaylorCosineQuadraticCenteredConditionalKernel
  rw [Kernel.map_apply _
    (measurable_uncurry_outerFeatureMatrixFiberFrozenHiddenTaylorCosineQuadraticCenteredDeviation
      (n := n) (r := r) (M := M) f), Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
      Measure.dirac_prod]
  have hmk : Measurable (Prod.mk e : (Fin n → ℝ × (Fin r → ℝ)) →
      ((Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) × (Fin n → ℝ × (Fin r → ℝ))) :=
    measurable_const.prodMk measurable_id
  rw [Measure.map_map
    (measurable_uncurry_outerFeatureMatrixFiberFrozenHiddenTaylorCosineQuadraticCenteredDeviation
      (n := n) (r := r) (M := M) f) hmk]
  rfl

/-- The literal covariance conditional kernel is Markov. -/
theorem initializationFrozenHiddenTaylorCosineQuadraticCenteredConditionalKernel_isMarkovKernel
    (n r M : ℕ) (f : Lp ℝ 2 normalizedIntervalMeasure) :
    IsMarkovKernel
      (initializationFrozenHiddenTaylorCosineQuadraticCenteredConditionalKernel n r M f) := by
  let _ : ∀ k : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let _ : IsProbabilityMeasure (outerFeatureMatrixFiberRowMeasure n r) := by
    unfold outerFeatureMatrixFiberRowMeasure
    infer_instance
  unfold initializationFrozenHiddenTaylorCosineQuadraticCenteredConditionalKernel
  exact Kernel.IsMarkovKernel.map _
    (measurable_uncurry_outerFeatureMatrixFiberFrozenHiddenTaylorCosineQuadraticCenteredDeviation
      (n := n) (r := r) (M := M) f)

/-- At initialization, the centered literal frozen cosine covariance quadratic
form has its exact common-environment conditional product law. -/
theorem initialization_frozenHiddenTaylorCosineQuadraticCentered_hasCondDistrib
    (n r M : ℕ) (f : Lp ℝ 2 normalizedIntervalMeasure) :
    HasCondDistrib
      (fun z : InitializationCoordinate n r → ℝ ↦
        outerFeatureMatrixFiberFrozenHiddenTaylorCosineQuadraticCenteredDeviation M
          (outerFeatureMatrixEnvironmentTuple n r z) f (initializationOuterFeatureMatrix n r z))
      (outerFeatureMatrixEnvironmentTuple n r)
      (initializationFrozenHiddenTaylorCosineQuadraticCenteredConditionalKernel n r M f)
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) := by
  unfold initializationFrozenHiddenTaylorCosineQuadraticCenteredConditionalKernel
  unfold outerFeatureMatrixFiberRowMeasure
  rw [← initialization_outerFeatureMatrix_map_eq_pi_rowPair n r]
  exact IndepFun.hasCondDistrib_parametric_map
    (initialization_outerFeatureMatrix_indepFun_environment n r)
    (by
      unfold outerFeatureMatrixEnvironmentTuple
      exact measurable_pi_lambda _ fun q ↦
        measurable_pi_apply (q : InitializationCoordinate n r))
    (measurable_initializationOuterFeatureMatrix n r)
    (fun er ↦
      outerFeatureMatrixFiberFrozenHiddenTaylorCosineQuadraticCenteredDeviation M er.1 f er.2)
    (measurable_uncurry_outerFeatureMatrixFiberFrozenHiddenTaylorCosineQuadraticCenteredDeviation
      (n := n) (r := r) (M := M) f)

/-- Each fixed common-environment fibre inherits the upper Hoeffding tail of
the literal centered cosine covariance quadratic statistic. -/
theorem initializationFrozenHiddenTaylorCosineQuadraticCenteredConditionalKernel_measureReal_ge_le
    {n r : ℕ} (M : ℕ) (f : Lp ℝ 2 normalizedIntervalMeasure)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) {B ε : ℝ}
    (hB : 0 ≤ B) (hf : ‖f‖ ≤ B) (hε : 0 ≤ ε) :
    (initializationFrozenHiddenTaylorCosineQuadraticCenteredConditionalKernel n r M f e).real
      {x | ε ≤ x} ≤
      Real.exp (-ε ^ 2 /
        (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance 0 ((n : ℝ)⁻¹ * B ^ 2))) := by
  let _ : ∀ k : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let _ : IsProbabilityMeasure (outerFeatureMatrixFiberRowMeasure n r) := by
    unfold outerFeatureMatrixFiberRowMeasure
    infer_instance
  have hmap : Measurable (fun rows : Fin n → ℝ × (Fin r → ℝ) ↦
      outerFeatureMatrixFiberFrozenHiddenTaylorCosineQuadraticCenteredDeviation M e f rows) :=
    by
      change Measurable ((fun er :
        ((Finset.univ \ initializationOuterFeatureCoordinates n r :
          Finset (InitializationCoordinate n r)) → ℝ) ×
          (Fin n → ℝ × (Fin r → ℝ)) ↦
          outerFeatureMatrixFiberFrozenHiddenTaylorCosineQuadraticCenteredDeviation
            M er.1 f er.2) ∘ (fun rows ↦ (e, rows)))
      apply Measurable.comp
      · exact measurable_uncurry_outerFeatureMatrixFiberFrozenHiddenTaylorCosineQuadraticCenteredDeviation
          (n := n) (r := r) (M := M) f
      · exact measurable_const.prodMk measurable_id
  rw [initializationFrozenHiddenTaylorCosineQuadraticCenteredConditionalKernel_apply]
  change (Measure.map (fun rows ↦
    outerFeatureMatrixFiberFrozenHiddenTaylorCosineQuadraticCenteredDeviation M e f rows)
      (outerFeatureMatrixFiberRowMeasure n r)).real (Set.Ici ε) ≤ _
  rw [map_measureReal_apply hmap measurableSet_Ici]
  exact measureReal_outerFeatureMatrixFiberFrozenHiddenTaylorCosineQuadraticCenteredDeviation_ge_le
    e f hB hf hε

/-- Each fixed common-environment fibre inherits the lower Hoeffding tail of
the literal centered cosine covariance quadratic statistic. -/
theorem
    initializationFrozenHiddenTaylorCosineQuadraticCenteredConditionalKernel_measureReal_le_neg_le
    {n r : ℕ} (M : ℕ) (f : Lp ℝ 2 normalizedIntervalMeasure)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) {B ε : ℝ}
    (hB : 0 ≤ B) (hf : ‖f‖ ≤ B) (hε : 0 ≤ ε) :
    (initializationFrozenHiddenTaylorCosineQuadraticCenteredConditionalKernel n r M f e).real
      {x | x ≤ -ε} ≤
      Real.exp (-ε ^ 2 /
        (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance 0 ((n : ℝ)⁻¹ * B ^ 2))) := by
  let _ : ∀ k : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let _ : IsProbabilityMeasure (outerFeatureMatrixFiberRowMeasure n r) := by
    unfold outerFeatureMatrixFiberRowMeasure
    infer_instance
  have hmap : Measurable (fun rows : Fin n → ℝ × (Fin r → ℝ) ↦
      outerFeatureMatrixFiberFrozenHiddenTaylorCosineQuadraticCenteredDeviation M e f rows) :=
    by
      change Measurable ((fun er :
        ((Finset.univ \ initializationOuterFeatureCoordinates n r :
          Finset (InitializationCoordinate n r)) → ℝ) ×
          (Fin n → ℝ × (Fin r → ℝ)) ↦
          outerFeatureMatrixFiberFrozenHiddenTaylorCosineQuadraticCenteredDeviation
            M er.1 f er.2) ∘ (fun rows ↦ (e, rows)))
      apply Measurable.comp
      · exact measurable_uncurry_outerFeatureMatrixFiberFrozenHiddenTaylorCosineQuadraticCenteredDeviation
          (n := n) (r := r) (M := M) f
      · exact measurable_const.prodMk measurable_id
  rw [initializationFrozenHiddenTaylorCosineQuadraticCenteredConditionalKernel_apply]
  change (Measure.map (fun rows ↦
    outerFeatureMatrixFiberFrozenHiddenTaylorCosineQuadraticCenteredDeviation M e f rows)
      (outerFeatureMatrixFiberRowMeasure n r)).real (Set.Iic (-ε)) ≤ _
  rw [map_measureReal_apply hmap measurableSet_Iic]
  exact
    measureReal_outerFeatureMatrixFiberFrozenHiddenTaylorCosineQuadraticCenteredDeviation_le_neg_le
      e f hB hf hε

end

end MMNNTrain
