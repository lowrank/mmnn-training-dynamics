import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorFiberSineCovarianceMatrixFiniteTest
import MMNNTrain.Initialization.ProbabilityBounds.InitializationParametricConditionalLaw
import MMNNTrain.Initialization.SourceOutput.InitializationSourceHilbertJointMeasurability
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

set_option maxHeartbeats 10000000

/-!
Conditional law of a finite literal frozen sine covariance matrix.

The common non-outer-feature environment is explicit while the full outer
phase/weight row array remains the product fibre.  This carries the finite
sine covariance matrix from fibre concentration to initialization.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

abbrev frozenSineCovarianceEnvironment (n r : ℕ) :=
  (Finset.univ \ initializationOuterFeatureCoordinates n r :
    Finset (InitializationCoordinate n r)) → ℝ

abbrev frozenSineCovarianceOuterRow (r : ℕ) := ℝ × (Fin r → ℝ)

def frozenSineCovarianceRowPick (n r : ℕ) (k : Fin n) :
    frozenSineCovarianceEnvironment n r × (Fin n → frozenSineCovarianceOuterRow r) →
      frozenSineCovarianceEnvironment n r × frozenSineCovarianceOuterRow r :=
  fun er ↦ (er.1, er.2 k)

def frozenCovarianceSineQuadraticRowSummandUncurry (n r M : ℕ)
    (f : Lp ℝ 2 normalizedIntervalMeasure) (k : Fin n) :
    frozenSineCovarianceEnvironment n r × (Fin n → frozenSineCovarianceOuterRow r) → ℝ :=
  (fun ep ↦ outerFeatureMatrixFiberFrozenHiddenTaylorSineQuadraticSummand
    M ep.1 f k ep.2) ∘ frozenSineCovarianceRowPick n r k

def frozenCovarianceSineQuadraticRowSumUncurry (n r M : ℕ)
    (f : Lp ℝ 2 normalizedIntervalMeasure) :
    frozenSineCovarianceEnvironment n r × (Fin n → frozenSineCovarianceOuterRow r) → ℝ :=
  fun er ↦ ∑ k, frozenCovarianceSineQuadraticRowSummandUncurry n r M f k er

private instance : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
  rw [normalizedIntervalMeasure_univ]
  norm_num⟩

private instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

private instance : MeasurableSpace (Lp ℝ 2 normalizedIntervalMeasure) :=
  borel (Lp ℝ 2 normalizedIntervalMeasure)

private instance : BorelSpace (Lp ℝ 2 normalizedIntervalMeasure) := ⟨rfl⟩

/-- A row-local literal sine feature is jointly measurable in the common
environment and one complete outer row. -/
private theorem continuous_uncurry_outerFeatureMatrixFiberFrozenHiddenTaylorSineFeatureL2
    {n r M : ℕ} (k : Fin n) :
    Continuous
      (fun ep : frozenSineCovarianceEnvironment n r × frozenSineCovarianceOuterRow r ↦
        outerFeatureMatrixFiberFrozenHiddenTaylorSineFeatureL2 M ep.1 k ep.2) := by
  have hreassembly : Continuous (fun ep :
      frozenSineCovarianceEnvironment n r × frozenSineCovarianceOuterRow r ↦
      outerFeatureMatrixReassembly n r ep.1 (outerFeatureMatrixConstantRows ep.2)) := by
    exact (continuous_uncurry_outerFeatureMatrixReassembly n r).comp
      (continuous_fst.prodMk (continuous_pi fun _ ↦ continuous_snd))
  have hnonAmplitude : Continuous (fun ep :
      frozenSineCovarianceEnvironment n r × frozenSineCovarianceOuterRow r ↦
      nonAmplitudeEnvironmentTuple n r
        (outerFeatureMatrixReassembly n r ep.1 (outerFeatureMatrixConstantRows ep.2))) :=
    (continuous_nonAmplitudeEnvironmentTuple n r).comp hreassembly
  change Continuous (fun ep : frozenSineCovarianceEnvironment n r × frozenSineCovarianceOuterRow r ↦
    frozenHiddenTaylorConditionalSineFeatureL2 n r M
      (nonAmplitudeEnvironmentTuple n r
        (outerFeatureMatrixReassembly n r ep.1 (outerFeatureMatrixConstantRows ep.2)))
      k)
  have hcont := (continuous_frozenHiddenTaylorConditionalSineSectionL2
    (n := n) (r := r) (M := M) (fun _ ↦ 1) continuous_const k).comp hnonAmplitude
  unfold frozenHiddenTaylorConditionalSineFeatureL2
  convert hcont using 1 <;> rfl

theorem measurable_uncurry_outerFeatureMatrixFiberFrozenHiddenTaylorSineFeatureL2
    {n r M : ℕ} (k : Fin n) :
    Measurable
      (fun ep : frozenSineCovarianceEnvironment n r × frozenSineCovarianceOuterRow r ↦
        outerFeatureMatrixFiberFrozenHiddenTaylorSineFeatureL2 M ep.1 k ep.2) :=
  (continuous_uncurry_outerFeatureMatrixFiberFrozenHiddenTaylorSineFeatureL2 k).measurable

/-- One literal sine covariance summand is jointly measurable in the common
environment and one complete outer row. -/
theorem measurable_uncurry_outerFeatureMatrixFiberFrozenHiddenTaylorSineQuadraticSummand
    {n r M : ℕ} (f : Lp ℝ 2 normalizedIntervalMeasure) (k : Fin n) :
    Measurable
      (fun ep : frozenSineCovarianceEnvironment n r × frozenSineCovarianceOuterRow r ↦
        outerFeatureMatrixFiberFrozenHiddenTaylorSineQuadraticSummand M ep.1 f k ep.2) := by
  unfold outerFeatureMatrixFiberFrozenHiddenTaylorSineQuadraticSummand
  have hfeature :=
    continuous_uncurry_outerFeatureMatrixFiberFrozenHiddenTaylorSineFeatureL2
      (n := n) (r := r) (M := M) k
  have hinner : Continuous (fun ep : frozenSineCovarianceEnvironment n r × frozenSineCovarianceOuterRow r ↦
      inner ℝ f (outerFeatureMatrixFiberFrozenHiddenTaylorSineFeatureL2 M ep.1 k ep.2)) :=
    continuous_const.inner hfeature
  exact measurable_const.mul
    (hinner.measurable.pow_const 2)

/-- The literal sine covariance quadratic row sum is jointly measurable in
the common environment and every complete outer row. -/
private theorem measurable_frozenCovarianceSineQuadraticRowSummandUncurry
    {n r M : ℕ} (f : Lp ℝ 2 normalizedIntervalMeasure) (k : Fin n) :
    Measurable (frozenCovarianceSineQuadraticRowSummandUncurry n r M f k) := by
  unfold frozenCovarianceSineQuadraticRowSummandUncurry
  apply Measurable.comp
  · exact measurable_uncurry_outerFeatureMatrixFiberFrozenHiddenTaylorSineQuadraticSummand
      (n := n) (r := r) (M := M) f k
  · change Measurable (fun er : frozenSineCovarianceEnvironment n r ×
      (Fin n → frozenSineCovarianceOuterRow r) ↦ (er.1, er.2 k))
    exact measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd)

theorem measurable_uncurry_outerFeatureMatrixFiberFrozenHiddenTaylorSineQuadraticRowSum
    {n r M : ℕ} (f : Lp ℝ 2 normalizedIntervalMeasure) :
    Measurable (frozenCovarianceSineQuadraticRowSumUncurry n r M f) := by
  unfold frozenCovarianceSineQuadraticRowSumUncurry
  apply Finset.measurable_sum
  intro k _
  exact measurable_frozenCovarianceSineQuadraticRowSummandUncurry
    (n := n) (r := r) (M := M) f k

/-- The exact product-fibre mean of the literal sine covariance quadratic
form is measurable in the common environment. -/
theorem measurable_outerFeatureMatrixFiberFrozenHiddenTaylorSineQuadraticMean
    {n r M : ℕ} (f : Lp ℝ 2 normalizedIntervalMeasure) :
    Measurable (fun e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ ↦
      outerFeatureMatrixFiberFrozenHiddenTaylorSineQuadraticMean M e f) := by
  let _ : ∀ k : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let _ : IsFiniteMeasure (outerFeatureMatrixFiberRowMeasure n r) := by
    unfold outerFeatureMatrixFiberRowMeasure
    infer_instance
  unfold outerFeatureMatrixFiberFrozenHiddenTaylorSineQuadraticMean
  exact (measurable_uncurry_outerFeatureMatrixFiberFrozenHiddenTaylorSineQuadraticRowSum
    (n := n) (r := r) (M := M) f).stronglyMeasurable.integral_prod_right'.measurable

/-- The centered literal sine covariance statistic is jointly measurable in
the common environment and the complete outer-row array. -/
theorem measurable_uncurry_outerFeatureMatrixFiberFrozenHiddenTaylorSineQuadraticCenteredDeviation
    {n r M : ℕ} (f : Lp ℝ 2 normalizedIntervalMeasure) :
    Measurable
      (fun er : ((Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) × (Fin n → ℝ × (Fin r → ℝ)) ↦
        outerFeatureMatrixFiberFrozenHiddenTaylorSineQuadraticCenteredDeviation M er.1 f
          er.2) := by
  unfold outerFeatureMatrixFiberFrozenHiddenTaylorSineQuadraticCenteredDeviation
  exact (measurable_uncurry_outerFeatureMatrixFiberFrozenHiddenTaylorSineQuadraticRowSum
    (n := n) (r := r) (M := M) f).sub
    ((measurable_outerFeatureMatrixFiberFrozenHiddenTaylorSineQuadraticMean
      (n := n) (r := r) (M := M) f).comp
      measurable_fst)

/-- A centered bilinear frozen sine covariance entry is jointly measurable in
the common environment and the complete outer-row array. -/
theorem measurable_uncurry_outerFeatureMatrixFiberFrozenHiddenTaylorSineBilinearCenteredDeviation
    {n r M : ℕ} (f g : Lp ℝ 2 normalizedIntervalMeasure) :
    Measurable
      (fun er : ((Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) × (Fin n → ℝ × (Fin r → ℝ)) ↦
        outerFeatureMatrixFiberFrozenHiddenTaylorSineBilinearCenteredDeviation M er.1 f g
          er.2) := by
  unfold outerFeatureMatrixFiberFrozenHiddenTaylorSineBilinearCenteredDeviation
  exact
    ((measurable_uncurry_outerFeatureMatrixFiberFrozenHiddenTaylorSineQuadraticCenteredDeviation
      (f + g)).sub
      (measurable_uncurry_outerFeatureMatrixFiberFrozenHiddenTaylorSineQuadraticCenteredDeviation
        (f - g))).div measurable_const

/-- The finite centered sine covariance matrix is jointly measurable in the
common environment and the complete outer-row array. -/
theorem measurable_uncurry_outerFeatureMatrixFiberFrozenHiddenTaylorSineCenteredCovarianceMatrix
    {n r M : ℕ} {ι : Type*} [Fintype ι]
    (tests : ι → Lp ℝ 2 normalizedIntervalMeasure) :
    Measurable
      (fun er : ((Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) × (Fin n → ℝ × (Fin r → ℝ)) ↦
        outerFeatureMatrixFiberFrozenHiddenTaylorSineCenteredCovarianceMatrix M er.1 tests
          er.2) := by
  unfold outerFeatureMatrixFiberFrozenHiddenTaylorSineCenteredCovarianceMatrix
  exact measurable_pi_lambda _ fun i ↦ measurable_pi_lambda _ fun j ↦
    measurable_uncurry_outerFeatureMatrixFiberFrozenHiddenTaylorSineBilinearCenteredDeviation
      (tests i) (tests j)

/-- The common-environment conditional kernel of a finite centered literal
frozen sine covariance matrix. -/
def initializationFrozenHiddenTaylorSineCenteredCovarianceMatrixConditionalKernel
    {ι : Type*} [Fintype ι]
    (n r M : ℕ) (tests : ι → Lp ℝ 2 normalizedIntervalMeasure) :
    Kernel ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) (Matrix ι ι ℝ) :=
  ((Kernel.id ×ₖ Kernel.const
    ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (outerFeatureMatrixFiberRowMeasure n r)).map
    (fun er ↦ outerFeatureMatrixFiberFrozenHiddenTaylorSineCenteredCovarianceMatrix
      M er.1 tests er.2))

/-- The finite sine covariance-matrix kernel evaluates to the exact
complete-row product-fibre law at each fixed common environment. -/
theorem initializationFrozenHiddenTaylorSineCenteredCovarianceMatrixConditionalKernel_apply
    {ι : Type*} [Fintype ι]
    (n r M : ℕ) (tests : ι → Lp ℝ 2 normalizedIntervalMeasure)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) :
    initializationFrozenHiddenTaylorSineCenteredCovarianceMatrixConditionalKernel n r M tests e =
      (outerFeatureMatrixFiberRowMeasure n r).map
        (fun rows ↦ outerFeatureMatrixFiberFrozenHiddenTaylorSineCenteredCovarianceMatrix
          M e tests rows) := by
  let _ : ∀ k : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let _ : IsProbabilityMeasure (outerFeatureMatrixFiberRowMeasure n r) := by
    unfold outerFeatureMatrixFiberRowMeasure
    infer_instance
  unfold initializationFrozenHiddenTaylorSineCenteredCovarianceMatrixConditionalKernel
  rw [Kernel.map_apply _
    (measurable_uncurry_outerFeatureMatrixFiberFrozenHiddenTaylorSineCenteredCovarianceMatrix
      tests), Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod]
  have hmk : Measurable (Prod.mk e : (Fin n → ℝ × (Fin r → ℝ)) →
      ((Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) × (Fin n → ℝ × (Fin r → ℝ))) :=
    measurable_const.prodMk measurable_id
  rw [Measure.map_map
    (measurable_uncurry_outerFeatureMatrixFiberFrozenHiddenTaylorSineCenteredCovarianceMatrix
      tests) hmk]
  rfl

/-- The finite literal sine covariance-matrix conditional kernel is Markov. -/
theorem
    initializationFrozenHiddenTaylorSineCenteredCovarianceMatrixConditionalKernel_isMarkovKernel
    {ι : Type*} [Fintype ι]
    (n r M : ℕ) (tests : ι → Lp ℝ 2 normalizedIntervalMeasure) :
    IsMarkovKernel
      (initializationFrozenHiddenTaylorSineCenteredCovarianceMatrixConditionalKernel
        n r M tests) := by
  let _ : ∀ k : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let _ : IsProbabilityMeasure (outerFeatureMatrixFiberRowMeasure n r) := by
    unfold outerFeatureMatrixFiberRowMeasure
    infer_instance
  unfold initializationFrozenHiddenTaylorSineCenteredCovarianceMatrixConditionalKernel
  exact Kernel.IsMarkovKernel.map _
    (measurable_uncurry_outerFeatureMatrixFiberFrozenHiddenTaylorSineCenteredCovarianceMatrix
      tests)

/-- At initialization, a finite centered literal frozen sine covariance matrix
has its exact common-environment complete-row product conditional law. -/
theorem initialization_frozenHiddenTaylorSineCenteredCovarianceMatrix_hasCondDistrib
    {ι : Type*} [Fintype ι]
    (n r M : ℕ) (tests : ι → Lp ℝ 2 normalizedIntervalMeasure) :
    HasCondDistrib
      (fun z : InitializationCoordinate n r → ℝ ↦
        outerFeatureMatrixFiberFrozenHiddenTaylorSineCenteredCovarianceMatrix M
          (outerFeatureMatrixEnvironmentTuple n r z) tests
          (initializationOuterFeatureMatrix n r z))
      (outerFeatureMatrixEnvironmentTuple n r)
      (initializationFrozenHiddenTaylorSineCenteredCovarianceMatrixConditionalKernel
        n r M tests)
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) := by
  unfold initializationFrozenHiddenTaylorSineCenteredCovarianceMatrixConditionalKernel
  unfold outerFeatureMatrixFiberRowMeasure
  rw [← initialization_outerFeatureMatrix_map_eq_pi_rowPair n r]
  exact IndepFun.hasCondDistrib_parametric_map
    (initialization_outerFeatureMatrix_indepFun_environment n r)
    (by
      unfold outerFeatureMatrixEnvironmentTuple
      exact measurable_pi_lambda _ fun q ↦
        measurable_pi_apply (q : InitializationCoordinate n r))
    (measurable_initializationOuterFeatureMatrix n r)
    (fun er ↦ outerFeatureMatrixFiberFrozenHiddenTaylorSineCenteredCovarianceMatrix
      M er.1 tests er.2)
    (measurable_uncurry_outerFeatureMatrixFiberFrozenHiddenTaylorSineCenteredCovarianceMatrix
      tests)

end

end MMNNTrain
