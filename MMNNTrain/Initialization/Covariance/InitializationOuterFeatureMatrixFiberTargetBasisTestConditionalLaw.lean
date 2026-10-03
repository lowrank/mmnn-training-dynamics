import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberTargetBasisTestHoeffding
import MMNNTrain.Initialization.ProbabilityBounds.InitializationParametricConditionalLaw
import Mathlib.Analysis.Matrix.MeasurableSpace

/-!
The complete-row conditional law of the bounded actual target-basis test
Gram centered by its exact fiber mean.  This contains no Taylor truncation,
outer-weight good event, or deterministic comparison: boundedness of the
actual row summands gives an everywhere-defined conditional statistic.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

namespace RealTrigPolynomial

private theorem measurable_uncurry_outerFeatureMatrixFiberRowTargetBasisTestCoefficient
    {n r : ℕ} (target : RealTrigPolynomial) (i : Fin 2) (k : Fin n) :
    Measurable
      (fun p : ((Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) × (ℝ × (Fin r → ℝ)) ↦
        outerFeatureMatrixFiberRowTestCoefficient p.1 k p.2
          (target.centeredTargetL2BasisRepresentative i)) := by
  let _ : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
    rw [normalizedIntervalMeasure_univ]
    norm_num⟩
  have hphase : Measurable
      (fun q : (((Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) × (ℝ × (Fin r → ℝ))) × ℝ ↦
        q.1.2.1 + outerFeatureMatrixRowPhaseOffset q.1.1 k q.1.2.2 q.2) := by
    unfold outerFeatureMatrixRowPhaseOffset
    fun_prop
  have hmeas : Measurable
      (fun q : (((Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) × (ℝ × (Fin r → ℝ))) × ℝ ↦
        Real.sin (q.1.2.1 + outerFeatureMatrixRowPhaseOffset q.1.1 k q.1.2.2 q.2) *
          target.centeredTargetL2BasisRepresentative i q.2) := by
    exact hphase.sin.mul
      ((target.measurable_centeredTargetL2BasisRepresentative i).comp measurable_snd)
  unfold outerFeatureMatrixFiberRowTestCoefficient
  exact hmeas.stronglyMeasurable.integral_prod_right'.measurable

/-- One bounded actual target-test Gram summand is jointly measurable in its
common environment and its complete phase/weight row. -/
theorem measurable_uncurry_outerFeatureMatrixFiberTargetBasisTestGramEntrySummand
    {n r : ℕ} (target : RealTrigPolynomial) (i j : Fin 2) (k : Fin n) :
    Measurable
      (fun p : ((Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) × (ℝ × (Fin r → ℝ)) ↦
        target.outerFeatureMatrixFiberTargetBasisTestGramEntrySummand p.1 i j k p.2) := by
  unfold outerFeatureMatrixFiberTargetBasisTestGramEntrySummand
  exact (measurable_const.mul
    (measurable_uncurry_outerFeatureMatrixFiberRowTargetBasisTestCoefficient target i k)).mul
      (measurable_const.mul
        (measurable_uncurry_outerFeatureMatrixFiberRowTargetBasisTestCoefficient target j k))

/-- The row-local bounded target-test summand as an observable of the entire
complete-row array. -/
def outerFeatureMatrixFiberTargetBasisTestGramEntryRowSummandUncurry
    {n r : ℕ} (target : RealTrigPolynomial) (i j : Fin 2) (k : Fin n) :
    ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) × (Fin n → ℝ × (Fin r → ℝ)) → ℝ :=
  (fun p ↦ target.outerFeatureMatrixFiberTargetBasisTestGramEntrySummand p.1 i j k p.2) ∘
    fun p ↦ (p.1, p.2 k)

/-- The array-level row-local bounded target-test summand is measurable. -/
theorem measurable_outerFeatureMatrixFiberTargetBasisTestGramEntryRowSummandUncurry
    {n r : ℕ} (target : RealTrigPolynomial) (i j : Fin 2) (k : Fin n) :
    Measurable (target.outerFeatureMatrixFiberTargetBasisTestGramEntryRowSummandUncurry
      (n := n) (r := r) i j k) := by
  unfold outerFeatureMatrixFiberTargetBasisTestGramEntryRowSummandUncurry
  apply Measurable.comp
  · exact measurable_uncurry_outerFeatureMatrixFiberTargetBasisTestGramEntrySummand
      target i j k
  · exact measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd)

/-- The bounded target-test row sum on the product of the common environment
and all complete outer rows. -/
def outerFeatureMatrixFiberTargetBasisTestGramEntryRowSumUncurry
    {n r : ℕ} (target : RealTrigPolynomial) (i j : Fin 2) :
    ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) × (Fin n → ℝ × (Fin r → ℝ)) → ℝ :=
  fun p ↦ ∑ k,
    target.outerFeatureMatrixFiberTargetBasisTestGramEntryRowSummandUncurry
      (n := n) (r := r) i j k p

/-- The uncurried bounded target-test row sum is measurable. -/
theorem measurable_outerFeatureMatrixFiberTargetBasisTestGramEntryRowSumUncurry
    {n r : ℕ} (target : RealTrigPolynomial) (i j : Fin 2) :
    Measurable (target.outerFeatureMatrixFiberTargetBasisTestGramEntryRowSumUncurry
      (n := n) (r := r) i j) := by
  unfold outerFeatureMatrixFiberTargetBasisTestGramEntryRowSumUncurry
  apply Finset.measurable_sum
  intro k _
  exact measurable_outerFeatureMatrixFiberTargetBasisTestGramEntryRowSummandUncurry
    target i j k

/-- The literal bounded target-test row sum is jointly measurable in its
common environment and all complete outer rows. -/
theorem measurable_uncurry_outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum
    {n r : ℕ} (target : RealTrigPolynomial) (i j : Fin 2) :
    Measurable
      (fun p : ((Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) × (Fin n → ℝ × (Fin r → ℝ)) ↦
        target.outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum p.1 p.2 i j) := by
  change Measurable (target.outerFeatureMatrixFiberTargetBasisTestGramEntryRowSumUncurry
    (n := n) (r := r) i j)
  exact measurable_outerFeatureMatrixFiberTargetBasisTestGramEntryRowSumUncurry target i j

/-- The exact product-fiber mean of the bounded target-test row sum is
measurable in the common environment. -/
theorem measurable_outerFeatureMatrixFiberTargetBasisTestGramEntryMean
    {n r : ℕ} (target : RealTrigPolynomial) (i j : Fin 2) :
    Measurable (fun e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ ↦
      target.outerFeatureMatrixFiberTargetBasisTestGramEntryMean e i j) := by
  let _ : ∀ k : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let _ : IsFiniteMeasure (outerFeatureMatrixFiberRowMeasure n r) := by
    unfold outerFeatureMatrixFiberRowMeasure
    infer_instance
  unfold outerFeatureMatrixFiberTargetBasisTestGramEntryMean
  exact (measurable_uncurry_outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum
    target i j).stronglyMeasurable.integral_prod_right'.measurable

/-- The actual bounded target-test row sum, centered by its exact measurable
fiber mean, on the common-environment/complete-row product. -/
def outerFeatureMatrixFiberTargetBasisTestCenteredDeviationUncurry
    {n r : ℕ} (target : RealTrigPolynomial) (i j : Fin 2) :
    ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) × (Fin n → ℝ × (Fin r → ℝ)) → ℝ :=
  fun p ↦ target.outerFeatureMatrixFiberTargetBasisTestGramEntryRowSumUncurry
    (n := n) (r := r) i j p - target.outerFeatureMatrixFiberTargetBasisTestGramEntryMean p.1 i j

/-- The centered bounded target-test scalar observable is jointly measurable. -/
theorem measurable_outerFeatureMatrixFiberTargetBasisTestCenteredDeviationUncurry
    {n r : ℕ} (target : RealTrigPolynomial) (i j : Fin 2) :
    Measurable (target.outerFeatureMatrixFiberTargetBasisTestCenteredDeviationUncurry
      (n := n) (r := r) i j) := by
  unfold outerFeatureMatrixFiberTargetBasisTestCenteredDeviationUncurry
  exact (measurable_outerFeatureMatrixFiberTargetBasisTestGramEntryRowSumUncurry
    target i j).sub
      ((measurable_outerFeatureMatrixFiberTargetBasisTestGramEntryMean target i j).comp
        measurable_fst)

/-- The bounded actual target-test Gram, centered entrywise by its exact
fiber-mean matrix. -/
def outerFeatureMatrixFiberTargetBasisTestCenteredMatrixUncurry
    {n r : ℕ} (target : RealTrigPolynomial) :
    ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) × (Fin n → ℝ × (Fin r → ℝ)) →
      Matrix (Fin 2) (Fin 2) ℝ :=
  fun p i j ↦ target.outerFeatureMatrixFiberTargetBasisTestCenteredDeviationUncurry
    (n := n) (r := r) i j p

/-- The centered bounded target-test matrix observable is jointly measurable. -/
theorem measurable_outerFeatureMatrixFiberTargetBasisTestCenteredMatrixUncurry
    {n r : ℕ} (target : RealTrigPolynomial) :
    Measurable (target.outerFeatureMatrixFiberTargetBasisTestCenteredMatrixUncurry
      (n := n) (r := r)) := by
  unfold outerFeatureMatrixFiberTargetBasisTestCenteredMatrixUncurry
  exact measurable_pi_lambda _ fun i ↦ measurable_pi_lambda _ fun j ↦
    measurable_outerFeatureMatrixFiberTargetBasisTestCenteredDeviationUncurry target i j

/-- The complete-row conditional kernel of the bounded actual target-test
Gram centered by the exact measurable fiber mean. -/
def initializationOuterFeatureMatrixFiberTargetBasisTestCenteredMatrixConditionalKernel
    (n r : ℕ) (target : RealTrigPolynomial) :
    Kernel ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) (Matrix (Fin 2) (Fin 2) ℝ) :=
  ((Kernel.id ×ₖ Kernel.const
    ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (outerFeatureMatrixFiberRowMeasure n r)).map
    (target.outerFeatureMatrixFiberTargetBasisTestCenteredMatrixUncurry (n := n) (r := r)))

/-- Evaluating the centered bounded target-test conditional kernel fixes the
common environment and maps the exact product law of all complete outer rows. -/
theorem initialization_outerFeatureMatrixFiberTargetBasisTestCenteredMatrixKernel_apply
    (n r : ℕ) (target : RealTrigPolynomial)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) :
    initializationOuterFeatureMatrixFiberTargetBasisTestCenteredMatrixConditionalKernel
      n r target e =
      (outerFeatureMatrixFiberRowMeasure n r).map
        (fun rows ↦ target.outerFeatureMatrixFiberTargetBasisTestCenteredMatrixUncurry
          (e, rows)) := by
  let _ : ∀ k : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let _ : IsProbabilityMeasure (outerFeatureMatrixFiberRowMeasure n r) := by
    unfold outerFeatureMatrixFiberRowMeasure
    infer_instance
  unfold initializationOuterFeatureMatrixFiberTargetBasisTestCenteredMatrixConditionalKernel
  rw [Kernel.map_apply _
    (measurable_outerFeatureMatrixFiberTargetBasisTestCenteredMatrixUncurry target),
    Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod]
  have hmk : Measurable (Prod.mk e : (Fin n → ℝ × (Fin r → ℝ)) →
      ((Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) × (Fin n → ℝ × (Fin r → ℝ))) :=
    measurable_const.prodMk measurable_id
  rw [Measure.map_map
    (measurable_outerFeatureMatrixFiberTargetBasisTestCenteredMatrixUncurry target) hmk]
  rfl

/-- The centered bounded target-test conditional kernel is Markov. -/
theorem initialization_outerFeatureMatrixFiberTargetBasisTestCenteredMatrix_isMarkovKernel
    (n r : ℕ) (target : RealTrigPolynomial) :
    IsMarkovKernel
      (initializationOuterFeatureMatrixFiberTargetBasisTestCenteredMatrixConditionalKernel
        n r target) := by
  let _ : ∀ k : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let _ : IsProbabilityMeasure (outerFeatureMatrixFiberRowMeasure n r) := by
    unfold outerFeatureMatrixFiberRowMeasure
    infer_instance
  unfold initializationOuterFeatureMatrixFiberTargetBasisTestCenteredMatrixConditionalKernel
  exact Kernel.IsMarkovKernel.map _
    (measurable_outerFeatureMatrixFiberTargetBasisTestCenteredMatrixUncurry target)

/-- The initialized bounded actual target-test matrix, centered by its exact
fiber mean, has the literal complete-row product conditional law. -/
theorem initialization_outerFeatureMatrixFiberTargetBasisTestCenteredMatrix_hasCondDistrib
    (n r : ℕ) (target : RealTrigPolynomial) :
    HasCondDistrib
      (fun z : InitializationCoordinate n r → ℝ ↦
        target.outerFeatureMatrixFiberTargetBasisTestCenteredMatrixUncurry
          (outerFeatureMatrixEnvironmentTuple n r z, initializationOuterFeatureMatrix n r z))
      (outerFeatureMatrixEnvironmentTuple n r)
      (initializationOuterFeatureMatrixFiberTargetBasisTestCenteredMatrixConditionalKernel
        n r target)
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) := by
  unfold initializationOuterFeatureMatrixFiberTargetBasisTestCenteredMatrixConditionalKernel
  unfold outerFeatureMatrixFiberRowMeasure
  rw [← initialization_outerFeatureMatrix_map_eq_pi_rowPair n r]
  exact IndepFun.hasCondDistrib_parametric_map
    (initialization_outerFeatureMatrix_indepFun_environment n r)
    (by
      unfold outerFeatureMatrixEnvironmentTuple
      exact measurable_pi_lambda _
        (fun q ↦ measurable_pi_apply (q : InitializationCoordinate n r)))
    (measurable_initializationOuterFeatureMatrix n r)
    (target.outerFeatureMatrixFiberTargetBasisTestCenteredMatrixUncurry)
    (measurable_outerFeatureMatrixFiberTargetBasisTestCenteredMatrixUncurry target)

end RealTrigPolynomial

end

end MMNNTrain
