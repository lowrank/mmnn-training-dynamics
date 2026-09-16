import MMNNTrain.InitializationOuterFeatureMatrixFiberDirectTaylorTruncation
import MMNNTrain.InitializationParametricConditionalLaw
import Mathlib.Analysis.Matrix.MeasurableSpace

/-!
The complete-row conditional law of a row-truncated direct-Taylor Gram entry.

The row-good set is fixed independently of the common environment.  Thus the
truncated row sum is jointly measurable and the initialized statistic has the
literal product-row conditional law below.  This does not identify its fiber
mean with a deterministic positive reference.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

namespace RealTrigPolynomial

/-- The row-local truncated summand is jointly measurable in the common
environment and its complete phase/weight row. -/
theorem measurable_uncurry_outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedSummand
    {n r : ℕ} (target : RealTrigPolynomial) (M : ℕ) (i j : Fin 2) (k : Fin n)
    (good : Set (ℝ × (Fin r → ℝ))) (hgood : MeasurableSet good) :
    Measurable
      (fun p : ((Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) × (ℝ × (Fin r → ℝ)) ↦
        target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedSummand
          p.1 M i j k good p.2) := by
  unfold outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedSummand
  have hsummand : Measurable
      (fun p : ((Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) × (ℝ × (Fin r → ℝ)) ↦
        target.outerFeatureMatrixFiberDirectTaylorGramEntrySummand p.1 M i j k p.2) := by
    exact (measurable_const.mul
      (measurable_uncurry_outerFeatureMatrixFiberDirectTaylorCorrelation target M i k)).mul
      (measurable_const.mul
        (measurable_uncurry_outerFeatureMatrixFiberDirectTaylorCorrelation target M j k))
  exact hsummand.indicator (hgood.preimage measurable_snd)

/-- The row-local truncated summand, viewed on an entire complete-row array. -/
def outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedRowSummandUncurry
    {n r : ℕ} (target : RealTrigPolynomial) (M : ℕ) (i j : Fin 2)
    (good : Set (ℝ × (Fin r → ℝ))) (k : Fin n) :
    ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) × (Fin n → ℝ × (Fin r → ℝ)) → ℝ :=
  (fun p ↦ target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedSummand
    p.1 M i j k good p.2) ∘ fun p ↦ (p.1, p.2 k)

/-- The array-level row-local truncated summand is measurable. -/
theorem measurable_outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedRowSummandUncurry
    {n r : ℕ} (target : RealTrigPolynomial) (M : ℕ) (i j : Fin 2)
    (good : Set (ℝ × (Fin r → ℝ))) (hgood : MeasurableSet good) (k : Fin n) :
    Measurable (target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedRowSummandUncurry
      (n := n) M i j good k) := by
  unfold outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedRowSummandUncurry
  apply Measurable.comp
  · exact measurable_uncurry_outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedSummand
      target M i j k good hgood
  · exact measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd)

/-- The direct-Taylor row-truncated sum, written as a function on the product
of its common environment and complete outer row array. -/
def outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedRowSumUncurry
    {n r : ℕ} (target : RealTrigPolynomial) (M : ℕ) (i j : Fin 2)
    (good : Set (ℝ × (Fin r → ℝ))) :
    ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) × (Fin n → ℝ × (Fin r → ℝ)) → ℝ :=
  fun p ↦ ∑ k, target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedRowSummandUncurry
    (n := n) M i j good k p

/-- The uncurried row-truncated sum is measurable. -/
theorem measurable_outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedRowSumUncurry
    {n r : ℕ} (target : RealTrigPolynomial) (M : ℕ) (i j : Fin 2)
    (good : Set (ℝ × (Fin r → ℝ))) (hgood : MeasurableSet good) :
    Measurable (target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedRowSumUncurry
      (n := n) M i j good) := by
  unfold outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedRowSumUncurry
  apply Finset.measurable_sum
  intro k _
  exact measurable_outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedRowSummandUncurry
    target M i j good hgood k

/-- The complete row-truncated direct-Taylor Gram sum is jointly measurable
in the common environment and all complete outer rows. -/
theorem measurable_uncurry_outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedRowSum
    {n r : ℕ} (target : RealTrigPolynomial) (M : ℕ) (i j : Fin 2)
    (good : Set (ℝ × (Fin r → ℝ))) (hgood : MeasurableSet good) :
    Measurable
      (fun p : ((Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) × (Fin n → ℝ × (Fin r → ℝ)) ↦
        target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedRowSum
          p.1 M good p.2 i j) := by
  change Measurable (target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedRowSumUncurry
    (n := n) M i j good)
  exact measurable_outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedRowSumUncurry
    target M i j good hgood

/-- The exact product-fiber mean of the truncated direct-Taylor row sum is
measurable in the common environment. -/
theorem measurable_outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedMean
    {n r : ℕ} (target : RealTrigPolynomial) (M : ℕ) (i j : Fin 2)
    (good : Set (ℝ × (Fin r → ℝ))) (hgood : MeasurableSet good) :
    Measurable (fun e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ ↦
      target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedMean e M good i j) := by
  let _ : ∀ k : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let _ : IsFiniteMeasure (outerFeatureMatrixFiberRowMeasure n r) := by
    unfold outerFeatureMatrixFiberRowMeasure
    infer_instance
  unfold outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedMean
  exact (measurable_uncurry_outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedRowSum
    target M i j good hgood).stronglyMeasurable.integral_prod_right'.measurable

/-- The untruncated row-local summand is jointly measurable in its common
environment and complete phase/weight row. -/
theorem measurable_uncurry_outerFeatureMatrixFiberDirectTaylorGramEntrySummand
    {n r : ℕ} (target : RealTrigPolynomial) (M : ℕ) (i j : Fin 2) (k : Fin n) :
    Measurable
      (fun p : ((Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) × (ℝ × (Fin r → ℝ)) ↦
        target.outerFeatureMatrixFiberDirectTaylorGramEntrySummand p.1 M i j k p.2) := by
  exact (measurable_const.mul
    (measurable_uncurry_outerFeatureMatrixFiberDirectTaylorCorrelation target M i k)).mul
    (measurable_const.mul
      (measurable_uncurry_outerFeatureMatrixFiberDirectTaylorCorrelation target M j k))

/-- The untruncated row-local summand, viewed on an entire complete-row
array. -/
def outerFeatureMatrixFiberDirectTaylorGramEntryRowSummandUncurry
    {n r : ℕ} (target : RealTrigPolynomial) (M : ℕ) (i j : Fin 2) (k : Fin n) :
    ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) × (Fin n → ℝ × (Fin r → ℝ)) → ℝ :=
  (fun p ↦ target.outerFeatureMatrixFiberDirectTaylorGramEntrySummand p.1 M i j k p.2) ∘
    fun p ↦ (p.1, p.2 k)

/-- The array-level untruncated row-local summand is measurable. -/
theorem measurable_outerFeatureMatrixFiberDirectTaylorGramEntryRowSummandUncurry
    {n r : ℕ} (target : RealTrigPolynomial) (M : ℕ) (i j : Fin 2) (k : Fin n) :
    Measurable (target.outerFeatureMatrixFiberDirectTaylorGramEntryRowSummandUncurry
      (n := n) (r := r) M i j k) := by
  unfold outerFeatureMatrixFiberDirectTaylorGramEntryRowSummandUncurry
  apply Measurable.comp
  · exact measurable_uncurry_outerFeatureMatrixFiberDirectTaylorGramEntrySummand
      target M i j k
  · exact measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd)

/-- The untruncated direct-Taylor row sum on the product of the common
environment and the complete outer row array. -/
def outerFeatureMatrixFiberDirectTaylorGramEntryRowSumUncurry
    {n r : ℕ} (target : RealTrigPolynomial) (M : ℕ) (i j : Fin 2) :
    ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) × (Fin n → ℝ × (Fin r → ℝ)) → ℝ :=
  fun p ↦ ∑ k, target.outerFeatureMatrixFiberDirectTaylorGramEntryRowSummandUncurry
    (n := n) (r := r) M i j k p

/-- The uncurried untruncated row sum is measurable. -/
theorem measurable_outerFeatureMatrixFiberDirectTaylorGramEntryRowSumUncurry
    {n r : ℕ} (target : RealTrigPolynomial) (M : ℕ) (i j : Fin 2) :
    Measurable (target.outerFeatureMatrixFiberDirectTaylorGramEntryRowSumUncurry
      (n := n) (r := r) M i j) := by
  unfold outerFeatureMatrixFiberDirectTaylorGramEntryRowSumUncurry
  apply Finset.measurable_sum
  intro k _
  exact measurable_outerFeatureMatrixFiberDirectTaylorGramEntryRowSummandUncurry
    target M i j k

/-- The literal untruncated direct-Taylor row sum is jointly measurable. -/
theorem measurable_uncurry_outerFeatureMatrixFiberDirectTaylorGramEntryRowSum
    {n r : ℕ} (target : RealTrigPolynomial) (M : ℕ) (i j : Fin 2) :
    Measurable
      (fun p : ((Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) × (Fin n → ℝ × (Fin r → ℝ)) ↦
        target.outerFeatureMatrixFiberDirectTaylorGramEntryRowSum p.1 M p.2 i j) := by
  change Measurable (target.outerFeatureMatrixFiberDirectTaylorGramEntryRowSumUncurry
    (n := n) (r := r) M i j)
  exact measurable_outerFeatureMatrixFiberDirectTaylorGramEntryRowSumUncurry target M i j

/-- The raw direct-Taylor row sum centered by its measurable truncated
product-fiber mean, on the common-environment/row product. -/
def outerFeatureMatrixFiberDirectTaylorRawTruncatedCenteredDeviationUncurry
    {n r : ℕ} (target : RealTrigPolynomial) (M : ℕ) (i j : Fin 2)
    (good : Set (ℝ × (Fin r → ℝ))) :
    ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) × (Fin n → ℝ × (Fin r → ℝ)) → ℝ :=
  fun p ↦ target.outerFeatureMatrixFiberDirectTaylorGramEntryRowSumUncurry
    (n := n) (r := r) M i j p -
      target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedMean p.1 M good i j

/-- The raw-minus-truncated-mean scalar observable is jointly measurable. -/
theorem measurable_outerFeatureMatrixFiberDirectTaylorRawTruncatedCenteredDeviationUncurry
    {n r : ℕ} (target : RealTrigPolynomial) (M : ℕ) (i j : Fin 2)
    (good : Set (ℝ × (Fin r → ℝ))) (hgood : MeasurableSet good) :
    Measurable (target.outerFeatureMatrixFiberDirectTaylorRawTruncatedCenteredDeviationUncurry
      (n := n) (r := r) M i j good) := by
  unfold outerFeatureMatrixFiberDirectTaylorRawTruncatedCenteredDeviationUncurry
  exact (measurable_outerFeatureMatrixFiberDirectTaylorGramEntryRowSumUncurry
    target M i j).sub
      ((measurable_outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedMean
        target M i j good hgood).comp measurable_fst)

/-- The product-row conditional kernel of a raw direct-Taylor entry centered
by its measurable truncated fiber mean. -/
def initializationOuterFeatureMatrixFiberDirectTaylorRawTruncatedCenteredConditionalKernel
    (n r : ℕ) (target : RealTrigPolynomial) (M : ℕ)
    (good : Set (ℝ × (Fin r → ℝ))) (i j : Fin 2) :
    Kernel ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) ℝ :=
  ((Kernel.id ×ₖ Kernel.const
    ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (outerFeatureMatrixFiberRowMeasure n r)).map
    (target.outerFeatureMatrixFiberDirectTaylorRawTruncatedCenteredDeviationUncurry
      (n := n) (r := r) M i j good))

/-- The raw-minus-truncated-mean conditional kernel is Markov. -/
theorem initialization_outerFeatureMatrixFiberDirectTaylorRawTruncatedCentered_isMarkovKernel
    (n r : ℕ) (target : RealTrigPolynomial) (M : ℕ)
    (good : Set (ℝ × (Fin r → ℝ))) (hgood : MeasurableSet good) (i j : Fin 2) :
    IsMarkovKernel
      (initializationOuterFeatureMatrixFiberDirectTaylorRawTruncatedCenteredConditionalKernel
        n r target M good i j) := by
  let _ : ∀ k : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let _ : IsProbabilityMeasure (outerFeatureMatrixFiberRowMeasure n r) := by
    unfold outerFeatureMatrixFiberRowMeasure
    infer_instance
  unfold initializationOuterFeatureMatrixFiberDirectTaylorRawTruncatedCenteredConditionalKernel
  exact Kernel.IsMarkovKernel.map _
    (measurable_outerFeatureMatrixFiberDirectTaylorRawTruncatedCenteredDeviationUncurry
      target M i j good hgood)

/-- The initialized raw direct-Taylor entry, centered by its truncated fiber
mean, has the exact complete-row product conditional law. -/
theorem initialization_outerFeatureMatrixFiberDirectTaylorRawTruncatedCentered_hasCondDistrib
    (n r : ℕ) (target : RealTrigPolynomial) (M : ℕ)
    (good : Set (ℝ × (Fin r → ℝ))) (hgood : MeasurableSet good) (i j : Fin 2) :
    HasCondDistrib
      (fun z : InitializationCoordinate n r → ℝ ↦
        target.outerFeatureMatrixFiberDirectTaylorRawTruncatedCenteredDeviationUncurry
          M i j good (outerFeatureMatrixEnvironmentTuple n r z,
            initializationOuterFeatureMatrix n r z))
      (outerFeatureMatrixEnvironmentTuple n r)
      (initializationOuterFeatureMatrixFiberDirectTaylorRawTruncatedCenteredConditionalKernel
        n r target M good i j)
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) := by
  unfold initializationOuterFeatureMatrixFiberDirectTaylorRawTruncatedCenteredConditionalKernel
  unfold outerFeatureMatrixFiberRowMeasure
  rw [← initialization_outerFeatureMatrix_map_eq_pi_rowPair n r]
  exact IndepFun.hasCondDistrib_parametric_map
    (initialization_outerFeatureMatrix_indepFun_environment n r)
    (by
      unfold outerFeatureMatrixEnvironmentTuple
      exact measurable_pi_lambda _
        (fun q ↦ measurable_pi_apply (q : InitializationCoordinate n r)))
    (measurable_initializationOuterFeatureMatrix n r)
    (target.outerFeatureMatrixFiberDirectTaylorRawTruncatedCenteredDeviationUncurry
      M i j good)
    (measurable_outerFeatureMatrixFiberDirectTaylorRawTruncatedCenteredDeviationUncurry
      target M i j good hgood)

/-- The two-by-two raw direct-Taylor row-sum matrix centered entrywise by the
measurable truncated fiber mean. -/
def outerFeatureMatrixFiberDirectTaylorRawTruncatedCenteredMatrixUncurry
    {n r : ℕ} (target : RealTrigPolynomial) (M : ℕ)
    (good : Set (ℝ × (Fin r → ℝ))) :
    ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) × (Fin n → ℝ × (Fin r → ℝ)) →
      Matrix (Fin 2) (Fin 2) ℝ :=
  fun p i j ↦ target.outerFeatureMatrixFiberDirectTaylorRawTruncatedCenteredDeviationUncurry
    (n := n) (r := r) M i j good p

/-- The two-by-two raw-minus-truncated-mean matrix observable is jointly
measurable. -/
theorem measurable_outerFeatureMatrixFiberDirectTaylorRawTruncatedCenteredMatrixUncurry
    {n r : ℕ} (target : RealTrigPolynomial) (M : ℕ)
    (good : Set (ℝ × (Fin r → ℝ))) (hgood : MeasurableSet good) :
    Measurable (target.outerFeatureMatrixFiberDirectTaylorRawTruncatedCenteredMatrixUncurry
      (n := n) (r := r) M good) := by
  unfold outerFeatureMatrixFiberDirectTaylorRawTruncatedCenteredMatrixUncurry
  exact measurable_pi_lambda _ fun i ↦ measurable_pi_lambda _ fun j ↦
    measurable_outerFeatureMatrixFiberDirectTaylorRawTruncatedCenteredDeviationUncurry
      target M i j good hgood

/-- The product-row conditional kernel of the two-by-two raw direct-Taylor
matrix centered by its measurable truncated fiber mean. -/
def initializationOuterFeatureMatrixFiberDirectTaylorRawTruncatedCenteredMatrixConditionalKernel
    (n r : ℕ) (target : RealTrigPolynomial) (M : ℕ)
    (good : Set (ℝ × (Fin r → ℝ))) :
    Kernel ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) (Matrix (Fin 2) (Fin 2) ℝ) :=
  ((Kernel.id ×ₖ Kernel.const
    ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (outerFeatureMatrixFiberRowMeasure n r)).map
    (target.outerFeatureMatrixFiberDirectTaylorRawTruncatedCenteredMatrixUncurry
      (n := n) (r := r) M good))

/-- Evaluating the centered matrix conditional kernel fixes the common
environment and maps the exact product law of all complete outer rows. -/
theorem initialization_outerFeatureMatrixFiberDirectTaylorRawTruncatedCenteredMatrixKernel_apply
    (n r : ℕ) (target : RealTrigPolynomial) (M : ℕ)
    (good : Set (ℝ × (Fin r → ℝ))) (hgood : MeasurableSet good)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) :
    initializationOuterFeatureMatrixFiberDirectTaylorRawTruncatedCenteredMatrixConditionalKernel
      n r target M good e =
      (outerFeatureMatrixFiberRowMeasure n r).map
        (fun rows ↦ target.outerFeatureMatrixFiberDirectTaylorRawTruncatedCenteredMatrixUncurry
          M good (e, rows)) := by
  let _ : ∀ k : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let _ : IsProbabilityMeasure (outerFeatureMatrixFiberRowMeasure n r) := by
    unfold outerFeatureMatrixFiberRowMeasure
    infer_instance
  unfold
    initializationOuterFeatureMatrixFiberDirectTaylorRawTruncatedCenteredMatrixConditionalKernel
  rw [Kernel.map_apply _
    (measurable_outerFeatureMatrixFiberDirectTaylorRawTruncatedCenteredMatrixUncurry
      target M good hgood), Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
    Measure.dirac_prod]
  have hmk : Measurable (Prod.mk e : (Fin n → ℝ × (Fin r → ℝ)) →
      ((Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) × (Fin n → ℝ × (Fin r → ℝ))) :=
    measurable_const.prodMk measurable_id
  rw [Measure.map_map
    (measurable_outerFeatureMatrixFiberDirectTaylorRawTruncatedCenteredMatrixUncurry
      target M good hgood) hmk]
  rfl

/-- The centered two-by-two raw direct-Taylor matrix conditional kernel is
Markov. -/
theorem initialization_outerFeatureMatrixFiberDirectTaylorRawTruncatedCenteredMatrix_isMarkovKernel
    (n r : ℕ) (target : RealTrigPolynomial) (M : ℕ)
    (good : Set (ℝ × (Fin r → ℝ))) (hgood : MeasurableSet good) :
    IsMarkovKernel
      (initializationOuterFeatureMatrixFiberDirectTaylorRawTruncatedCenteredMatrixConditionalKernel
        n r target M good) := by
  let _ : ∀ k : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let _ : IsProbabilityMeasure (outerFeatureMatrixFiberRowMeasure n r) := by
    unfold outerFeatureMatrixFiberRowMeasure
    infer_instance
  unfold
    initializationOuterFeatureMatrixFiberDirectTaylorRawTruncatedCenteredMatrixConditionalKernel
  exact Kernel.IsMarkovKernel.map _
    (measurable_outerFeatureMatrixFiberDirectTaylorRawTruncatedCenteredMatrixUncurry
      target M good hgood)

/-- The initialized centered two-by-two raw direct-Taylor matrix has the
exact complete-row product conditional law. -/
theorem initialization_outerFeatureMatrixFiberDirectTaylorRawTruncatedCenteredMatrix_hasCondDistrib
    (n r : ℕ) (target : RealTrigPolynomial) (M : ℕ)
    (good : Set (ℝ × (Fin r → ℝ))) (hgood : MeasurableSet good) :
    HasCondDistrib
      (fun z : InitializationCoordinate n r → ℝ ↦
        target.outerFeatureMatrixFiberDirectTaylorRawTruncatedCenteredMatrixUncurry
          M good (outerFeatureMatrixEnvironmentTuple n r z,
            initializationOuterFeatureMatrix n r z))
      (outerFeatureMatrixEnvironmentTuple n r)
      (initializationOuterFeatureMatrixFiberDirectTaylorRawTruncatedCenteredMatrixConditionalKernel
        n r target M good)
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) := by
  unfold
    initializationOuterFeatureMatrixFiberDirectTaylorRawTruncatedCenteredMatrixConditionalKernel
  unfold outerFeatureMatrixFiberRowMeasure
  rw [← initialization_outerFeatureMatrix_map_eq_pi_rowPair n r]
  exact IndepFun.hasCondDistrib_parametric_map
    (initialization_outerFeatureMatrix_indepFun_environment n r)
    (by
      unfold outerFeatureMatrixEnvironmentTuple
      exact measurable_pi_lambda _
        (fun q ↦ measurable_pi_apply (q : InitializationCoordinate n r)))
    (measurable_initializationOuterFeatureMatrix n r)
    (target.outerFeatureMatrixFiberDirectTaylorRawTruncatedCenteredMatrixUncurry M good)
    (measurable_outerFeatureMatrixFiberDirectTaylorRawTruncatedCenteredMatrixUncurry
      target M good hgood)

/-- The complete-row product conditional kernel of a row-truncated
direct-Taylor Gram entry. -/
def initializationOuterFeatureMatrixFiberDirectTaylorTruncatedConditionalKernel
    (n r : ℕ) (target : RealTrigPolynomial) (M : ℕ)
    (good : Set (ℝ × (Fin r → ℝ))) (i j : Fin 2) :
    Kernel ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) ℝ :=
  ((Kernel.id ×ₖ Kernel.const
    ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (outerFeatureMatrixFiberRowMeasure n r)).map
    (fun p ↦ target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedRowSum
      p.1 M good p.2 i j))

/-- Evaluating the conditional kernel fixes the common environment and maps
the exact product law of all complete outer rows. -/
theorem initializationOuterFeatureMatrixFiberDirectTaylorTruncatedConditionalKernel_apply
    (n r : ℕ) (target : RealTrigPolynomial) (M : ℕ)
    (good : Set (ℝ × (Fin r → ℝ))) (hgood : MeasurableSet good) (i j : Fin 2)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) :
    initializationOuterFeatureMatrixFiberDirectTaylorTruncatedConditionalKernel
      n r target M good i j e =
      (outerFeatureMatrixFiberRowMeasure n r).map
        (fun rows ↦ target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedRowSum
          e M good rows i j) := by
  let _ : ∀ k : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let _ : IsProbabilityMeasure (outerFeatureMatrixFiberRowMeasure n r) := by
    unfold outerFeatureMatrixFiberRowMeasure
    infer_instance
  unfold initializationOuterFeatureMatrixFiberDirectTaylorTruncatedConditionalKernel
  rw [Kernel.map_apply _
    (measurable_uncurry_outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedRowSum
      target M i j good hgood), Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
    Measure.dirac_prod]
  have hmk : Measurable (Prod.mk e : (Fin n → ℝ × (Fin r → ℝ)) →
      ((Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) × (Fin n → ℝ × (Fin r → ℝ))) :=
    measurable_const.prodMk measurable_id
  rw [Measure.map_map
    (measurable_uncurry_outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedRowSum
      target M i j good hgood) hmk]
  rfl

/-- A measurable row-truncated direct-Taylor statistic has a Markov
conditional kernel. -/
theorem initializationOuterFeatureMatrixFiberDirectTaylorTruncatedConditionalKernel_isMarkovKernel
    (n r : ℕ) (target : RealTrigPolynomial) (M : ℕ)
    (good : Set (ℝ × (Fin r → ℝ))) (hgood : MeasurableSet good) (i j : Fin 2) :
    IsMarkovKernel
      (initializationOuterFeatureMatrixFiberDirectTaylorTruncatedConditionalKernel
        n r target M good i j) := by
  let _ : ∀ k : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let _ : IsProbabilityMeasure (outerFeatureMatrixFiberRowMeasure n r) := by
    unfold outerFeatureMatrixFiberRowMeasure
    infer_instance
  unfold initializationOuterFeatureMatrixFiberDirectTaylorTruncatedConditionalKernel
  exact Kernel.IsMarkovKernel.map _
    (measurable_uncurry_outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedRowSum
      target M i j good hgood)

/-- The initialized row-truncated direct-Taylor entry has its complete-row
product conditional law given the common environment. -/
theorem initialization_outerFeatureMatrixFiberDirectTaylorTruncatedRowSum_hasCondDistrib
    (n r : ℕ) (target : RealTrigPolynomial) (M : ℕ)
    (good : Set (ℝ × (Fin r → ℝ))) (hgood : MeasurableSet good) (i j : Fin 2) :
    HasCondDistrib
      (fun z : InitializationCoordinate n r → ℝ ↦
        target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedRowSum
          (outerFeatureMatrixEnvironmentTuple n r z) M good
          (initializationOuterFeatureMatrix n r z) i j)
      (outerFeatureMatrixEnvironmentTuple n r)
      (initializationOuterFeatureMatrixFiberDirectTaylorTruncatedConditionalKernel
        n r target M good i j)
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) := by
  unfold initializationOuterFeatureMatrixFiberDirectTaylorTruncatedConditionalKernel
  unfold outerFeatureMatrixFiberRowMeasure
  rw [← initialization_outerFeatureMatrix_map_eq_pi_rowPair n r]
  exact IndepFun.hasCondDistrib_parametric_map
    (initialization_outerFeatureMatrix_indepFun_environment n r)
    (by
      unfold outerFeatureMatrixEnvironmentTuple
      exact measurable_pi_lambda _
        (fun q ↦ measurable_pi_apply (q : InitializationCoordinate n r)))
    (measurable_initializationOuterFeatureMatrix n r)
    (fun p ↦ target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedRowSum
      p.1 M good p.2 i j)
    (measurable_uncurry_outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedRowSum
      target M i j good hgood)

end RealTrigPolynomial

end

end MMNNTrain
