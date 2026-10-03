import MMNNTrain.Initialization.Fields.Uniform.InitializationHiddenQuadraticRankCertificateCandidate
import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberFiveCentered
import MMNNTrain.Initialization.ProbabilityBounds.InitializationParametricConditionalLaw
import MMNNTrain.Scaffold.LinearAlgebra.FiniteMatrixGramProjector
import Mathlib.Analysis.Matrix.MeasurableSpace

/-!
The complete-outer-row factorization of the literal five point-kernel hidden
score linearization.

The residual offset is `outputBias - target`, so it belongs to the common
environment after outer phases and outer weights are exposed.  Consequently,
after that conditioning each column of the literal linearization depends only
on one complete outer phase/weight row.  This gives an exact product-row
conditional law for the row Gram.  It does not prove a determinant lower tail
or a concentration estimate for that nonlinear event.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The point-kernel linear-score coefficient contributed by one complete
outer phase/weight row on a fixed common-environment fiber. -/
def outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearCoefficient
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : ℝ → ℝ) (fixed : FixedParameters n r) (x : ℝ) (i : Fin r)
    (k : Fin n) (p : ℝ × (Fin r → ℝ)) : ℝ :=
  initialHiddenKickScoreLinearCoefficient
    (nonAmplitudeEnvironmentTuple n r
      (outerFeatureMatrixReassembly n r e (outerFeatureMatrixConstantRows p)))
    target (innerKernel fixed x) i k

/-- On a fixed common-environment fiber, the initial residual offset is
unchanged when all outer rows except the selected row are replaced. -/
theorem initialResidualOffset_outerFeatureMatrixReassembly_eq_constantRows
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (rows : Fin n → ℝ × (Fin r → ℝ)) (target : ℝ → ℝ) (k : Fin n) (y : ℝ) :
    initialResidualOffset
        (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e rows)) target y =
      initialResidualOffset
        (nonAmplitudeEnvironmentTuple n r
          (outerFeatureMatrixReassembly n r e
            (outerFeatureMatrixConstantRows (rows k)))) target y := by
  rfl

/-- On a fixed common-environment fiber, the cosine--outer-weight response
in row `k` is unchanged when all other complete outer rows are replaced. -/
theorem initialHiddenResponseFeature_outerFeatureMatrixReassembly_eq_constantRows
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (rows : Fin n → ℝ × (Fin r → ℝ)) (k : Fin n) (i : Fin r) (y : ℝ) :
    initialHiddenResponseFeature
        (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e rows)) k i y =
      initialHiddenResponseFeature
        (nonAmplitudeEnvironmentTuple n r
          (outerFeatureMatrixReassembly n r e
            (outerFeatureMatrixConstantRows (rows k)))) k i y := by
  rfl

/-- Each literal point-kernel linear coefficient is a function of its full
outer phase/weight row, once the common environment is fixed. -/
theorem initialHiddenKickScoreLinearCoefficient_outerFeatureMatrixReassembly_eq_rowCoefficient
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (rows : Fin n → ℝ × (Fin r → ℝ)) (target : ℝ → ℝ)
    (fixed : FixedParameters n r) (x : ℝ) (i : Fin r) (k : Fin n) :
    initialHiddenKickScoreLinearCoefficient
        (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e rows))
        target (innerKernel fixed x) i k =
      outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearCoefficient
        e target fixed x i k (rows k) := by
  unfold outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearCoefficient
  unfold initialHiddenKickScoreLinearCoefficient
  apply integral_congr_ae
  filter_upwards with y
  rw [initialResidualOffset_outerFeatureMatrixReassembly_eq_constantRows e rows target k y,
    initialHiddenResponseFeature_outerFeatureMatrixReassembly_eq_constantRows e rows k i y]

/-- The literal initialized point-kernel coefficient is the corresponding
complete-row fiber coefficient at the sample's common environment. -/
theorem initialHiddenKickScoreLinearCoefficient_eq_outerFeatureMatrixFiber_rowCoefficient
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) (target : ℝ → ℝ)
    (fixed : FixedParameters n r) (x : ℝ) (i : Fin r) (k : Fin n) :
    initialHiddenKickScoreLinearCoefficient (nonAmplitudeEnvironmentTuple n r z)
        target (innerKernel fixed x) i k =
      outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearCoefficient
        (outerFeatureMatrixEnvironmentTuple n r z) target fixed x i k
        (initializationOuterFeatureMatrix n r z k) := by
  calc
    initialHiddenKickScoreLinearCoefficient (nonAmplitudeEnvironmentTuple n r z)
        target (innerKernel fixed x) i k =
        initialHiddenKickScoreLinearCoefficient
          (nonAmplitudeEnvironmentTuple n r
            (outerFeatureMatrixReassembly n r (outerFeatureMatrixEnvironmentTuple n r z)
              (initializationOuterFeatureMatrix n r z))) target (innerKernel fixed x) i k := by
          rw [outerFeatureMatrixReassembly_environment_rows_eq z]
    _ = outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearCoefficient
        (outerFeatureMatrixEnvironmentTuple n r z) target fixed x i k
        (initializationOuterFeatureMatrix n r z k) :=
      initialHiddenKickScoreLinearCoefficient_outerFeatureMatrixReassembly_eq_rowCoefficient
        (outerFeatureMatrixEnvironmentTuple n r z) (initializationOuterFeatureMatrix n r z)
        target fixed x i k

/-- The literal `5 × n` point-kernel coefficient matrix written row by row
on the complete-outer-row fiber. -/
def outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationMatrix
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : ℝ → ℝ) (fixed : FixedParameters n r) (x : Fin 5 → ℝ)
    (a : Fin 5 → Fin r) (rows : Fin n → ℝ × (Fin r → ℝ)) :
    Matrix (Fin 5) (Fin n) ℝ :=
  fun j k ↦ (Real.sqrt (n : ℝ))⁻¹ *
    outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearCoefficient
      e target fixed (x j) (a j) k (rows k)

/-- Reassembly identifies the literal point-kernel coefficient matrix with
its complete-row factorization. -/
theorem sourceInitialHiddenKickQuadraticLiteralLinearizationMatrix_outerFeatureMatrixReassembly_eq
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (rows : Fin n → ℝ × (Fin r → ℝ)) (target : ℝ → ℝ)
    (fixed : FixedParameters n r) (x : Fin 5 → ℝ) (a : Fin 5 → Fin r) :
    sourceInitialHiddenKickQuadraticLiteralLinearizationMatrix target
        (fun j ↦ innerKernel fixed (x j)) a
        (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e rows)) =
      outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationMatrix
        e target fixed x a rows := by
  funext j k
  unfold sourceInitialHiddenKickQuadraticLiteralLinearizationMatrix
    outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationMatrix
  rw [initialHiddenKickScoreLinearCoefficient_outerFeatureMatrixReassembly_eq_rowCoefficient]

/-- The raw literal point-kernel coefficient matrix is its complete-row
factorization at the raw sample's common environment and row array. -/
theorem sourceInitialHiddenKickQuadraticLiteralLinearizationMatrix_eq_outerFeatureMatrixFiber
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) (target : ℝ → ℝ)
    (fixed : FixedParameters n r) (x : Fin 5 → ℝ) (a : Fin 5 → Fin r) :
    sourceInitialHiddenKickQuadraticLiteralLinearizationMatrix target
        (fun j ↦ innerKernel fixed (x j)) a (nonAmplitudeEnvironmentTuple n r z) =
      outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationMatrix
        (outerFeatureMatrixEnvironmentTuple n r z) target fixed x a
        (initializationOuterFeatureMatrix n r z) := by
  calc
    sourceInitialHiddenKickQuadraticLiteralLinearizationMatrix target
        (fun j ↦ innerKernel fixed (x j)) a (nonAmplitudeEnvironmentTuple n r z) =
        sourceInitialHiddenKickQuadraticLiteralLinearizationMatrix target
          (fun j ↦ innerKernel fixed (x j)) a
          (nonAmplitudeEnvironmentTuple n r
            (outerFeatureMatrixReassembly n r (outerFeatureMatrixEnvironmentTuple n r z)
              (initializationOuterFeatureMatrix n r z))) := by
          rw [outerFeatureMatrixReassembly_environment_rows_eq z]
    _ = outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationMatrix
        (outerFeatureMatrixEnvironmentTuple n r z) target fixed x a
        (initializationOuterFeatureMatrix n r z) :=
      sourceInitialHiddenKickQuadraticLiteralLinearizationMatrix_outerFeatureMatrixReassembly_eq
        (outerFeatureMatrixEnvironmentTuple n r z) (initializationOuterFeatureMatrix n r z)
        target fixed x a

/-- The row Gram of the complete-row factorized literal point-kernel
linearization. -/
def outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGram
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : ℝ → ℝ) (fixed : FixedParameters n r) (x : Fin 5 → ℝ)
    (a : Fin 5 → Fin r) (rows : Fin n → ℝ × (Fin r → ℝ)) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationMatrix e target fixed x a rows *
    (outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationMatrix
      e target fixed x a rows).transpose

/-- Every row-Gram entry is a finite sum of products of functions of the
same complete outer row. -/
theorem outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGram_apply_eq_sum
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : ℝ → ℝ) (fixed : FixedParameters n r) (x : Fin 5 → ℝ)
    (a : Fin 5 → Fin r) (rows : Fin n → ℝ × (Fin r → ℝ)) (i j : Fin 5) :
    outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGram
        e target fixed x a rows i j =
      ∑ k,
        outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationMatrix
          e target fixed x a rows i k *
        outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationMatrix
          e target fixed x a rows j k := by
  simp only [outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGram,
    Matrix.mul_apply, Matrix.transpose_apply]

/-- Reassembly also identifies the literal row Gram with the exact sum of
complete-row point-kernel contributions. -/
theorem sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram_outerFeatureMatrixReassembly_eq
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (rows : Fin n → ℝ × (Fin r → ℝ)) (target : ℝ → ℝ)
    (fixed : FixedParameters n r) (x : Fin 5 → ℝ) (a : Fin 5 → Fin r) :
    sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target
        (fun j ↦ innerKernel fixed (x j)) a
        (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e rows)) =
      outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGram
        e target fixed x a rows := by
  rw [sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram_eq_matrix_mul_transpose,
    sourceInitialHiddenKickQuadraticLiteralLinearizationMatrix_outerFeatureMatrixReassembly_eq]
  rfl

/-- The raw literal point-kernel row Gram is the complete-row factorized row
Gram at the sample's common environment. -/
theorem sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram_eq_outerFeatureMatrixFiber
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) (target : ℝ → ℝ)
    (fixed : FixedParameters n r) (x : Fin 5 → ℝ) (a : Fin 5 → Fin r) :
    sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target
        (fun j ↦ innerKernel fixed (x j)) a (nonAmplitudeEnvironmentTuple n r z) =
      outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGram
        (outerFeatureMatrixEnvironmentTuple n r z) target fixed x a
        (initializationOuterFeatureMatrix n r z) := by
  calc
    sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target
        (fun j ↦ innerKernel fixed (x j)) a (nonAmplitudeEnvironmentTuple n r z) =
        sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target
          (fun j ↦ innerKernel fixed (x j)) a
          (nonAmplitudeEnvironmentTuple n r
            (outerFeatureMatrixReassembly n r (outerFeatureMatrixEnvironmentTuple n r z)
              (initializationOuterFeatureMatrix n r z))) := by
          rw [outerFeatureMatrixReassembly_environment_rows_eq z]
    _ = outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGram
        (outerFeatureMatrixEnvironmentTuple n r z) target fixed x a
        (initializationOuterFeatureMatrix n r z) :=
      sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram_outerFeatureMatrixReassembly_eq
        (outerFeatureMatrixEnvironmentTuple n r z) (initializationOuterFeatureMatrix n r z)
        target fixed x a

/-- The one-row point-kernel coefficient is measurable in the row variable. -/
theorem measurable_outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearCoefficient
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : ℝ → ℝ) (fixed : FixedParameters n r) (x : ℝ) (i : Fin r)
    (k : Fin n) (htarget : Measurable target) :
    Measurable
      (outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearCoefficient
        e target fixed x i k) := by
  apply (measurable_initialHiddenKickScoreLinearCoefficient target (innerKernel fixed x) i k
    htarget (continuous_innerKernel_right fixed x).measurable).comp
  refine measurable_pi_lambda _ fun c ↦ ?_
  exact (measurable_pi_apply (c : InitializationCoordinate n r)).comp
    ((measurable_outerFeatureMatrixReassembly n r).comp
      (measurable_const.prodMk (measurable_pi_lambda _ fun _ ↦ measurable_id)))

/-- The one-row point-kernel coefficient is jointly measurable in the common
environment and its complete phase/weight row. -/
theorem measurable_uncurry_outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearCoefficient
    {n r : ℕ}
    (target : ℝ → ℝ) (fixed : FixedParameters n r) (x : ℝ) (i : Fin r)
    (k : Fin n) (htarget : Measurable target) :
    Measurable
      (fun p : ((Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) × (ℝ × (Fin r → ℝ)) ↦
        outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearCoefficient
          p.1 target fixed x i k p.2) := by
  apply (measurable_initialHiddenKickScoreLinearCoefficient target (innerKernel fixed x) i k
    htarget (continuous_innerKernel_right fixed x).measurable).comp
  refine measurable_pi_lambda _ fun c ↦ ?_
  exact (measurable_pi_apply (c : InitializationCoordinate n r)).comp
    ((measurable_outerFeatureMatrixReassembly n r).comp
      (measurable_fst.prodMk (measurable_pi_lambda _ fun _ ↦ measurable_snd)))

/-- The complete-row factorized point-kernel coefficient matrix is jointly
measurable in the common environment and all complete outer rows. -/
theorem measurable_uncurry_outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationMatrix
    {n r : ℕ}
    (target : ℝ → ℝ) (fixed : FixedParameters n r) (x : Fin 5 → ℝ)
    (a : Fin 5 → Fin r) (htarget : Measurable target) :
    Measurable
      (fun p : ((Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) × (Fin n → ℝ × (Fin r → ℝ)) ↦
        outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationMatrix
          p.1 target fixed x a p.2) := by
  refine measurable_pi_lambda _ fun j ↦ measurable_pi_lambda _ fun k ↦ ?_
  unfold outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationMatrix
  exact measurable_const.mul
    ((measurable_uncurry_outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearCoefficient
      target fixed (x j) (a j) k htarget).comp
        (measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd)))

/-- The complete-row point-kernel row Gram as an observable on the product
of the common environment and all complete outer rows. -/
def outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGramUncurry
    {n r : ℕ} (target : ℝ → ℝ) (fixed : FixedParameters n r) (x : Fin 5 → ℝ)
    (a : Fin 5 → Fin r) :
    ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) × (Fin n → ℝ × (Fin r → ℝ)) →
      Matrix (Fin 5) (Fin 5) ℝ :=
  fun p ↦ outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGram
    p.1 target fixed x a p.2

/-- The uncurried row Gram is the matrix product of the coefficient matrix
and its transpose. -/
theorem outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGramUncurry_eq
    {n r : ℕ} (target : ℝ → ℝ) (fixed : FixedParameters n r) (x : Fin 5 → ℝ)
    (a : Fin 5 → Fin r) :
    outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGramUncurry
        (n := n) (r := r) target fixed x a =
      fun p ↦
        outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationMatrix
          p.1 target fixed x a p.2 *
          (outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationMatrix
            p.1 target fixed x a p.2).transpose := by
  rfl

/-- The complete-row point-kernel row Gram is jointly measurable. -/
theorem measurable_outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGramUncurry
    {n r : ℕ}
    (target : ℝ → ℝ) (fixed : FixedParameters n r) (x : Fin 5 → ℝ)
    (a : Fin 5 → Fin r) (htarget : Measurable target) :
    Measurable
      (outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGramUncurry
        (n := n) (r := r) target fixed x a) := by
  let M := outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationMatrix
    (n := n) (r := r)
  have hM : Measurable (fun p :
      ((Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) × (Fin n → ℝ × (Fin r → ℝ)) ↦
      M p.1 target fixed x a p.2) :=
    measurable_uncurry_outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationMatrix
      target fixed x a htarget
  rw [outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGramUncurry_eq]
  exact Measurable.matrix_mul _ _ hM (Measurable.matrix_transpose _ hM)

/-- The exact complete-row product conditional kernel of the literal
point-kernel hidden-score row Gram. -/
def initializationOuterFeatureMatrixFiberInitialHiddenKickPointScoreRowGramConditionalKernel
    (n r : ℕ) (target : ℝ → ℝ) (fixed : FixedParameters n r) (x : Fin 5 → ℝ)
    (a : Fin 5 → Fin r) :
    Kernel ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) (Matrix (Fin 5) (Fin 5) ℝ) :=
  ((Kernel.id ×ₖ Kernel.const
    ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (outerFeatureMatrixFiberRowMeasure n r)).map
    (outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGramUncurry
      target fixed x a))

/-- Evaluating the point-kernel row-Gram conditional kernel fixes the common
environment and maps the exact product law of the complete outer rows. -/
theorem initializationOuterFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGram
    (n r : ℕ) (target : ℝ → ℝ) (fixed : FixedParameters n r) (x : Fin 5 → ℝ)
    (a : Fin 5 → Fin r) (htarget : Measurable target)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) :
    initializationOuterFeatureMatrixFiberInitialHiddenKickPointScoreRowGramConditionalKernel
      n r target fixed x a e =
      (outerFeatureMatrixFiberRowMeasure n r).map
        (fun rows ↦ outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGram
          e target fixed x a rows) := by
  let _ : ∀ k : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let _ : IsProbabilityMeasure (outerFeatureMatrixFiberRowMeasure n r) := by
    unfold outerFeatureMatrixFiberRowMeasure
    infer_instance
  unfold initializationOuterFeatureMatrixFiberInitialHiddenKickPointScoreRowGramConditionalKernel
  rw [Kernel.map_apply _
    (measurable_outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGramUncurry
      target fixed x a htarget), Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
    Measure.dirac_prod]
  have hmk : Measurable (Prod.mk e : (Fin n → ℝ × (Fin r → ℝ)) →
      ((Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) × (Fin n → ℝ × (Fin r → ℝ))) :=
    measurable_const.prodMk measurable_id
  rw [Measure.map_map
    (measurable_outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGramUncurry
      target fixed x a htarget) hmk]
  rfl

/-- The initialized literal five point-kernel row Gram has the exact
conditional product-row law after conditioning on the common outer-feature
environment. -/
theorem initialization_sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram_hasCondDistrib
    (n r : ℕ) (target : ℝ → ℝ) (fixed : FixedParameters n r) (x : Fin 5 → ℝ)
    (a : Fin 5 → Fin r) (htarget : Measurable target) :
    HasCondDistrib
      (fun z : InitializationCoordinate n r → ℝ ↦
        sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target
          (fun j ↦ innerKernel fixed (x j)) a (nonAmplitudeEnvironmentTuple n r z))
      (outerFeatureMatrixEnvironmentTuple n r)
      (initializationOuterFeatureMatrixFiberInitialHiddenKickPointScoreRowGramConditionalKernel
        n r target fixed x a)
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) := by
  have hfunction :
      (fun z : InitializationCoordinate n r → ℝ ↦
        sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target
          (fun j ↦ innerKernel fixed (x j)) a (nonAmplitudeEnvironmentTuple n r z)) =
        fun z ↦ outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGram
          (outerFeatureMatrixEnvironmentTuple n r z) target fixed x a
          (initializationOuterFeatureMatrix n r z) := by
    funext z
    exact sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram_eq_outerFeatureMatrixFiber
      z target fixed x a
  rw [hfunction]
  unfold initializationOuterFeatureMatrixFiberInitialHiddenKickPointScoreRowGramConditionalKernel
    outerFeatureMatrixFiberRowMeasure
  rw [← initialization_outerFeatureMatrix_map_eq_pi_rowPair n r]
  exact IndepFun.hasCondDistrib_parametric_map
    (initialization_outerFeatureMatrix_indepFun_environment n r)
    (by
      unfold outerFeatureMatrixEnvironmentTuple
      exact measurable_pi_lambda _
        (fun q ↦ measurable_pi_apply (q : InitializationCoordinate n r)))
    (measurable_initializationOuterFeatureMatrix n r)
    (outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGramUncurry
      target fixed x a)
    (measurable_outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGramUncurry
      target fixed x a htarget)

end

end MMNNTrain
