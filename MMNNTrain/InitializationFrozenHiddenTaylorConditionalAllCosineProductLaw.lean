import MMNNTrain.InitializationFrozenHiddenTaylorFeatureCovarianceTangential
import MMNNTrain.InitializationFrozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMeasurability
import MMNNTrain.InitializationOuterFeatureMatrixReassembly
import MMNNTrain.InitializationParametricConditionalLaw

/-!
The complete-row product conditional law of the literal compactified frozen
Taylor analysis matrix.

This exposes exactly the common non-outer-feature environment while retaining
the full independent array of outer bias/weight rows.  It is the probability
base needed for a future empirical covariance or finite-matrix concentration
argument; no such concentration estimate is asserted here.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The literal compactified all-cosine analysis matrix, reassembled from its
common non-outer-feature environment and complete outer-row array. -/
def frozenHiddenTaylorConditionalCompactifiedAllCosineMatrixUncurry
    (n r M : ℕ) (x y : ℝ) :
    ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) ×
        (Fin n → ℝ × (Fin r → ℝ)) → Matrix (Fin n) (Fin n) ℝ :=
  fun p ↦
    frozenHiddenTaylorConditionalAllCosineResidualAnalysisMatrix
      (n := n) (r := r) (M := M)
      (nonAmplitudeEnvironmentTuple n r
        (outerFeatureMatrixReassembly n r p.1 p.2))
      (nonAmplitudeEnvironmentCompactifiedChordSection n r x y
        (nonAmplitudeEnvironmentTuple n r
          (outerFeatureMatrixReassembly n r p.1 p.2)))
      (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y
        (nonAmplitudeEnvironmentTuple n r
          (outerFeatureMatrixReassembly n r p.1 p.2)))

/-- The reassembled literal compactified all-cosine analysis matrix is jointly
measurable in the common environment and complete outer-row array. -/
theorem measurable_frozenHiddenTaylorConditionalCompactifiedAllCosineMatrixUncurry
    (n r M : ℕ) (x y : ℝ) :
    Measurable (frozenHiddenTaylorConditionalCompactifiedAllCosineMatrixUncurry n r M x y) := by
  have hreassembly : Measurable (fun p :
      ((Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) ×
        (Fin n → ℝ × (Fin r → ℝ)) ↦ outerFeatureMatrixReassembly n r p.1 p.2) :=
    measurable_outerFeatureMatrixReassembly n r
  have hnonAmplitudeTuple : Measurable (nonAmplitudeEnvironmentTuple n r) := by
    unfold nonAmplitudeEnvironmentTuple
    exact measurable_pi_lambda _ fun c ↦ measurable_pi_apply (c : InitializationCoordinate n r)
  have hnonAmplitude : Measurable (fun p :
      ((Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) ×
        (Fin n → ℝ × (Fin r → ℝ)) ↦ nonAmplitudeEnvironmentTuple n r
          (outerFeatureMatrixReassembly n r p.1 p.2)) :=
    hnonAmplitudeTuple.comp hreassembly
  unfold frozenHiddenTaylorConditionalCompactifiedAllCosineMatrixUncurry
  exact measurable_pi_lambda _ fun i ↦ measurable_pi_lambda _ fun k ↦
    (measurable_frozenHiddenTaylorConditionalAllCosineResidualAnalysisMatrix_compactified_apply
      (n := n) (r := r) (M := M) x y i k).comp hnonAmplitude

/-- The product-row conditional kernel for the literal compactified frozen
Taylor all-cosine analysis matrix. -/
def initializationFrozenHiddenTaylorConditionalCompactifiedAllCosineMatrixKernel
    (n r M : ℕ) (x y : ℝ) :
    Kernel
      ((Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ)
      (Matrix (Fin n) (Fin n) ℝ) :=
  ((Kernel.id ×ₖ Kernel.const
    ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (initializationOuterFeatureMatrix n r))).map
    (frozenHiddenTaylorConditionalCompactifiedAllCosineMatrixUncurry n r M x y))

/-- The literal compactified all-cosine product-row conditional kernel is
Markov. -/
theorem initializationFrozenHiddenTaylorConditionalCompactifiedAllCosineMatrixKernel_isMarkovKernel
    (n r M : ℕ) (x y : ℝ) :
    IsMarkovKernel
      (initializationFrozenHiddenTaylorConditionalCompactifiedAllCosineMatrixKernel n r M x y) := by
  let _ : IsProbabilityMeasure
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureMatrix n r)) :=
    Measure.isProbabilityMeasure_map
      (measurable_initializationOuterFeatureMatrix n r).aemeasurable
  unfold initializationFrozenHiddenTaylorConditionalCompactifiedAllCosineMatrixKernel
  exact Kernel.IsMarkovKernel.map _
    (measurable_frozenHiddenTaylorConditionalCompactifiedAllCosineMatrixUncurry n r M x y)

/-- At initialization, the literal compactified frozen Taylor analysis matrix
has the exact product-row conditional law given its common non-outer-feature
environment. -/
theorem initialization_frozenHiddenTaylorConditionalCompactifiedAllCosineMatrix_hasCondDistrib
    (n r M : ℕ) (x y : ℝ) :
    HasCondDistrib
      (fun z : InitializationCoordinate n r → ℝ ↦
        frozenHiddenTaylorConditionalAllCosineResidualAnalysisMatrix
          (n := n) (r := r) (M := M) (nonAmplitudeEnvironmentTuple n r z)
          (nonAmplitudeEnvironmentCompactifiedChordSection n r x y
            (nonAmplitudeEnvironmentTuple n r z))
          (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y
            (nonAmplitudeEnvironmentTuple n r z)))
      (outerFeatureMatrixEnvironmentTuple n r)
      (initializationFrozenHiddenTaylorConditionalCompactifiedAllCosineMatrixKernel n r M x y)
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) := by
  have hraw :
      (fun z : InitializationCoordinate n r → ℝ ↦
        frozenHiddenTaylorConditionalAllCosineResidualAnalysisMatrix
          (n := n) (r := r) (M := M) (nonAmplitudeEnvironmentTuple n r z)
          (nonAmplitudeEnvironmentCompactifiedChordSection n r x y
            (nonAmplitudeEnvironmentTuple n r z))
          (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y
            (nonAmplitudeEnvironmentTuple n r z))) =
      fun z ↦ frozenHiddenTaylorConditionalCompactifiedAllCosineMatrixUncurry n r M x y
        (outerFeatureMatrixEnvironmentTuple n r z, initializationOuterFeatureMatrix n r z) := by
    funext z
    unfold frozenHiddenTaylorConditionalCompactifiedAllCosineMatrixUncurry
    have hz : nonAmplitudeEnvironmentTuple n r
          (outerFeatureMatrixReassembly n r
            (outerFeatureMatrixEnvironmentTuple n r z)
            (initializationOuterFeatureMatrix n r z)) =
        nonAmplitudeEnvironmentTuple n r z := by
      rw [outerFeatureMatrixReassembly_environment_rows_eq]
    congr 2
    · exact (outerFeatureMatrixReassembly_environment_rows_eq z).symm
    · exact hz.symm
  rw [hraw]
  unfold initializationFrozenHiddenTaylorConditionalCompactifiedAllCosineMatrixKernel
  exact IndepFun.hasCondDistrib_parametric_map
    (initialization_outerFeatureMatrix_indepFun_environment n r)
    (by
      unfold outerFeatureMatrixEnvironmentTuple
      exact measurable_pi_lambda _ fun c ↦ measurable_pi_apply (c : InitializationCoordinate n r))
    (measurable_initializationOuterFeatureMatrix n r)
    (frozenHiddenTaylorConditionalCompactifiedAllCosineMatrixUncurry n r M x y)
    (measurable_frozenHiddenTaylorConditionalCompactifiedAllCosineMatrixUncurry n r M x y)

/-- The product-row conditional kernel for one fixed five-row minor of the
literal compactified frozen Taylor analysis matrix. -/
def initializationFrozenHiddenTaylorConditionalCompactifiedFiveRowMinorKernel
    (n r M : ℕ) (x y : ℝ) (s : Fin 5 → Fin n) :
    Kernel
      ((Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ)
      (Matrix (Fin 5) (Fin n) ℝ) :=
  (initializationFrozenHiddenTaylorConditionalCompactifiedAllCosineMatrixKernel n r M x y).map
    fun A ↦ A.submatrix s id

/-- A fixed-five-row image of the literal compactified all-cosine product
kernel is Markov. -/
theorem initializationFrozenHiddenTaylorConditionalCompactifiedFiveRowMinorKernel_isMarkovKernel
    (n r M : ℕ) (x y : ℝ) (s : Fin 5 → Fin n) :
    IsMarkovKernel
      (initializationFrozenHiddenTaylorConditionalCompactifiedFiveRowMinorKernel n r M x y s) := by
  let _ : IsMarkovKernel
      (initializationFrozenHiddenTaylorConditionalCompactifiedAllCosineMatrixKernel n r M x y) :=
    initializationFrozenHiddenTaylorConditionalCompactifiedAllCosineMatrixKernel_isMarkovKernel
      n r M x y
  unfold initializationFrozenHiddenTaylorConditionalCompactifiedFiveRowMinorKernel
  exact Kernel.IsMarkovKernel.map _
    (measurable_pi_lambda _ fun i ↦ measurable_pi_lambda _ fun k ↦
      (measurable_pi_apply k).comp (measurable_pi_apply (s i)))

/-- A fixed literal five-row minor inherits the exact complete-row product
conditional law from the compactified all-cosine analysis matrix. -/
theorem initialization_frozenHiddenTaylorConditionalCompactifiedFiveRowMinor_hasCondDistrib
    (n r M : ℕ) (x y : ℝ) (s : Fin 5 → Fin n) :
    HasCondDistrib
      (fun z : InitializationCoordinate n r → ℝ ↦
        frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix
          (n := n) (r := r) (M := M) (nonAmplitudeEnvironmentTuple n r z)
          (nonAmplitudeEnvironmentCompactifiedChordSection n r x y
            (nonAmplitudeEnvironmentTuple n r z))
          (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y
            (nonAmplitudeEnvironmentTuple n r z)) s)
      (outerFeatureMatrixEnvironmentTuple n r)
      (initializationFrozenHiddenTaylorConditionalCompactifiedFiveRowMinorKernel n r M x y s)
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) := by
  let f : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin 5) (Fin n) ℝ :=
    fun A ↦ A.submatrix s id
  have hf : Measurable f := measurable_pi_lambda _ fun i ↦ measurable_pi_lambda _ fun k ↦
    (measurable_pi_apply k).comp (measurable_pi_apply (s i))
  change HasCondDistrib
    (f ∘ fun z : InitializationCoordinate n r → ℝ ↦
      frozenHiddenTaylorConditionalAllCosineResidualAnalysisMatrix
        (n := n) (r := r) (M := M) (nonAmplitudeEnvironmentTuple n r z)
        (nonAmplitudeEnvironmentCompactifiedChordSection n r x y
          (nonAmplitudeEnvironmentTuple n r z))
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y
          (nonAmplitudeEnvironmentTuple n r z)))
    (outerFeatureMatrixEnvironmentTuple n r)
    ((initializationFrozenHiddenTaylorConditionalCompactifiedAllCosineMatrixKernel n r M x y).map
      f)
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
  let _ : IsMarkovKernel
      (initializationFrozenHiddenTaylorConditionalCompactifiedAllCosineMatrixKernel n r M x y) :=
    initializationFrozenHiddenTaylorConditionalCompactifiedAllCosineMatrixKernel_isMarkovKernel
      n r M x y
  exact
    (initialization_frozenHiddenTaylorConditionalCompactifiedAllCosineMatrix_hasCondDistrib
      n r M x y).comp_left hf

end

end MMNNTrain
