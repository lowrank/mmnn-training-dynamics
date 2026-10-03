import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformFixedHiddenTaylorConditionalTail

/-!
The exact joint conditional law of the initialized hidden-weight matrix and
of a finite vector of hidden-coordinate chords.

Conditioning here retains only the uniformly initialized fixed block.  The
result is a finite-product transport identity: it neither factors the rows,
identifies a joint Gaussian covariance, nor supplies a tail, shell, lower
chord, or adaptive-dynamics estimate.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The finite set of all scalar coordinates in the initialized hidden-weight
matrix. -/
def initializationHiddenWeightCoordinates (n r : ℕ) :
    Finset (InitializationCoordinate n r) :=
  Finset.univ.image (fun p : Fin r × Fin n =>
    InitializationCoordinate.hiddenWeight p.1 p.2)

/-- The canonical inclusion of one matrix entry into the hidden-weight
coordinate block. -/
def initializationHiddenWeightCoordinate (n r : ℕ) (i : Fin r) (j : Fin n) :
    initializationHiddenWeightCoordinates n r :=
  ⟨.hiddenWeight i j, Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩⟩

/-- The whole initialized hidden-weight matrix, with its row and column
indices retained. -/
def initializationHiddenWeightMatrix (n r : ℕ)
    (z : InitializationCoordinate n r → ℝ) : Fin r → Fin n → ℝ :=
  fun i j => z (.hiddenWeight i j)

/-- Reindex a tuple on the finite hidden-weight coordinate block as the usual
matrix. -/
def initializationHiddenWeightSubtupleToMatrix (n r : ℕ)
    (a : initializationHiddenWeightCoordinates n r → ℝ) : Fin r → Fin n → ℝ :=
  fun i j => a (initializationHiddenWeightCoordinate n r i j)

/-- The finite tuple of every initialization coordinate outside the entire
hidden-weight matrix. -/
def hiddenWeightMatrixEnvironmentTuple (n r : ℕ)
    (z : InitializationCoordinate n r → ℝ) :
    ((Finset.univ \ initializationHiddenWeightCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) :=
  fun q => z q

/-- The full initialized hidden-weight matrix is independent of all remaining
initialization coordinates. -/
theorem initialization_hiddenWeightMatrix_indepFun_environment
    (n r : ℕ) :
    IndepFun (initializationHiddenWeightMatrix n r)
      (hiddenWeightMatrixEnvironmentTuple n r)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  have h := (initialization_iIndepFun n r).indepFun_finset
    (initializationHiddenWeightCoordinates n r)
    (Finset.univ \ initializationHiddenWeightCoordinates n r)
    Finset.disjoint_sdiff
    (fun q => measurable_pi_apply (q : InitializationCoordinate n r))
  have hreindex : Measurable (initializationHiddenWeightSubtupleToMatrix n r) := by
    change Measurable (fun a : initializationHiddenWeightCoordinates n r → ℝ =>
      fun i : Fin r => fun j : Fin n =>
        a (initializationHiddenWeightCoordinate n r i j))
    exact measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j =>
      measurable_pi_apply (initializationHiddenWeightCoordinate n r i j)
  let h' := h.comp hreindex measurable_id
  refine h'.congr (Filter.Eventually.of_forall ?_) (Filter.Eventually.of_forall ?_)
  · intro z
    funext i j
    simp [initializationHiddenWeightMatrix,
      initializationHiddenWeightSubtupleToMatrix,
      initializationHiddenWeightCoordinate, Function.comp_apply]
  · intro z
    rfl

/-- The initialized hidden-weight matrix is measurable. -/
theorem measurable_initializationHiddenWeightMatrix (n r : ℕ) :
    Measurable (initializationHiddenWeightMatrix n r) := by
  unfold initializationHiddenWeightMatrix
  exact measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j =>
    measurable_pi_apply _

/-- The uniformly initialized fixed block, read from the complement of the
entire hidden-weight matrix. -/
def uniformFixedBlockFromHiddenWeightMatrixEnvironment (n r : ℕ)
    (e : (Finset.univ \ initializationHiddenWeightCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) : UniformFixedBlock n :=
  (fun j => e ⟨.innerFrequency j, by
      simp [initializationHiddenWeightCoordinates]⟩,
    fun j => e ⟨.innerPhase j, by
      simp [initializationHiddenWeightCoordinates]⟩,
    fun k => e ⟨.outerBias k, by
      simp [initializationHiddenWeightCoordinates]⟩)

/-- Reading the uniform fixed block from the complementary matrix environment
is measurable. -/
theorem measurable_uniformFixedBlockFromHiddenWeightMatrixEnvironment
    (n r : ℕ) :
    Measurable (uniformFixedBlockFromHiddenWeightMatrixEnvironment n r) := by
  unfold uniformFixedBlockFromHiddenWeightMatrixEnvironment
  exact (measurable_pi_lambda _ fun j => measurable_pi_apply _).prodMk
    ((measurable_pi_lambda _ fun j => measurable_pi_apply _).prodMk
      (measurable_pi_lambda _ fun k => measurable_pi_apply _))

/-- The fixed block read from the complementary matrix environment is the
fixed block extracted from the raw initialization sample. -/
theorem uniformFixedBlockFromHiddenWeightMatrixEnvironment_apply
    (n r : ℕ) (z : InitializationCoordinate n r → ℝ) :
    uniformFixedBlockFromHiddenWeightMatrixEnvironment n r
      (hiddenWeightMatrixEnvironmentTuple n r z) =
      initializationUniformFixedBlock n r z := by
  rfl

/-- The whole initialized hidden-weight matrix is independent of the
randomized uniform fixed block. -/
theorem initialization_hiddenWeightMatrix_indepFun_uniformFixedBlock
    (n r : ℕ) :
    IndepFun (initializationHiddenWeightMatrix n r)
      (initializationUniformFixedBlock n r)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  have h := (initialization_hiddenWeightMatrix_indepFun_environment n r).comp
    measurable_id
    (measurable_uniformFixedBlockFromHiddenWeightMatrixEnvironment n r)
  refine h.congr (Filter.Eventually.of_forall fun z => rfl)
    (Filter.Eventually.of_forall ?_)
  intro z
  exact uniformFixedBlockFromHiddenWeightMatrixEnvironment_apply n r z

/-- Conditional on the uniform fixed block, the complete hidden-weight matrix
retains its exact unconditional finite-product law. -/
theorem initialization_hiddenWeightMatrix_hasCondDistrib_uniformFixedBlock
    (n r : ℕ) :
    HasCondDistrib
      (initializationHiddenWeightMatrix n r)
      (initializationUniformFixedBlock n r)
      (Kernel.const (UniformFixedBlock n)
        ((initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).map
          (initializationHiddenWeightMatrix n r)))
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  have hfixed : Measurable (initializationUniformFixedBlock n r) :=
    measurable_initializationUniformFixedBlock n r
  have hmatrix : Measurable (initializationHiddenWeightMatrix n r) :=
    measurable_initializationHiddenWeightMatrix n r
  refine ⟨(hfixed.prodMk hmatrix).aemeasurable, ?_⟩
  change (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
      (fun z => (initializationUniformFixedBlock n r z,
        initializationHiddenWeightMatrix n r z)) = _
  rw [Measure.compProd_const]
  exact (initialization_hiddenWeightMatrix_indepFun_uniformFixedBlock n r).symm.map_prod_eq_prod_map_map
    hfixed.aemeasurable hmatrix.aemeasurable

/-- The vector of hidden-coordinate chords at two fixed source points, as a
measurable function of a uniform fixed block and a hidden-weight matrix. -/
def uniformFixedBlockHiddenCoordinateChordVector (n r : ℕ) (x y : ℝ) :
    UniformFixedBlock n × (Fin r → Fin n → ℝ) → Fin r → ℝ :=
  fun um i => ∑ j, um.2 i j *
    (Real.sin (um.1.1 j * x + um.1.2.1 j) -
      Real.sin (um.1.1 j * y + um.1.2.1 j))

/-- The fixed-block/matrix chord vector is jointly measurable. -/
theorem measurable_uniformFixedBlockHiddenCoordinateChordVector
    (n r : ℕ) (x y : ℝ) :
    Measurable (uniformFixedBlockHiddenCoordinateChordVector n r x y) := by
  apply measurable_pi_lambda _
  intro i
  unfold uniformFixedBlockHiddenCoordinateChordVector
  apply Finset.measurable_sum
  intro j _
  have hrow : Measurable (fun um : UniformFixedBlock n × (Fin r → Fin n → ℝ) =>
      um.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  have hentry : Measurable (fun um : UniformFixedBlock n × (Fin r → Fin n → ℝ) =>
      um.2 i j) :=
    (measurable_pi_apply j).comp hrow
  have hfrequency : Measurable
      (fun um : UniformFixedBlock n × (Fin r → Fin n → ℝ) => um.1.1 j) :=
    (measurable_pi_apply j).comp measurable_fst.fst
  have hphase : Measurable
      (fun um : UniformFixedBlock n × (Fin r → Fin n → ℝ) => um.1.2.1 j) :=
    (measurable_pi_apply j).comp measurable_fst.snd.fst
  refine hentry.mul ?_
  exact ((hfrequency.mul_const x).add hphase).sin.sub
    ((hfrequency.mul_const y).add hphase).sin

/-- On a raw initialization sample, the hidden-coordinate chord vector is
the displayed function of the uniform fixed block and full hidden-weight
matrix. -/
theorem initialization_hiddenCoordinateChordVector_eq_uniformFixedBlock_map
    (n r : ℕ) (x y : ℝ) (z : InitializationCoordinate n r → ℝ) :
    (fun i =>
      hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x -
        hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i y) =
      uniformFixedBlockHiddenCoordinateChordVector n r x y
        (initializationUniformFixedBlock n r z,
          initializationHiddenWeightMatrix n r z) := by
  funext i
  unfold uniformFixedBlockHiddenCoordinateChordVector
  calc
    hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x -
        hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i y =
        (∑ j, z (.hiddenWeight i j) * innerFeature (decodeInitialization z).1 j x) -
          ∑ j, z (.hiddenWeight i j) * innerFeature (decodeInitialization z).1 j y := by
            simp only [hiddenCoordinate, decodeInitialization_hiddenBias,
              decodeInitialization_hiddenWeight, add_sub_add_left_eq_sub]
    _ = ∑ j, z (.hiddenWeight i j) *
        (innerFeature (decodeInitialization z).1 j x -
          innerFeature (decodeInitialization z).1 j y) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      rfl

/-- The explicit conditional kernel for the vector of initialized
hidden-coordinate chords at two fixed points. -/
def uniformFixedBlockHiddenCoordinateChordVectorConditionalKernel
    (n r : ℕ) (x y : ℝ) : Kernel (UniformFixedBlock n) (Fin r → ℝ) :=
  ((Kernel.id ×ₖ Kernel.const (UniformFixedBlock n)
    ((initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
      (initializationHiddenWeightMatrix n r))).map
    (uniformFixedBlockHiddenCoordinateChordVector n r x y))

/-- Conditional on the uniformly initialized fixed block, the entire vector
of hidden-coordinate chords is exactly the displayed parametric image of the
full hidden-weight matrix. -/
theorem initialization_hiddenCoordinateChordVector_hasCondDistrib_uniformFixedBlock
    (n r : ℕ) (x y : ℝ) :
    HasCondDistrib
      (fun z : InitializationCoordinate n r → ℝ =>
        fun i =>
          hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x -
            hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i y)
      (initializationUniformFixedBlock n r)
      (uniformFixedBlockHiddenCoordinateChordVectorConditionalKernel n r x y)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  rw [show (fun z : InitializationCoordinate n r → ℝ =>
      fun i =>
        hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x -
          hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i y) =
      (fun z => uniformFixedBlockHiddenCoordinateChordVector n r x y
        (initializationUniformFixedBlock n r z,
          initializationHiddenWeightMatrix n r z)) by
      funext z
      exact initialization_hiddenCoordinateChordVector_eq_uniformFixedBlock_map n r x y z]
  exact IndepFun.hasCondDistrib_parametric_map
    (initialization_hiddenWeightMatrix_indepFun_uniformFixedBlock n r)
    (measurable_initializationUniformFixedBlock n r)
    (measurable_initializationHiddenWeightMatrix n r)
    (uniformFixedBlockHiddenCoordinateChordVector n r x y)
    (measurable_uniformFixedBlockHiddenCoordinateChordVector n r x y)

end

end MMNNTrain
