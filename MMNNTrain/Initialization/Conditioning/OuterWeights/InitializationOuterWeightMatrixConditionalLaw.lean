import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightRowConditionalLaw

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

def initializationOuterWeightCoordinates (n r : ℕ) :
    Finset (InitializationCoordinate n r) :=
  Finset.univ.image (fun p : Fin n × Fin r =>
    InitializationCoordinate.outerWeight p.1 p.2)

def initializationOuterWeightCoordinate (n r : ℕ) (k : Fin n) (i : Fin r) :
    initializationOuterWeightCoordinates n r :=
  ⟨.outerWeight k i, Finset.mem_image.mpr ⟨(k, i), Finset.mem_univ _, rfl⟩⟩

def initializationOuterWeightMatrix (n r : ℕ)
    (z : InitializationCoordinate n r → ℝ) : Fin n → Fin r → ℝ :=
  fun k i => z (.outerWeight k i)

def initializationOuterWeightSubtupleToMatrix (n r : ℕ)
    (a : initializationOuterWeightCoordinates n r → ℝ) : Fin n → Fin r → ℝ :=
  fun k i => a (initializationOuterWeightCoordinate n r k i)

def outerWeightMatrixEnvironmentTuple (n r : ℕ)
    (z : InitializationCoordinate n r → ℝ) :
    ((Finset.univ \ initializationOuterWeightCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) :=
  fun q => z q

/-- The all-outer-weight-free environment is a finite coordinate projection. -/
theorem measurable_outerWeightMatrixEnvironmentTuple (n r : ℕ) :
    Measurable (outerWeightMatrixEnvironmentTuple n r) := by
  unfold outerWeightMatrixEnvironmentTuple
  exact measurable_pi_lambda _
    (fun q => measurable_pi_apply (q : InitializationCoordinate n r))

theorem initialization_outerWeightMatrix_indepFun_environment
    (n r : ℕ) :
    IndepFun (initializationOuterWeightMatrix n r)
      (outerWeightMatrixEnvironmentTuple n r)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  have h := (initialization_iIndepFun n r).indepFun_finset
    (initializationOuterWeightCoordinates n r)
    (Finset.univ \ initializationOuterWeightCoordinates n r)
    Finset.disjoint_sdiff
    (fun q => measurable_pi_apply (q : InitializationCoordinate n r))
  have hreindex : Measurable (initializationOuterWeightSubtupleToMatrix n r) := by
    change Measurable (fun a : initializationOuterWeightCoordinates n r → ℝ =>
      fun k : Fin n => fun i : Fin r =>
        a (initializationOuterWeightCoordinate n r k i))
    exact measurable_pi_lambda _ fun k => measurable_pi_lambda _ fun i =>
      measurable_pi_apply (initializationOuterWeightCoordinate n r k i)
  let h' := h.comp hreindex measurable_id
  refine h'.congr (Filter.Eventually.of_forall ?_) (Filter.Eventually.of_forall ?_)
  · intro z
    funext k i
    simp [initializationOuterWeightMatrix, initializationOuterWeightSubtupleToMatrix,
      initializationOuterWeightCoordinate, Function.comp_apply]
  · intro z
    rfl

theorem measurable_initializationOuterWeightMatrix (n r : ℕ) :
    Measurable (initializationOuterWeightMatrix n r) := by
  unfold initializationOuterWeightMatrix
  exact measurable_pi_lambda _ fun k => measurable_pi_lambda _ fun i =>
    measurable_pi_apply _

theorem initialization_outerWeightMatrix_hasCondDistrib
    (n r : ℕ) :
    HasCondDistrib
      (initializationOuterWeightMatrix n r)
      (outerWeightMatrixEnvironmentTuple n r)
      (Kernel.const
        ((Finset.univ \ initializationOuterWeightCoordinates n r :
          Finset (InitializationCoordinate n r)) → ℝ)
        ((initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterWeightMatrix n r)))
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  have hEnvironment : Measurable (outerWeightMatrixEnvironmentTuple n r) := by
    unfold outerWeightMatrixEnvironmentTuple
    exact measurable_pi_lambda _
      (fun q => measurable_pi_apply (q : InitializationCoordinate n r))
  have hMatrix : Measurable (initializationOuterWeightMatrix n r) :=
    measurable_initializationOuterWeightMatrix n r
  refine ⟨(hEnvironment.prodMk hMatrix).aemeasurable, ?_⟩
  change (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
      (fun z => (outerWeightMatrixEnvironmentTuple n r z,
        initializationOuterWeightMatrix n r z)) = _
  rw [Measure.compProd_const]
  exact (initialization_outerWeightMatrix_indepFun_environment n r).symm.map_prod_eq_prod_map_map
    hEnvironment.aemeasurable hMatrix.aemeasurable

end

end MMNNTrain
