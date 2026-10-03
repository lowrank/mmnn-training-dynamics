import MMNNTrain.Initialization.Covariance.InitializationOuterBiasVectorConditionalLaw
import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureRowConditionalLaw
import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightMatrixConditionalLaw
import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightRowsFiberIndependence
import MMNNTrain.Scaffold.Probability.SmallBall.FiniteIndependentAmplification

/-!
The complete initialized outer feature block, consisting of every outer phase
and every outer-weight row, against its common complementary environment.

This is the correct conditioning interface for a later row-wise concentration
argument: it leaves complete pairs `(B_k, W_k)` random.  It does not yet prove
their finite-product law; that is a separate reindexing step.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- All initialization coordinates used by the complete outer feature block. -/
def initializationOuterFeatureCoordinates (n r : ℕ) :
    Finset (InitializationCoordinate n r) :=
  initializationOuterBiasCoordinates n r ∪ initializationOuterWeightCoordinates n r

/-- The complete array of initialized outer phase/weight pairs. -/
def initializationOuterFeatureMatrix (n r : ℕ)
    (z : InitializationCoordinate n r → ℝ) : Fin n → ℝ × (Fin r → ℝ) :=
  fun k ↦ initializationOuterFeatureRowPair n r k z

/-- The complete outer-bias vector is independent of the complete
outer-weight matrix. -/
theorem initialization_outerBiasVector_indepFun_outerWeightMatrix
    (n r : ℕ) :
    IndepFun (initializationOuterBiasVector n r)
      (initializationOuterWeightMatrix n r)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  have h := (initialization_iIndepFun n r).indepFun_finset
    (initializationOuterBiasCoordinates n r)
    (initializationOuterWeightCoordinates n r)
    (by simp [initializationOuterBiasCoordinates, initializationOuterWeightCoordinates,
      Finset.disjoint_left])
    (fun j ↦ measurable_pi_apply (j : InitializationCoordinate n r))
  have hBias : Measurable (initializationOuterBiasSubtupleToVector n r) := by
    exact measurable_pi_lambda _
      (fun k ↦ measurable_pi_apply (initializationOuterBiasCoordinate n r k))
  have hWeight : Measurable (initializationOuterWeightSubtupleToMatrix n r) := by
    exact measurable_pi_lambda _ fun k ↦ measurable_pi_lambda _ fun i ↦
      measurable_pi_apply (initializationOuterWeightCoordinate n r k i)
  let h' := h.comp hBias hWeight
  refine h'.congr (Filter.Eventually.of_forall ?_) (Filter.Eventually.of_forall ?_)
  · intro z
    funext k
    simp [initializationOuterBiasVector, initializationOuterBiasSubtupleToVector,
      initializationOuterBiasCoordinate, Function.comp_apply]
  · intro z
    funext k i
    simp [initializationOuterWeightMatrix, initializationOuterWeightSubtupleToMatrix,
      initializationOuterWeightCoordinate, Function.comp_apply]

/-- Reindex the full outer-feature coordinate block as an array of row pairs. -/
def initializationOuterFeatureSubtupleToMatrix (n r : ℕ)
    (a : initializationOuterFeatureCoordinates n r → ℝ) : Fin n → ℝ × (Fin r → ℝ) :=
  fun k ↦
    (a ⟨.outerBias k, Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)⟩,
      fun i ↦ a ⟨.outerWeight k i, Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(k, i), Finset.mem_univ _, rfl⟩)⟩)

/-- The common initialization environment after every outer phase and
outer-weight coordinate has been removed. -/
def outerFeatureMatrixEnvironmentTuple (n r : ℕ)
    (z : InitializationCoordinate n r → ℝ) :
    ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) :=
  fun j ↦ z j

/-- The complete outer feature matrix is independent of its common
complementary initialization environment. -/
theorem initialization_outerFeatureMatrix_indepFun_environment
    (n r : ℕ) :
    IndepFun (initializationOuterFeatureMatrix n r)
      (outerFeatureMatrixEnvironmentTuple n r)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  have h := (initialization_iIndepFun n r).indepFun_finset
    (initializationOuterFeatureCoordinates n r)
    (Finset.univ \ initializationOuterFeatureCoordinates n r)
    Finset.disjoint_sdiff
    (fun j ↦ measurable_pi_apply (j : InitializationCoordinate n r))
  have hreindex : Measurable (initializationOuterFeatureSubtupleToMatrix n r) := by
    unfold initializationOuterFeatureSubtupleToMatrix
    refine measurable_pi_lambda _ fun k ↦ ?_
    exact (measurable_pi_apply _).prodMk
      (measurable_pi_lambda _ fun i ↦ measurable_pi_apply _)
  let h' := h.comp hreindex measurable_id
  refine h'.congr (Filter.Eventually.of_forall ?_) (Filter.Eventually.of_forall ?_)
  · intro z
    rfl
  · intro z
    rfl

/-- Measurability of the complete outer phase/weight row array. -/
theorem measurable_initializationOuterFeatureMatrix (n r : ℕ) :
    Measurable (initializationOuterFeatureMatrix n r) := by
  unfold initializationOuterFeatureMatrix initializationOuterFeatureRowPair
  exact measurable_pi_lambda _ fun _ ↦
    (measurable_pi_apply _).prodMk
      (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)

/-- Conditional on the common non-outer-feature environment, the full array
of outer phase/weight rows retains its unconditional law. -/
theorem initialization_outerFeatureMatrix_hasCondDistrib
    (n r : ℕ) :
    HasCondDistrib
      (initializationOuterFeatureMatrix n r)
      (outerFeatureMatrixEnvironmentTuple n r)
      (Kernel.const
        ((Finset.univ \ initializationOuterFeatureCoordinates n r :
          Finset (InitializationCoordinate n r)) → ℝ)
        ((initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureMatrix n r)))
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  have hEnvironment : Measurable (outerFeatureMatrixEnvironmentTuple n r) := by
    unfold outerFeatureMatrixEnvironmentTuple
    exact measurable_pi_lambda _
      (fun j ↦ measurable_pi_apply (j : InitializationCoordinate n r))
  have hMatrix : Measurable (initializationOuterFeatureMatrix n r) :=
    measurable_initializationOuterFeatureMatrix n r
  refine ⟨(hEnvironment.prodMk hMatrix).aemeasurable, ?_⟩
  change (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
      (fun z ↦ (outerFeatureMatrixEnvironmentTuple n r z,
        initializationOuterFeatureMatrix n r z)) = _
  rw [Measure.compProd_const]
  exact
    (initialization_outerFeatureMatrix_indepFun_environment n r).symm.map_prod_eq_prod_map_map
      hEnvironment.aemeasurable hMatrix.aemeasurable

/-- The raw initialized phase and weight in one complete outer row have their
literal product law. -/
theorem initialization_outerFeatureRowPair_hasLaw
    (n r : ℕ) (k : Fin n) :
    HasLaw (initializationOuterFeatureRowPair n r k)
      (fullPeriodUniformMeasure.prod
        ((initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterWeightRowVector n r k)))
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  have hIndep : IndepFun (fun z ↦ z (.outerBias k))
      (initializationOuterWeightRowVector n r k)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
    let h' := (initialization_outerBiasVector_indepFun_outerWeightMatrix n r).comp
      (measurable_pi_apply k) (measurable_pi_apply k)
    refine h'.congr (Filter.Eventually.of_forall ?_) (Filter.Eventually.of_forall ?_)
    · intro z
      change (initializationOuterBiasVector n r z) k = z (.outerBias k)
      rfl
    · intro z
      change (initializationOuterWeightMatrix n r z) k =
        initializationOuterWeightRowVector n r k z
      rfl
  have hWeight : HasLaw (initializationOuterWeightRowVector n r k)
      ((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterWeightRowVector n r k))
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) :=
    ⟨(measurable_initializationOuterWeightRowVector n r k).aemeasurable, rfl⟩
  refine (IndepFun.hasLaw_prod (initialization_outerBias_hasLaw n r k) hWeight hIndep).congr
    (Filter.Eventually.of_forall ?_)
  intro z
  rfl

/-- The complete outer phase/weight row array has the finite product of its
complete-row laws. -/
theorem initialization_outerFeatureMatrix_map_eq_pi_rowPair
    (n r : ℕ) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureMatrix n r) =
      Measure.pi fun k ↦ (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k) := by
  let ν : Fin n → Measure (Fin r → ℝ) := fun k ↦
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
      (initializationOuterWeightRowVector n r k)
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ (Fin r → ℝ) (Fin n)
  have hBias : Measurable (initializationOuterBiasVector n r) := by
    unfold initializationOuterBiasVector
    exact measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _
  have hWeight : Measurable (initializationOuterWeightMatrix n r) :=
    measurable_initializationOuterWeightMatrix n r
  have hBW : Measurable (fun z ↦ (initializationOuterBiasVector n r z,
      initializationOuterWeightMatrix n r z)) := hBias.prodMk hWeight
  have hBW_law : (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
        (fun z ↦ (initializationOuterBiasVector n r z,
          initializationOuterWeightMatrix n r z)) =
      (Measure.pi fun _ : Fin n ↦ fullPeriodUniformMeasure).prod (Measure.pi ν) := by
    dsimp only [ν]
    rw [← (initialization_outerBiasVector_hasLaw_pi n r).map_eq,
      ← initialization_outerWeightMatrix_map_eq_pi_rowVector]
    exact
      (initialization_outerBiasVector_indepFun_outerWeightMatrix n r).map_prod_eq_prod_map_map
        hBias.aemeasurable hWeight.aemeasurable
  let _ : IsProbabilityMeasure fullPeriodUniformMeasure :=
    IsProbabilityMeasure.mk fullPeriodUniformMeasure_univ
  have hpack := measurePreserving_arrowProdEquivProdArrow ℝ (Fin r → ℝ) (Fin n)
    (fun _ ↦ fullPeriodUniformMeasure) ν
  have hPacked : (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureMatrix n r) =
      Measure.pi (fun k ↦ fullPeriodUniformMeasure.prod (ν k)) := by
    calc
      (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureMatrix n r) =
        ((initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).map
          (fun z ↦ (initializationOuterBiasVector n r z,
            initializationOuterWeightMatrix n r z))).map e.symm := by
          rw [Measure.map_map e.symm.measurable hBW]
          rfl
      _ = ((Measure.pi fun _ : Fin n ↦ fullPeriodUniformMeasure).prod
          (Measure.pi ν)).map e.symm := by rw [hBW_law]
      _ = Measure.pi (fun k ↦ fullPeriodUniformMeasure.prod (ν k)) := by
          rw [← hpack.map_eq, Measure.map_map e.symm.measurable e.measurable,
            e.symm_comp_self, Measure.map_id]
  calc
    (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureMatrix n r) =
      Measure.pi (fun k ↦ fullPeriodUniformMeasure.prod (ν k)) := hPacked
    _ = Measure.pi fun k ↦ (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k) := by
        have hRow : (fun k ↦ fullPeriodUniformMeasure.prod (ν k)) =
            (fun k ↦ (initializationProbabilitySpace n r :
              Measure (InitializationCoordinate n r → ℝ)).map
              (initializationOuterFeatureRowPair n r k)) := by
          funext k
          dsimp only [ν]
          exact (initialization_outerFeatureRowPair_hasLaw n r k).map_eq.symm
        rw [hRow]

/-- Complete initialized outer phase/weight rows are jointly independent. -/
theorem initialization_outerFeatureRowPair_iIndepFun
    (n r : ℕ) :
    iIndepFun (fun k z ↦ initializationOuterFeatureRowPair n r k z)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  apply (iIndepFun_iff_map_fun_eq_pi_map
    (fun k ↦ (initialization_outerFeatureRowPair_hasLaw n r k).aemeasurable)).mpr
  change (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
      (initializationOuterFeatureMatrix n r) = _
  exact initialization_outerFeatureMatrix_map_eq_pi_rowPair n r

/-- The common-environment conditional law of the complete outer feature
array is the finite product of its complete-row laws. -/
theorem initialization_outerFeatureMatrix_hasCondDistrib_pi_rowPair
    (n r : ℕ) :
    HasCondDistrib
      (initializationOuterFeatureMatrix n r)
      (outerFeatureMatrixEnvironmentTuple n r)
      (Kernel.const
        ((Finset.univ \ initializationOuterFeatureCoordinates n r :
          Finset (InitializationCoordinate n r)) → ℝ)
        (Measure.pi fun k ↦ (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k)))
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  simpa only [initialization_outerFeatureMatrix_map_eq_pi_rowPair] using
    initialization_outerFeatureMatrix_hasCondDistrib n r

/-- After the common non-outer-feature environment is fixed, the literal
outer phase/weight rows are independent in the conditional product kernel. -/
theorem initialization_outerFeatureMatrix_kernel_iIndepFun_rowPair
    (n r : ℕ) :
    Kernel.iIndepFun
      (fun k (rows : Fin n → ℝ × (Fin r → ℝ)) ↦ rows k)
      (Kernel.const
        ((Finset.univ \ initializationOuterFeatureCoordinates n r :
          Finset (InitializationCoordinate n r)) → ℝ)
        (Measure.pi fun k ↦ (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k)))
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (outerFeatureMatrixEnvironmentTuple n r)) := by
  let _ : ∀ k : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  simpa only [id_eq] using
    (kernel_iIndepFun_const_of_iIndepFun
      (ν := (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map (outerFeatureMatrixEnvironmentTuple n r))
      (iIndepFun_pi (X := fun _ : Fin n ↦ id) fun _ ↦ measurable_id.aemeasurable))

end

end MMNNTrain
