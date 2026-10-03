import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightRowConditionalLaw

/-!
The joint initialized outer phase and outer-weight row, exposed against its
complete finite complementary environment.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The outer phase together with one complete outer-weight row. -/
def initializationOuterFeatureRowCoordinates (n r : ℕ) (k : Fin n) :
    Finset (InitializationCoordinate n r) :=
  insert (.outerBias k) (initializationOuterWeightRowCoordinates n r k)

/-- One outer phase together with its outer-weight vector. -/
def initializationOuterFeatureRowPair (n r : ℕ) (k : Fin n)
    (z : InitializationCoordinate n r → ℝ) : ℝ × (Fin r → ℝ) :=
  (z (.outerBias k), initializationOuterWeightRowVector n r k z)

/-- Reindex the finite outer-feature row block as a phase/weight pair. -/
def initializationOuterFeatureRowSubtupleToPair (n r : ℕ) (k : Fin n)
    (a : initializationOuterFeatureRowCoordinates n r k → ℝ) : ℝ × (Fin r → ℝ) :=
  (a ⟨.outerBias k, Finset.mem_insert_self _ _⟩,
    fun i ↦ a ⟨.outerWeight k i, Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)⟩)

/-- The coordinates outside one outer phase/weight row. -/
def outerFeatureRowEnvironmentTuple (n r : ℕ) (k : Fin n)
    (z : InitializationCoordinate n r → ℝ) :
    ((Finset.univ \ initializationOuterFeatureRowCoordinates n r k :
      Finset (InitializationCoordinate n r)) → ℝ) :=
  fun j ↦ z j

/-- One outer phase/weight row is independent of its complete complement. -/
theorem initialization_outerFeatureRowPair_indepFun_environment
    (n r : ℕ) (k : Fin n) :
    IndepFun (initializationOuterFeatureRowPair n r k)
      (outerFeatureRowEnvironmentTuple n r k)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  have h := (initialization_iIndepFun n r).indepFun_finset
    (initializationOuterFeatureRowCoordinates n r k)
    (Finset.univ \ initializationOuterFeatureRowCoordinates n r k)
    Finset.disjoint_sdiff
    (fun j ↦ measurable_pi_apply (j : InitializationCoordinate n r))
  have hreindex : Measurable (initializationOuterFeatureRowSubtupleToPair n r k) := by
    exact (measurable_pi_apply _).prodMk
      (measurable_pi_lambda _ fun i ↦ measurable_pi_apply _)
  let h' := h.comp hreindex measurable_id
  refine h'.congr (Filter.Eventually.of_forall ?_) (Filter.Eventually.of_forall ?_)
  · intro z
    change initializationOuterFeatureRowSubtupleToPair n r k (fun j ↦ z j) =
      initializationOuterFeatureRowPair n r k z
    rfl
  · intro z
    rfl

/-- The joint outer phase/weight row retains its unconditional law after
conditioning on every complementary initialization coordinate. -/
theorem initialization_outerFeatureRowPair_hasCondDistrib
    (n r : ℕ) (k : Fin n) :
    HasCondDistrib
      (initializationOuterFeatureRowPair n r k)
      (outerFeatureRowEnvironmentTuple n r k)
      (Kernel.const
        ((Finset.univ \ initializationOuterFeatureRowCoordinates n r k :
          Finset (InitializationCoordinate n r)) → ℝ)
        ((initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k)))
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  have hEnvironment : Measurable (outerFeatureRowEnvironmentTuple n r k) := by
    unfold outerFeatureRowEnvironmentTuple
    exact measurable_pi_lambda _
      (fun j ↦ measurable_pi_apply (j : InitializationCoordinate n r))
  have hPair : Measurable (initializationOuterFeatureRowPair n r k) := by
    exact (measurable_pi_apply _).prodMk
      (measurable_pi_lambda _ fun i ↦ measurable_pi_apply _)
  refine ⟨(hEnvironment.prodMk hPair).aemeasurable, ?_⟩
  change (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
      (fun z ↦ (outerFeatureRowEnvironmentTuple n r k z,
        initializationOuterFeatureRowPair n r k z)) = _
  rw [Measure.compProd_const]
  exact
    (initialization_outerFeatureRowPair_indepFun_environment n r k).symm.map_prod_eq_prod_map_map
      hEnvironment.aemeasurable hPair.aemeasurable

end
end MMNNTrain
