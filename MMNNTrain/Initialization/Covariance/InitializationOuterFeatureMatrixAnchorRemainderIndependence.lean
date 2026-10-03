import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixConditionalLaw
import MMNNTrain.Initialization.ProbabilityBounds.InitializationParametricConditionalLaw

/-!
Independence of a selected block of initialized outer feature rows from its
complement.  This is the finite row-splitting interface used to freeze anchor
rows before concentrating the remaining rows.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The complete phase/weight rows indexed by a selected anchor block. -/
def initializationOuterFeatureAnchorRows (n r : ℕ) (S : Finset (Fin n))
    (z : InitializationCoordinate n r → ℝ) : S → ℝ × (Fin r → ℝ) :=
  fun k ↦ initializationOuterFeatureRowPair n r k z

/-- The complete phase/weight rows outside a selected anchor block. -/
def initializationOuterFeatureRemainderRows (n r : ℕ) (S : Finset (Fin n))
    (z : InitializationCoordinate n r → ℝ) : (Finset.univ \ S : Finset (Fin n)) → ℝ × (Fin r → ℝ) :=
  fun k ↦ initializationOuterFeatureRowPair n r k z

/-- Selected complete outer rows are measurable. -/
theorem measurable_initializationOuterFeatureAnchorRows (n r : ℕ) (S : Finset (Fin n)) :
    Measurable (initializationOuterFeatureAnchorRows n r S) := by
  unfold initializationOuterFeatureAnchorRows initializationOuterFeatureRowPair
  exact measurable_pi_lambda _ fun _ ↦
    (measurable_pi_apply _).prodMk
      (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)

/-- Complementary complete outer rows are measurable. -/
theorem measurable_initializationOuterFeatureRemainderRows (n r : ℕ) (S : Finset (Fin n)) :
    Measurable (initializationOuterFeatureRemainderRows n r S) := by
  unfold initializationOuterFeatureRemainderRows initializationOuterFeatureRowPair
  exact measurable_pi_lambda _ fun _ ↦
    (measurable_pi_apply _).prodMk
      (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)

/-- A finite anchor block of complete outer rows is independent of the
remaining complete outer rows. -/
theorem initialization_outerFeatureAnchorRows_indepFun_remainderRows
    (n r : ℕ) (S : Finset (Fin n)) :
    IndepFun
      (initializationOuterFeatureAnchorRows n r S)
      (initializationOuterFeatureRemainderRows n r S)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  have hRow : ∀ k : Fin n, Measurable (initializationOuterFeatureRowPair n r k) := by
    intro k
    unfold initializationOuterFeatureRowPair
    exact (measurable_pi_apply _).prodMk
      (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)
  change IndepFun
    (fun z (k : S) ↦ initializationOuterFeatureRowPair n r k z)
    (fun z (k : (Finset.univ \ S : Finset (Fin n))) ↦
      initializationOuterFeatureRowPair n r k z)
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
  exact (initialization_outerFeatureRowPair_iIndepFun n r).indepFun_finset S (Finset.univ \ S)
    Finset.disjoint_sdiff hRow

/-- The complementary complete rows have the finite product of their literal
row laws. -/
theorem initialization_outerFeatureRemainderRows_map_eq_pi_rowPair
    (n r : ℕ) (S : Finset (Fin n)) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureRemainderRows n r S) =
      Measure.pi fun k : (Finset.univ \ S : Finset (Fin n)) ↦
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k) := by
  have hRow : ∀ k : Fin n, Measurable (initializationOuterFeatureRowPair n r k) := by
    intro k
    unfold initializationOuterFeatureRowPair
    exact (measurable_pi_apply _).prodMk
      (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)
  have hIndependent : iIndepFun
      (fun (k : (Finset.univ \ S : Finset (Fin n))) z ↦
        initializationOuterFeatureRowPair n r k z)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) :=
    iIndepFun.precomp Subtype.val_injective
      (initialization_outerFeatureRowPair_iIndepFun n r)
  change (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
        (fun z (k : (Finset.univ \ S : Finset (Fin n))) ↦
          initializationOuterFeatureRowPair n r k z) = _
  exact hIndependent.map_fun_eq_pi_map (fun k ↦ (hRow k).aemeasurable)

/-- The projection of a complete row array onto a selected anchor block. -/
def initializationOuterFeatureAnchorProjection {n r : ℕ} (S : Finset (Fin n)) :
    (Fin n → ℝ × (Fin r → ℝ)) → S → ℝ × (Fin r → ℝ) :=
  fun rows k ↦ rows k

/-- The projection of a complete row array onto the complementary rows. -/
def initializationOuterFeatureRemainderProjection {n r : ℕ} (S : Finset (Fin n)) :
    (Fin n → ℝ × (Fin r → ℝ)) →
      (Finset.univ \ S : Finset (Fin n)) → ℝ × (Fin r → ℝ) :=
  fun rows k ↦ rows k

private theorem measurable_initializationOuterFeatureAnchorProjection
    {n r : ℕ} (S : Finset (Fin n)) :
    Measurable (initializationOuterFeatureAnchorProjection (r := r) S) := by
  unfold initializationOuterFeatureAnchorProjection
  exact measurable_pi_lambda _ fun k ↦ measurable_pi_apply (k : Fin n)

private theorem measurable_initializationOuterFeatureRemainderProjection
    {n r : ℕ} (S : Finset (Fin n)) :
    Measurable (initializationOuterFeatureRemainderProjection (r := r) S) := by
  unfold initializationOuterFeatureRemainderProjection
  exact measurable_pi_lambda _ fun k ↦ measurable_pi_apply (k : Fin n)

/-- The selected-anchor and complementary-row pair has a constant conditional
law given the common non-outer-feature environment. -/
def initializationOuterFeatureAnchorRemainderConditionalKernel (n r : ℕ)
    (S : Finset (Fin n)) :
    Kernel
      ((Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ)
      ((S → ℝ × (Fin r → ℝ)) ×
        ((Finset.univ \ S : Finset (Fin n)) → ℝ × (Fin r → ℝ))) :=
  Kernel.const
    ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    ((initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
      (fun z ↦
        (initializationOuterFeatureAnchorRows n r S z,
          initializationOuterFeatureRemainderRows n r S z)))

/-- After the common non-outer-feature environment is fixed, the joint law of
the selected anchor rows and their complement remains their unconditional law. -/
theorem initialization_outerFeatureAnchorRemainder_hasCondDistrib
    (n r : ℕ) (S : Finset (Fin n)) :
    HasCondDistrib
      (fun z ↦
        (initializationOuterFeatureAnchorRows n r S z,
          initializationOuterFeatureRemainderRows n r S z))
      (outerFeatureMatrixEnvironmentTuple n r)
      (initializationOuterFeatureAnchorRemainderConditionalKernel n r S)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  let projection : (Fin n → ℝ × (Fin r → ℝ)) →
      ((S → ℝ × (Fin r → ℝ)) ×
        ((Finset.univ \ S : Finset (Fin n)) → ℝ × (Fin r → ℝ))) := fun rows ↦
    (initializationOuterFeatureAnchorProjection (r := r) S rows,
      initializationOuterFeatureRemainderProjection (r := r) S rows)
  have hprojection : Measurable projection := by
    exact (measurable_initializationOuterFeatureAnchorProjection (r := r) S).prodMk
      (measurable_initializationOuterFeatureRemainderProjection (r := r) S)
  have hIndependent :=
    (initialization_outerFeatureMatrix_indepFun_environment n r).comp hprojection measurable_id
  change IndepFun
    (fun z ↦
      (initializationOuterFeatureAnchorRows n r S z,
        initializationOuterFeatureRemainderRows n r S z))
    (outerFeatureMatrixEnvironmentTuple n r)
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)) at hIndependent
  exact IndepFun.hasCondDistrib_const hIndependent.symm
    (by
      unfold outerFeatureMatrixEnvironmentTuple
      exact measurable_pi_lambda _
        (fun j ↦ measurable_pi_apply (j : InitializationCoordinate n r)))
    ((measurable_initializationOuterFeatureAnchorRows n r S).prodMk
      (measurable_initializationOuterFeatureRemainderRows n r S))

/-- The kernel for the complementary rows after fixing both the common
environment and the selected anchor block. -/
def initializationOuterFeatureRemainderGivenAnchorEnvironmentKernel (n r : ℕ)
    (S : Finset (Fin n)) :
    Kernel
      (((Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) ×
        (S → ℝ × (Fin r → ℝ)))
      ((Finset.univ \ S : Finset (Fin n)) → ℝ × (Fin r → ℝ)) :=
  Kernel.prodMkRight (S → ℝ × (Fin r → ℝ))
    (initializationOuterFeatureAnchorRemainderConditionalKernel n r S).snd

/-- Every fiber of the complementary-row conditional kernel is the literal
finite product of the complementary row laws. -/
theorem initializationOuterFeatureRemainderGivenAnchorEnvironmentKernel_apply
    (n r : ℕ) (S : Finset (Fin n))
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (a : S → ℝ × (Fin r → ℝ)) :
    initializationOuterFeatureRemainderGivenAnchorEnvironmentKernel n r S (e, a) =
      Measure.pi fun k : (Finset.univ \ S : Finset (Fin n)) ↦
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k) := by
  have hpair : Measurable (fun z : InitializationCoordinate n r → ℝ ↦
      (initializationOuterFeatureAnchorRows n r S z,
        initializationOuterFeatureRemainderRows n r S z)) :=
    (measurable_initializationOuterFeatureAnchorRows n r S).prodMk
      (measurable_initializationOuterFeatureRemainderRows n r S)
  unfold initializationOuterFeatureRemainderGivenAnchorEnvironmentKernel
    initializationOuterFeatureAnchorRemainderConditionalKernel
  rw [Kernel.prodMkRight_apply, Kernel.snd_apply, Kernel.const_apply,
    Measure.map_map measurable_snd hpair]
  change (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureRemainderRows n r S) = _
  exact initialization_outerFeatureRemainderRows_map_eq_pi_rowPair n r S

/-- The complementary rows retain their conditional law after both the common
environment and a disjoint anchor block have been fixed. -/
theorem initialization_outerFeatureRemainderRows_hasCondDistrib_anchorEnvironment
    (n r : ℕ) (S : Finset (Fin n)) :
    HasCondDistrib
      (initializationOuterFeatureRemainderRows n r S)
      (fun z ↦
        (outerFeatureMatrixEnvironmentTuple n r z,
          initializationOuterFeatureAnchorRows n r S z))
      (initializationOuterFeatureRemainderGivenAnchorEnvironmentKernel n r S)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let pair := fun z ↦
    (initializationOuterFeatureAnchorRows n r S z,
      initializationOuterFeatureRemainderRows n r S z)
  have hpair : Measurable pair := by
    exact (measurable_initializationOuterFeatureAnchorRows n r S).prodMk
      (measurable_initializationOuterFeatureRemainderRows n r S)
  let _ : IsProbabilityMeasure (μ.map pair) :=
    Measure.isProbabilityMeasure_map hpair.aemeasurable
  let _ : IsMarkovKernel
      (initializationOuterFeatureAnchorRemainderConditionalKernel n r S) := by
    unfold initializationOuterFeatureAnchorRemainderConditionalKernel
    infer_instance
  apply HasCondDistrib.snd_given_fst_of_fiber_indep μ
    (outerFeatureMatrixEnvironmentTuple n r) pair
    (initializationOuterFeatureAnchorRemainderConditionalKernel n r S)
    (initialization_outerFeatureAnchorRemainder_hasCondDistrib n r S)
  intro e
  apply indepFun_map_of_indepFun_comp hpair measurable_fst measurable_snd
  change IndepFun
    (initializationOuterFeatureAnchorRows n r S)
    (initializationOuterFeatureRemainderRows n r S) μ
  exact initialization_outerFeatureAnchorRows_indepFun_remainderRows n r S

end

end MMNNTrain
