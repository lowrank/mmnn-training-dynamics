import MMNNTrain.Model.Initialization.InitializationIndependence
import MMNNTrain.Model.Initialization.InitializationMarginals
import Mathlib.Probability.HasCondDistrib

/-!
The complete initialized outer-bias vector, exposed against all non-bias
initialization coordinates.  Its conditional law is the exact finite product
of the full-period phase law.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- All scalar outer-bias coordinates. -/
def initializationOuterBiasCoordinates (n r : ℕ) :
    Finset (InitializationCoordinate n r) :=
  Finset.univ.image fun k : Fin n => InitializationCoordinate.outerBias k

/-- The inclusion of an outer-bias index into the outer-bias coordinate block. -/
def initializationOuterBiasCoordinate (n r : ℕ) (k : Fin n) :
    initializationOuterBiasCoordinates n r :=
  ⟨.outerBias k, Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩⟩

/-- The initialized full outer-bias vector. -/
def initializationOuterBiasVector (n r : ℕ)
    (z : InitializationCoordinate n r → ℝ) : Fin n → ℝ :=
  fun k ↦ z (.outerBias k)

/-- Reindex a tuple on all outer biases as its usual finite vector. -/
def initializationOuterBiasSubtupleToVector (n r : ℕ)
    (a : initializationOuterBiasCoordinates n r → ℝ) : Fin n → ℝ :=
  fun k ↦ a (initializationOuterBiasCoordinate n r k)

/-- The complete finite tuple of initialization coordinates outside all outer
biases. -/
def outerBiasVectorEnvironmentTuple (n r : ℕ)
    (z : InitializationCoordinate n r → ℝ) :
    ((Finset.univ \ initializationOuterBiasCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) :=
  fun j ↦ z j

/-- All initialized outer biases are jointly independent. -/
theorem initialization_outerBias_iIndepFun (n r : ℕ) :
    iIndepFun (fun k z ↦ initializationOuterBiasVector n r z k)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  apply (initialization_iIndepFun n r).precomp
  intro i j hij
  injection hij

/-- Exact finite product law of the initialized outer-bias vector. -/
theorem initialization_outerBiasVector_hasLaw_pi (n r : ℕ) :
    HasLaw (initializationOuterBiasVector n r)
      (Measure.pi fun _ : Fin n => fullPeriodUniformMeasure)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  exact (initialization_outerBias_iIndepFun n r).hasLaw_pi
    (fun k ↦ initialization_outerBias_hasLaw n r k)

/-- The full outer-bias vector is independent of every non-bias initialization
coordinate. -/
theorem initialization_outerBiasVector_indepFun_environment
    (n r : ℕ) :
    IndepFun (initializationOuterBiasVector n r)
      (outerBiasVectorEnvironmentTuple n r)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  have h := (initialization_iIndepFun n r).indepFun_finset
    (initializationOuterBiasCoordinates n r)
    (Finset.univ \ initializationOuterBiasCoordinates n r)
    Finset.disjoint_sdiff
    (fun j ↦ measurable_pi_apply (j : InitializationCoordinate n r))
  have hreindex : Measurable (initializationOuterBiasSubtupleToVector n r) := by
    change Measurable (fun a : initializationOuterBiasCoordinates n r → ℝ =>
      fun k : Fin n ↦ a (initializationOuterBiasCoordinate n r k))
    exact measurable_pi_lambda _
      (fun k ↦ measurable_pi_apply (initializationOuterBiasCoordinate n r k))
  let h' := h.comp hreindex measurable_id
  refine h'.congr (Filter.Eventually.of_forall ?_) (Filter.Eventually.of_forall ?_)
  · intro z
    funext k
    simp [initializationOuterBiasVector, initializationOuterBiasSubtupleToVector,
      initializationOuterBiasCoordinate, Function.comp_apply]
  · intro z
    rfl

/-- Conditional on every non-bias initialization coordinate, the complete
outer-bias vector retains its exact unconditional product law. -/
theorem initialization_outerBiasVector_hasCondDistrib
    (n r : ℕ) :
    HasCondDistrib
      (initializationOuterBiasVector n r)
      (outerBiasVectorEnvironmentTuple n r)
      (Kernel.const
        ((Finset.univ \ initializationOuterBiasCoordinates n r :
          Finset (InitializationCoordinate n r)) → ℝ)
        (Measure.pi fun _ : Fin n => fullPeriodUniformMeasure))
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  have hEnvironment : Measurable (outerBiasVectorEnvironmentTuple n r) := by
    unfold outerBiasVectorEnvironmentTuple
    exact measurable_pi_lambda _
      (fun j ↦ measurable_pi_apply (j : InitializationCoordinate n r))
  have hBias : Measurable (initializationOuterBiasVector n r) := by
    unfold initializationOuterBiasVector
    exact measurable_pi_lambda _ (fun _ ↦ measurable_pi_apply _)
  refine ⟨(hEnvironment.prodMk hBias).aemeasurable, ?_⟩
  change (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
      (fun z ↦ (outerBiasVectorEnvironmentTuple n r z,
        initializationOuterBiasVector n r z)) = _
  let _ : IsProbabilityMeasure fullPeriodUniformMeasure :=
    IsProbabilityMeasure.mk fullPeriodUniformMeasure_univ
  rw [Measure.compProd_const]
  rw [← (initialization_outerBiasVector_hasLaw_pi n r).map_eq]
  exact
    (initialization_outerBiasVector_indepFun_environment n r).symm.map_prod_eq_prod_map_map
      hEnvironment.aemeasurable hBias.aemeasurable

end

end MMNNTrain
