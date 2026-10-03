import MMNNTrain.Initialization.Covariance.InitializationOuterBiasVectorConditionalLaw
import MMNNTrain.Initialization.ProbabilityBounds.InitializationParametricConditionalLaw

/-!
Conditional laws for measurable functionals of the complete outer-bias fiber.
The non-bias initialization environment is a parameter, while the full bias
vector has its exact finite product phase law on every fiber.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The conditional kernel obtained by sampling the complete outer-bias vector
from its product phase law and applying a measurable fiber functional. -/
def initializationOuterBiasFiberParametricConditionalKernel
    (n r : ℕ) {Y : Type*} [MeasurableSpace Y]
    (f : ((Finset.univ \ initializationOuterBiasCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) × (Fin n → ℝ) → Y) :
    Kernel ((Finset.univ \ initializationOuterBiasCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) Y :=
  ((Kernel.id ×ₖ Kernel.const
    ((Finset.univ \ initializationOuterBiasCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (Measure.pi fun _ : Fin n => fullPeriodUniformMeasure)).map f)

/-- Given the complete non-bias environment, every measurable functional of
that environment and the full outer-bias vector has the explicit product-fiber
conditional law. -/
theorem initialization_outerBiasFiberParametric_hasCondDistrib
    (n r : ℕ) {Y : Type*} [MeasurableSpace Y]
    (f : ((Finset.univ \ initializationOuterBiasCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) × (Fin n → ℝ) → Y)
    (hf : Measurable f) :
    HasCondDistrib
      (fun z : InitializationCoordinate n r → ℝ ↦
        f (outerBiasVectorEnvironmentTuple n r z, initializationOuterBiasVector n r z))
      (outerBiasVectorEnvironmentTuple n r)
      (initializationOuterBiasFiberParametricConditionalKernel n r f)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  unfold initializationOuterBiasFiberParametricConditionalKernel
  rw [← (initialization_outerBiasVector_hasLaw_pi n r).map_eq]
  exact IndepFun.hasCondDistrib_parametric_map
    (initialization_outerBiasVector_indepFun_environment n r)
    (by
      unfold outerBiasVectorEnvironmentTuple
      exact measurable_pi_lambda _
        (fun j ↦ measurable_pi_apply (j : InitializationCoordinate n r)))
    (by
      unfold initializationOuterBiasVector
      exact measurable_pi_lambda _ (fun _ ↦ measurable_pi_apply _))
    f hf

/-- Evaluation of the outer-bias fiber conditional kernel at a fixed non-bias
environment is the pushforward of the exact product phase law. -/
theorem initializationOuterBiasFiberParametricConditionalKernel_apply
    (n r : ℕ) {Y : Type*} [MeasurableSpace Y]
    (f : ((Finset.univ \ initializationOuterBiasCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) × (Fin n → ℝ) → Y)
    (hf : Measurable f)
    (e : (Finset.univ \ initializationOuterBiasCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) :
    initializationOuterBiasFiberParametricConditionalKernel n r f e =
      (Measure.pi fun _ : Fin n => fullPeriodUniformMeasure).map (fun b ↦ f (e, b)) := by
  let _ : IsProbabilityMeasure fullPeriodUniformMeasure :=
    IsProbabilityMeasure.mk fullPeriodUniformMeasure_univ
  unfold initializationOuterBiasFiberParametricConditionalKernel
  rw [Kernel.map_apply _ hf, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
    Measure.dirac_prod]
  have hmk : Measurable (Prod.mk e : (Fin n → ℝ) →
      ((Finset.univ \ initializationOuterBiasCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) × (Fin n → ℝ)) :=
    measurable_const.prodMk measurable_id
  rw [Measure.map_map hf hmk]
  rfl

end

end MMNNTrain
