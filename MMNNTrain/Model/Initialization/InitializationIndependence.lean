import MMNNTrain.Model.Initialization.InitializationMarginals
import Mathlib.Probability.Independence.Basic

/-!
Pairwise independence for the scalar coordinates in the finite product
initialization space.  This is inherited from Mathlib's `iIndepFun_pi`; no
independence assumption is added to the model.
-/

namespace MMNNTrain

open MeasureTheory
open ProbabilityTheory

noncomputable section

/-- All scalar coordinate evaluations are jointly independent under the
initialization product law. -/
theorem initialization_iIndepFun (n r : ℕ) :
    iIndepFun (fun i z => z i)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  simpa only [initializationProbabilitySpace, ProbabilityMeasure.toMeasure_pi, id_eq] using
    (iIndepFun_pi (μ := fun i => (initializationMarginal n r i : Measure ℝ))
      (X := fun _ => id) (fun _ => aemeasurable_id))

/-- Distinct initialization coordinate evaluations are independent. -/
theorem initialization_indepFun (n r : ℕ) {i j : InitializationCoordinate n r}
    (hij : i ≠ j) :
    IndepFun (Function.eval i) (Function.eval j)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  exact (initialization_iIndepFun n r).indepFun hij

/-- The joint law of two distinct initialization coordinates is the product
of their prescribed marginal laws. -/
theorem initialization_pair_map_eq_prod (n r : ℕ)
    {i j : InitializationCoordinate n r} (hij : i ≠ j) :
    Measure.map (fun z => (z i, z j))
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) =
      (initializationMarginal n r i : Measure ℝ).prod
        (initializationMarginal n r j : Measure ℝ) := by
  rw [← initializationCoordinate_map_eq n r i,
    ← initializationCoordinate_map_eq n r j]
  exact (initialization_indepFun n r hij).map_prod_eq_prod_map_map
    (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable

/-- Equivalently, the pair-valued coordinate map has the product marginal
law. -/
theorem initialization_pair_hasLaw (n r : ℕ)
    {i j : InitializationCoordinate n r} (hij : i ≠ j) :
    HasLaw (fun z => (z i, z j))
      ((initializationMarginal n r i : Measure ℝ).prod
        (initializationMarginal n r j : Measure ℝ))
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  refine ⟨?_, initialization_pair_map_eq_prod n r hij⟩
  exact (measurable_pi_apply i).aemeasurable.prodMk
    (measurable_pi_apply j).aemeasurable

end

end MMNNTrain
