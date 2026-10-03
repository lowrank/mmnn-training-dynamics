import MMNNTrain.Model.Initialization.InitializationMarginals
import MMNNTrain.Model.Initialization.InitializationIndependence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.HasCondDistrib

/-!
The exact finite-product conditional law of one initialized outer-weight row.
The row is independent of every other initialization coordinate, hence retains
its joint centered Gaussian law after conditioning on that complementary tuple.
No adaptive or analytic-tail assertion is made here.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The finite set of scalar initialization coordinates in outer-weight row
`k`. -/
def initializationOuterWeightRowCoordinates (n r : ℕ) (k : Fin n) :
    Finset (InitializationCoordinate n r) :=
  Finset.univ.image fun i => InitializationCoordinate.outerWeight k i

/-- The canonical inclusion of an outer-row index into its finite coordinate
block. -/
def initializationOuterWeightRowCoordinate (n r : ℕ) (k : Fin n) (i : Fin r) :
    initializationOuterWeightRowCoordinates n r k :=
  ⟨.outerWeight k i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩

/-- The initialized outer-weight row `W_k`, viewed as a finite Euclidean
coordinate vector. -/
def initializationOuterWeightRowVector (n r : ℕ) (k : Fin n)
    (z : InitializationCoordinate n r → ℝ) : Fin r → ℝ :=
  fun i => z (.outerWeight k i)

/-- Reindex a tuple on an outer-weight row as its usual vector. -/
def initializationOuterWeightRowSubtupleToVector (n r : ℕ) (k : Fin n)
    (a : initializationOuterWeightRowCoordinates n r k → ℝ) : Fin r → ℝ :=
  fun i => a (initializationOuterWeightRowCoordinate n r k i)

/-- The complete finite tuple of initialization coordinates outside one
outer-weight row. -/
def outerWeightRowEnvironmentTuple (n r : ℕ) (k : Fin n)
    (z : InitializationCoordinate n r → ℝ) :
    ((Finset.univ \ initializationOuterWeightRowCoordinates n r k :
      Finset (InitializationCoordinate n r)) → ℝ) :=
  fun j => z j

/-- An initialized outer-weight row is independent of its complete
complementary finite environment. -/
theorem initialization_outerWeightRowVector_indepFun_environment
    (n r : ℕ) (k : Fin n) :
    IndepFun (initializationOuterWeightRowVector n r k)
      (outerWeightRowEnvironmentTuple n r k)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  have h := (initialization_iIndepFun n r).indepFun_finset
    (initializationOuterWeightRowCoordinates n r k)
    (Finset.univ \ initializationOuterWeightRowCoordinates n r k)
    Finset.disjoint_sdiff
    (fun j => measurable_pi_apply (j : InitializationCoordinate n r))
  have hreindex : Measurable (initializationOuterWeightRowSubtupleToVector n r k) := by
    change Measurable (fun a : initializationOuterWeightRowCoordinates n r k → ℝ =>
      fun i : Fin r => a (initializationOuterWeightRowCoordinate n r k i))
    exact measurable_pi_lambda _
      (fun i => measurable_pi_apply (initializationOuterWeightRowCoordinate n r k i))
  let h' := h.comp hreindex measurable_id
  refine h'.congr (Filter.Eventually.of_forall ?_) (Filter.Eventually.of_forall ?_)
  · intro z
    funext i
    simp [initializationOuterWeightRowVector,
      initializationOuterWeightRowSubtupleToVector,
      initializationOuterWeightRowCoordinate, Function.comp_apply]
  · intro z
    rfl

/-- The entries of one initialized outer-weight row are jointly Gaussian
under the exact initialization product law. -/
theorem initialization_outerWeightRowVector_hasGaussianLaw
    (n r : ℕ) (k : Fin n) :
    HasGaussianLaw (initializationOuterWeightRowVector n r k)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  have hIndep : iIndepFun (fun i (z : InitializationCoordinate n r → ℝ) =>
      z (.outerWeight k i))
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
    apply (initialization_iIndepFun n r).precomp
    intro i j hij
    injection hij
  apply hIndep.hasGaussianLaw
  intro i
  simpa only [initializationOuterWeightRowVector] using
    (initialization_outerWeight_hasLaw n r k i).hasGaussianLaw

/-- Conditional on every coordinate outside one outer-weight row, that row
retains its exact unconditional jointly Gaussian law. -/
theorem initialization_outerWeightRowVector_hasCondDistrib
    (n r : ℕ) (k : Fin n) :
    HasCondDistrib
      (initializationOuterWeightRowVector n r k)
      (outerWeightRowEnvironmentTuple n r k)
      (Kernel.const
        ((Finset.univ \ initializationOuterWeightRowCoordinates n r k :
          Finset (InitializationCoordinate n r)) → ℝ)
        ((initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterWeightRowVector n r k)))
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  have hEnvironment : Measurable (outerWeightRowEnvironmentTuple n r k) := by
    unfold outerWeightRowEnvironmentTuple
    exact measurable_pi_lambda _
      (fun j => measurable_pi_apply (j : InitializationCoordinate n r))
  have hRow : Measurable (initializationOuterWeightRowVector n r k) := by
    unfold initializationOuterWeightRowVector
    exact measurable_pi_lambda _ (fun i => measurable_pi_apply _)
  refine ⟨(hEnvironment.prodMk hRow).aemeasurable, ?_⟩
  change (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
      (fun z => (outerWeightRowEnvironmentTuple n r k z,
        initializationOuterWeightRowVector n r k z)) = _
  rw [Measure.compProd_const]
  exact (initialization_outerWeightRowVector_indepFun_environment n r k).symm.map_prod_eq_prod_map_map
    hEnvironment.aemeasurable hRow.aemeasurable

end

end MMNNTrain
