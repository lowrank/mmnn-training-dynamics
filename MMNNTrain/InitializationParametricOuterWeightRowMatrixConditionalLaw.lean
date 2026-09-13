import MMNNTrain.InitializationOuterWeightRowConditionalLaw
import MMNNTrain.InitializationParametricConditionalLaw
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
A finite matrix selected measurably from an independent environment may act on
an initialized outer-weight row inside an explicit conditional kernel.  The
matrix formulation is the economical measurable interface for a random
finite-dimensional projection: callers supply its measurable coordinates.
This does not condition on a row's projected component, nor does it assert
measurability of a subspace-valued selector.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- Apply an environment-selected finite matrix to an outer-weight row. -/
def outerWeightRowParametricMatrixFunctional {E : Type*} (r : ℕ)
    (P : E → Matrix (Fin r) (Fin r) ℝ) : E × (Fin r → ℝ) → Fin r → ℝ :=
  fun er i => ∑ j, P er.1 i j * er.2 j

/-- Coordinatewise measurability of the selected matrix makes its row action
jointly measurable. -/
theorem measurable_outerWeightRowParametricMatrixFunctional
    {E : Type*} [MeasurableSpace E] (r : ℕ)
    (P : E → Matrix (Fin r) (Fin r) ℝ) (hP : Measurable P) :
    Measurable (outerWeightRowParametricMatrixFunctional r P) := by
  unfold outerWeightRowParametricMatrixFunctional
  refine measurable_pi_lambda _ ?_
  intro i
  apply Finset.measurable_sum
  intro j _
  exact ((hP.eval_matrix.comp measurable_fst).mul
    ((measurable_pi_apply j).comp measurable_snd))

/-- The conditional kernel obtained by applying an environment-selected matrix
to the otherwise independent initialized outer-weight row. -/
def initializationOuterWeightRowParametricMatrixConditionalKernel
    (n r : ℕ) (k : Fin n)
    (P : ((Finset.univ \ initializationOuterWeightRowCoordinates n r k :
      Finset (InitializationCoordinate n r)) → ℝ) → Matrix (Fin r) (Fin r) ℝ) :
    Kernel ((Finset.univ \ initializationOuterWeightRowCoordinates n r k :
      Finset (InitializationCoordinate n r)) → ℝ) (Fin r → ℝ) :=
  ((Kernel.id ×ₖ Kernel.const _
    ((initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
      (initializationOuterWeightRowVector n r k))).map
    (outerWeightRowParametricMatrixFunctional r P))

/-- An environment-selected measurable matrix has the displayed conditional
law when it is applied to one independent initialized outer-weight row. -/
theorem initialization_outerWeightRowParametricMatrixFunctional_hasCondDistrib
    (n r : ℕ) (k : Fin n)
    (P : ((Finset.univ \ initializationOuterWeightRowCoordinates n r k :
      Finset (InitializationCoordinate n r)) → ℝ) → Matrix (Fin r) (Fin r) ℝ)
    (hP : Measurable P) :
    HasCondDistrib
      (fun z : InitializationCoordinate n r → ℝ =>
        outerWeightRowParametricMatrixFunctional r P
          (outerWeightRowEnvironmentTuple n r k z,
            initializationOuterWeightRowVector n r k z))
      (outerWeightRowEnvironmentTuple n r k)
      (initializationOuterWeightRowParametricMatrixConditionalKernel n r k P)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  exact IndepFun.hasCondDistrib_parametric_map
    (initialization_outerWeightRowVector_indepFun_environment n r k)
    (by
      unfold outerWeightRowEnvironmentTuple
      exact measurable_pi_lambda _
        (fun j => measurable_pi_apply (j : InitializationCoordinate n r)))
    (by
      unfold initializationOuterWeightRowVector
      exact measurable_pi_lambda _ (fun i => measurable_pi_apply _))
    (outerWeightRowParametricMatrixFunctional r P)
    (measurable_outerWeightRowParametricMatrixFunctional r P hP)

/-- Evaluation of the matrix conditional kernel is the Gaussian row law
pushed through the matrix selected by that environment. -/
theorem initializationOuterWeightRowParametricMatrixConditionalKernel_apply
    (n r : ℕ) (k : Fin n)
    (P : ((Finset.univ \ initializationOuterWeightRowCoordinates n r k :
      Finset (InitializationCoordinate n r)) → ℝ) → Matrix (Fin r) (Fin r) ℝ)
    (hP : Measurable P)
    (e : (Finset.univ \ initializationOuterWeightRowCoordinates n r k :
      Finset (InitializationCoordinate n r)) → ℝ) :
    initializationOuterWeightRowParametricMatrixConditionalKernel n r k P e =
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
        (fun z => outerWeightRowParametricMatrixFunctional r P
          (e, initializationOuterWeightRowVector n r k z)) := by
  unfold initializationOuterWeightRowParametricMatrixConditionalKernel
  rw [Kernel.map_apply _
    (measurable_outerWeightRowParametricMatrixFunctional r P hP),
    Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod]
  have hmk : Measurable (fun row : Fin r → ℝ => (e, row)) :=
    measurable_const.prodMk measurable_id
  have hfun := measurable_outerWeightRowParametricMatrixFunctional r P hP
  have hrow : Measurable (initializationOuterWeightRowVector n r k) := by
    unfold initializationOuterWeightRowVector
    exact measurable_pi_lambda _ fun i => measurable_pi_apply _
  rw [Measure.map_map hfun hmk]
  rw [Measure.map_map (hfun.comp hmk) hrow]
  rfl

/-- The frozen-environment matrix image of the initialized row is jointly
Gaussian.  The conclusion concerns the kernel at one fixed environment, not
the adaptive conditioning on the row's complementary projected component. -/
theorem initializationOuterWeightRowParametricMatrixConditionalKernel_hasGaussianLaw
    (n r : ℕ) (k : Fin n)
    (P : ((Finset.univ \ initializationOuterWeightRowCoordinates n r k :
      Finset (InitializationCoordinate n r)) → ℝ) → Matrix (Fin r) (Fin r) ℝ)
    (hP : Measurable P)
    (e : (Finset.univ \ initializationOuterWeightRowCoordinates n r k :
      Finset (InitializationCoordinate n r)) → ℝ) :
    HasGaussianLaw id
      (initializationOuterWeightRowParametricMatrixConditionalKernel n r k P e) := by
  rw [initializationOuterWeightRowParametricMatrixConditionalKernel_apply n r k P hP e]
  let L : (Fin r → ℝ) →L[ℝ] (Fin r → ℝ) :=
    ⟨Matrix.toLin' (P e), (Matrix.toLin' (P e)).continuous_of_finiteDimensional⟩
  have hGaussian := (initialization_outerWeightRowVector_hasGaussianLaw n r k).map_fun L
  refine ⟨?_⟩
  rw [Measure.map_id]
  have hmap :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (fun z => outerWeightRowParametricMatrixFunctional r P
            (e, initializationOuterWeightRowVector n r k z)) =
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (L ∘ initializationOuterWeightRowVector n r k) := by
    apply Measure.map_congr
    filter_upwards with z
    funext i
    simp only [Function.comp_apply, L, Matrix.toLin'_apply']
    rfl
  rw [hmap]
  exact hGaussian.isGaussian_map

end

end MMNNTrain
