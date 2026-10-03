import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightRowLinearTail
import MMNNTrain.Initialization.ProbabilityBounds.InitializationParametricConditionalLaw

/-!
Conditional Gaussian tails for a linear functional of one initialized
outer-weight row whose coefficients are measurable functions of the complete
complementary row environment.  This is a finite-product conditional-law
interface only; it makes no adaptive-dynamics or threshold claim.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

noncomputable section

/-- Apply an environment-dependent coefficient vector to a row vector. -/
def outerWeightRowParametricLinearFunctional {E : Type*} (r : ℕ)
    (a : E → Fin r → ℝ) : E × (Fin r → ℝ) → ℝ :=
  fun er => outerWeightRowLinearFunctional r (a er.1) er.2

/-- Measurability of the environment-dependent row-linear functional. -/
theorem measurable_outerWeightRowParametricLinearFunctional
    {E : Type*} [MeasurableSpace E] (r : ℕ) (a : E → Fin r → ℝ)
    (ha : Measurable a) :
    Measurable (outerWeightRowParametricLinearFunctional r a) := by
  unfold outerWeightRowParametricLinearFunctional
  unfold outerWeightRowLinearFunctional
  apply Finset.measurable_sum
  intro i _
  exact ((measurable_pi_apply i).comp (ha.comp measurable_fst)).mul
    ((measurable_pi_apply i).comp measurable_snd)

/-- The explicit conditional kernel for an outer-row linear functional whose
coefficient vector is read measurably from the complementary environment. -/
def initializationOuterWeightRowParametricLinearConditionalKernel
    (n r : ℕ) (k : Fin n)
    (a : ((Finset.univ \ initializationOuterWeightRowCoordinates n r k :
      Finset (InitializationCoordinate n r)) → ℝ) → Fin r → ℝ) :
    Kernel ((Finset.univ \ initializationOuterWeightRowCoordinates n r k :
      Finset (InitializationCoordinate n r)) → ℝ) ℝ :=
  ((Kernel.id ×ₖ Kernel.const _
    ((initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
      (initializationOuterWeightRowVector n r k))).map
    (outerWeightRowParametricLinearFunctional r a))

/-- The row-linear functional with measurable complementary-environment
coefficients has its explicit parametric conditional law. -/
theorem initialization_outerWeightRowParametricLinearFunctional_hasCondDistrib
    (n r : ℕ) (k : Fin n)
    (a : ((Finset.univ \ initializationOuterWeightRowCoordinates n r k :
      Finset (InitializationCoordinate n r)) → ℝ) → Fin r → ℝ)
    (ha : Measurable a) :
    HasCondDistrib
      (fun z : InitializationCoordinate n r → ℝ =>
        outerWeightRowLinearFunctional r
          (a (outerWeightRowEnvironmentTuple n r k z))
          (initializationOuterWeightRowVector n r k z))
      (outerWeightRowEnvironmentTuple n r k)
      (initializationOuterWeightRowParametricLinearConditionalKernel n r k a)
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
    (outerWeightRowParametricLinearFunctional r a)
    (measurable_outerWeightRowParametricLinearFunctional r a ha)

/-- Evaluating the parametric row kernel at one environment leaves the
unconditional Gaussian row law pushed through that environment's coefficient
vector. -/
theorem initializationOuterWeightRowParametricLinearConditionalKernel_apply
    (n r : ℕ) (k : Fin n)
    (a : ((Finset.univ \ initializationOuterWeightRowCoordinates n r k :
      Finset (InitializationCoordinate n r)) → ℝ) → Fin r → ℝ)
    (ha : Measurable a)
    (e : (Finset.univ \ initializationOuterWeightRowCoordinates n r k :
      Finset (InitializationCoordinate n r)) → ℝ) :
    initializationOuterWeightRowParametricLinearConditionalKernel n r k a e =
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
        (fun z => outerWeightRowLinearFunctional r (a e)
          (initializationOuterWeightRowVector n r k z)) := by
  unfold initializationOuterWeightRowParametricLinearConditionalKernel
  rw [Kernel.map_apply _
    (measurable_outerWeightRowParametricLinearFunctional r a ha),
    Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod]
  have hmk : Measurable (fun row : Fin r → ℝ => (e, row)) :=
    measurable_const.prodMk measurable_id
  have hfun := measurable_outerWeightRowParametricLinearFunctional r a ha
  have hrow : Measurable (initializationOuterWeightRowVector n r k) := by
    unfold initializationOuterWeightRowVector
    exact measurable_pi_lambda _ fun i => measurable_pi_apply _
  rw [Measure.map_map hfun hmk]
  rw [Measure.map_map (hfun.comp hmk) hrow]
  rfl

/-- Pointwise in the complementary environment, the parametric conditional
kernel obeys the deterministic two-sided Gaussian tail with its literal
environment-evaluated variance proxy. -/
theorem initializationOuterWeightRowParametricLinearConditionalKernel_absTail_measure_le
    (n r : ℕ) (k : Fin n)
    (a : ((Finset.univ \ initializationOuterWeightRowCoordinates n r k :
      Finset (InitializationCoordinate n r)) → ℝ) → Fin r → ℝ)
    (ha : Measurable a)
    (e : (Finset.univ \ initializationOuterWeightRowCoordinates n r k :
      Finset (InitializationCoordinate n r)) → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (initializationOuterWeightRowParametricLinearConditionalKernel n r k a e).real
      {x | ε ≤ |x|} ≤
      2 * Real.exp (-ε ^ 2 /
        (2 * (outerWeightLinearVarianceProxy r (a e) : ℝ))) := by
  rw [initializationOuterWeightRowParametricLinearConditionalKernel_apply n r k a ha e]
  rw [map_measureReal_apply]
  · rw [show (fun z : InitializationCoordinate n r → ℝ =>
        outerWeightRowLinearFunctional r (a e)
          (initializationOuterWeightRowVector n r k z)) ⁻¹' {x | ε ≤ |x|} =
        {z | ε ≤ |∑ i, a e i * z (.outerWeight k i)|} by
      ext z
      rfl]
    exact initialization_outerWeight_row_weighted_absTail_measure_le n r k (a e) hε
  · exact (measurable_outerWeightRowLinearFunctional r (a e)).comp
      (by
        unfold initializationOuterWeightRowVector
        exact measurable_pi_lambda _ fun i => measurable_pi_apply _)
  · exact measurableSet_le measurable_const continuous_abs.measurable

end

end MMNNTrain
