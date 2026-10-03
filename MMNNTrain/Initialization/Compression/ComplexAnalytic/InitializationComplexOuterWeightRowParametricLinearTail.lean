import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexOuterWeightRowLinearTail
import MMNNTrain.Initialization.ProbabilityBounds.InitializationParametricConditionalLaw

/-!
Conditional Gaussian tails for a complex linear functional of one initialized
outer-weight row whose complex coefficients are measurable functions of the
complete complementary row environment.  The coefficients are abstract here:
this file does not identify them with a hidden field, nor make an adaptive or
unconditional assertion.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal

noncomputable section

/-- Apply a complementary-environment-dependent complex coefficient vector
to a real initialized outer-weight row. -/
def complexOuterWeightRowParametricLinearFunctional {E : Type*} (r : ℕ)
    (a : E → Fin r → ℂ) : E × (Fin r → ℝ) → ℂ :=
  fun er => complexOuterWeightRowLinearFunctional r (a er.1) er.2

/-- A deterministic complex outer-row linear functional is measurable. -/
theorem measurable_complexOuterWeightRowLinearFunctional
    (r : ℕ) (a : Fin r → ℂ) :
    Measurable (complexOuterWeightRowLinearFunctional r a) := by
  unfold complexOuterWeightRowLinearFunctional
  apply Finset.measurable_sum
  intro i _
  exact (Complex.measurable_ofReal.comp (measurable_pi_apply i)).mul
    (measurable_const)

/-- The complex outer-row functional is measurable when its coefficient map
is measurable. -/
theorem measurable_complexOuterWeightRowParametricLinearFunctional
    {E : Type*} [MeasurableSpace E] (r : ℕ) (a : E → Fin r → ℂ)
    (ha : Measurable a) :
    Measurable (complexOuterWeightRowParametricLinearFunctional r a) := by
  unfold complexOuterWeightRowParametricLinearFunctional
    complexOuterWeightRowLinearFunctional
  apply Finset.measurable_sum
  intro i _
  exact (Complex.measurable_ofReal.comp
    ((measurable_pi_apply i).comp measurable_snd)).mul
      ((measurable_pi_apply i).comp (ha.comp measurable_fst))

/-- The explicit conditional kernel for a complex outer-row linear
functional with coefficients read from the complementary environment. -/
def initializationComplexOuterWeightRowParametricLinearConditionalKernel
    (n r : ℕ) (k : Fin n)
    (a : ((Finset.univ \ initializationOuterWeightRowCoordinates n r k :
      Finset (InitializationCoordinate n r)) → ℝ) → Fin r → ℂ) :
    Kernel ((Finset.univ \ initializationOuterWeightRowCoordinates n r k :
      Finset (InitializationCoordinate n r)) → ℝ) ℂ :=
  ((Kernel.id ×ₖ Kernel.const _
    ((initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
      (initializationOuterWeightRowVector n r k))).map
    (complexOuterWeightRowParametricLinearFunctional r a))

/-- The complex outer-row functional with measurable complementary
coefficients has its explicit parametric conditional law. -/
theorem initialization_complexOuterWeightRowParametricLinearFunctional_hasCondDistrib
    (n r : ℕ) (k : Fin n)
    (a : ((Finset.univ \ initializationOuterWeightRowCoordinates n r k :
      Finset (InitializationCoordinate n r)) → ℝ) → Fin r → ℂ)
    (ha : Measurable a) :
    HasCondDistrib
      (fun z : InitializationCoordinate n r → ℝ =>
        complexOuterWeightRowLinearFunctional r
          (a (outerWeightRowEnvironmentTuple n r k z))
          (initializationOuterWeightRowVector n r k z))
      (outerWeightRowEnvironmentTuple n r k)
      (initializationComplexOuterWeightRowParametricLinearConditionalKernel n r k a)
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
    (complexOuterWeightRowParametricLinearFunctional r a)
    (measurable_complexOuterWeightRowParametricLinearFunctional r a ha)

/-- Evaluating the complex parametric row kernel fixes the complementary
environment and pushes the unchanged Gaussian row law through that
environment's complex coefficient vector. -/
theorem initializationComplexOuterWeightRowParametricLinearConditionalKernel_apply
    (n r : ℕ) (k : Fin n)
    (a : ((Finset.univ \ initializationOuterWeightRowCoordinates n r k :
      Finset (InitializationCoordinate n r)) → ℝ) → Fin r → ℂ)
    (ha : Measurable a)
    (e : (Finset.univ \ initializationOuterWeightRowCoordinates n r k :
      Finset (InitializationCoordinate n r)) → ℝ) :
    initializationComplexOuterWeightRowParametricLinearConditionalKernel n r k a e =
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
        (fun z => complexOuterWeightRowLinearFunctional r (a e)
          (initializationOuterWeightRowVector n r k z)) := by
  unfold initializationComplexOuterWeightRowParametricLinearConditionalKernel
  rw [Kernel.map_apply _
    (measurable_complexOuterWeightRowParametricLinearFunctional r a ha),
    Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod]
  have hmk : Measurable (fun row : Fin r → ℝ => (e, row)) :=
    measurable_const.prodMk measurable_id
  have hfun := measurable_complexOuterWeightRowParametricLinearFunctional r a ha
  have hrow : Measurable (initializationOuterWeightRowVector n r k) := by
    unfold initializationOuterWeightRowVector
    exact measurable_pi_lambda _ fun i => measurable_pi_apply _
  rw [Measure.map_map hfun hmk]
  rw [Measure.map_map (hfun.comp hmk) hrow]
  rfl

/-- Pointwise in the complementary environment, the complex parametric row
kernel has the norm tail obtained by splitting real and imaginary parts at
`ε / 2`, with their exact environment-evaluated variance proxies. -/
theorem initializationComplexOuterWeightRowParametricLinearConditionalKernel_norm_tail_measure_le
    (n r : ℕ) (k : Fin n)
    (a : ((Finset.univ \ initializationOuterWeightRowCoordinates n r k :
      Finset (InitializationCoordinate n r)) → ℝ) → Fin r → ℂ)
    (ha : Measurable a)
    (e : (Finset.univ \ initializationOuterWeightRowCoordinates n r k :
      Finset (InitializationCoordinate n r)) → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (initializationComplexOuterWeightRowParametricLinearConditionalKernel n r k a e).real
      {x | ε ≤ ‖x‖} ≤
      2 * Real.exp (-(ε / 2) ^ 2 /
        (2 * (complexOuterWeightRowRealVarianceProxy r (a e) : ℝ))) +
      2 * Real.exp (-(ε / 2) ^ 2 /
        (2 * (complexOuterWeightRowImagVarianceProxy r (a e) : ℝ))) := by
  rw [initializationComplexOuterWeightRowParametricLinearConditionalKernel_apply
    n r k a ha e]
  rw [map_measureReal_apply]
  · rw [show (fun z : InitializationCoordinate n r → ℝ =>
        complexOuterWeightRowLinearFunctional r (a e)
          (initializationOuterWeightRowVector n r k z)) ⁻¹' {x | ε ≤ ‖x‖} =
        {z | ε ≤ ‖complexOuterWeightRowLinearFunctional r (a e)
          (initializationOuterWeightRowVector n r k z)‖} by
      ext z
      rfl]
    exact initialization_complexOuterWeightRowLinearFunctional_norm_tail_measure_le
      n r k (a e) hε
  · exact (measurable_complexOuterWeightRowLinearFunctional r (a e)).comp
      (by
        unfold initializationOuterWeightRowVector
        exact measurable_pi_lambda _ fun i => measurable_pi_apply _)
  · exact measurableSet_le measurable_const continuous_norm.measurable

end

end MMNNTrain
