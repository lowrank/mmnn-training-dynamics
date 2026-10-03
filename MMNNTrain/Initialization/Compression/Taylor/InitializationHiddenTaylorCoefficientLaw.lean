import MMNNTrain.Initialization.Fields.Uniform.InitializationHiddenCoordinateTaylor
import MMNNTrain.Initialization.ProbabilityBounds.InitializationParametricConditionalLaw
import MMNNTrain.Model.Initialization.InitializationMoments
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
The linear Gaussian part of the positive-order Taylor coefficients of an
initialized hidden coordinate.

For a fixed realization of the compact block, every positive-order
coefficient of the source-rescaled hidden coordinate is a linear functional
of one independent Gaussian hidden-weight row.  This module proves that
identity and records the row's exact conditional Gaussian law relative to
its complementary finite environment.  It deliberately does not claim the
infinite coefficient union bound or the subsequent nonlinear outer-sine
envelope.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- The deterministic multiplier of the `j`th hidden weight in the
positive-order source-rescaled Taylor derivative of a hidden coordinate. -/
def sourceRescaledInnerTaylorLinearCoefficient {n r : ℕ}
    (fixed : FixedParameters n r) (m : ℕ) (j : Fin n) : ℝ :=
  (2 * fixed.innerFrequency j) ^ m *
    iteratedDeriv m Real.sin (fixed.innerPhase j - fixed.innerFrequency j)

/-- The nonconstant part of the `m`th source-rescaled hidden Taylor
derivative, written as a finite linear functional of its hidden-weight row. -/
def sourceRescaledHiddenTaylorLinearPart {n r : ℕ}
    (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (i : Fin r) (m : ℕ) : ℝ :=
  ∑ j, trainable.hiddenWeight i j *
    sourceRescaledInnerTaylorLinearCoefficient fixed m j

/-- At each positive order, the source-rescaled hidden-coordinate Taylor
derivative is exactly its finite hidden-weight-row linear part. -/
theorem iteratedDerivWithin_sourceTaylorRescaled_hiddenCoordinate_eq_linearPart
    {n r : ℕ} (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (i : Fin r) (m : ℕ) (hm : 0 < m) :
    iteratedDerivWithin m
        (sourceTaylorRescaled (hiddenCoordinate fixed trainable i)) (Icc 0 1) 0 =
      sourceRescaledHiddenTaylorLinearPart fixed trainable i m := by
  rw [sourceTaylorRescaled_hiddenCoordinate]
  rw [iteratedDerivWithin_const_add hm]
  unfold affineSineSum sourceRescaledHiddenTaylorLinearPart
  have hcont : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      ContDiffWithinAt ℝ m
        (fun t => trainable.hiddenWeight i j *
          affineSine (2 * fixed.innerFrequency j)
            (fixed.innerPhase j - fixed.innerFrequency j) t)
        (Icc 0 1) 0 := by
    intro j _
    have hglobal : ContDiff ℝ m
        (affineSine (2 * fixed.innerFrequency j)
          (fixed.innerPhase j - fixed.innerFrequency j)) := by
      unfold affineSine
      exact Real.contDiff_sin.comp (by fun_prop)
    exact contDiffWithinAt_const.mul hglobal.contDiffWithinAt
  rw [iteratedDerivWithin_fun_sum (by norm_num) (uniqueDiffOn_Icc (by norm_num)) hcont]
  apply Finset.sum_congr rfl
  intro j _
  rw [iteratedDerivWithin_const_mul_field]
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num))
    (by
      unfold affineSine
      fun_prop : ContDiff ℝ m
        (affineSine (2 * fixed.innerFrequency j)
          (fixed.innerPhase j - fixed.innerFrequency j))).contDiffAt (by norm_num)]
  rw [iteratedDeriv_affineSine]
  simp only [mul_zero, zero_add]
  unfold sourceRescaledInnerTaylorLinearCoefficient
  rfl

/-- Each deterministic linear coefficient has the elementary frequency
envelope used in coefficientwise Gaussian estimates. -/
theorem abs_sourceRescaledInnerTaylorLinearCoefficient_le
    {n r : ℕ} (fixed : FixedParameters n r) (m : ℕ) (j : Fin n) :
    |sourceRescaledInnerTaylorLinearCoefficient fixed m j| ≤
      |2 * fixed.innerFrequency j| ^ m := by
  unfold sourceRescaledInnerTaylorLinearCoefficient
  rw [abs_mul, abs_pow]
  exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg _) _)
    (Real.abs_iteratedDeriv_sin_le_one m _)

/-- The finite set of scalar initialization coordinates in hidden-weight row
`i`. -/
def initializationHiddenWeightRowCoordinates (n r : ℕ) (i : Fin r) :
    Finset (InitializationCoordinate n r) :=
  Finset.univ.image fun j => InitializationCoordinate.hiddenWeight i j

/-- The canonical row-coordinate inclusion. -/
def initializationHiddenWeightRowCoordinate (n r : ℕ) (i : Fin r) (j : Fin n) :
    initializationHiddenWeightRowCoordinates n r i :=
  ⟨.hiddenWeight i j, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩

/-- The initialized hidden-weight row as a Euclidean coordinate vector. -/
def initializationHiddenWeightRowVector (n r : ℕ) (i : Fin r)
    (z : InitializationCoordinate n r → ℝ) : Fin n → ℝ :=
  fun j => z (.hiddenWeight i j)

/-- Reindex an arbitrary tuple on a hidden-weight row as the usual row
vector. -/
def initializationHiddenWeightRowSubtupleToVector (n r : ℕ) (i : Fin r)
    (a : initializationHiddenWeightRowCoordinates n r i → ℝ) : Fin n → ℝ :=
  fun j => a (initializationHiddenWeightRowCoordinate n r i j)

/-- The finite tuple of all initialization coordinates outside one
hidden-weight row. -/
def hiddenWeightRowEnvironmentTuple (n r : ℕ) (i : Fin r)
    (z : InitializationCoordinate n r → ℝ) :
    ((Finset.univ \ initializationHiddenWeightRowCoordinates n r i :
      Finset (InitializationCoordinate n r)) → ℝ) :=
  fun j => z j

/-- A hidden-weight row is independent of its complete complementary finite
environment. -/
theorem initialization_hiddenWeightRowVector_indepFun_environment
    (n r : ℕ) (i : Fin r) :
    IndepFun (initializationHiddenWeightRowVector n r i)
      (hiddenWeightRowEnvironmentTuple n r i)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  have h := (initialization_iIndepFun n r).indepFun_finset
    (initializationHiddenWeightRowCoordinates n r i)
    (Finset.univ \ initializationHiddenWeightRowCoordinates n r i)
    Finset.disjoint_sdiff
    (fun j => measurable_pi_apply (j : InitializationCoordinate n r))
  have hreindex : Measurable (initializationHiddenWeightRowSubtupleToVector n r i) := by
    change Measurable (fun a : initializationHiddenWeightRowCoordinates n r i → ℝ =>
      fun j : Fin n => a (initializationHiddenWeightRowCoordinate n r i j))
    exact measurable_pi_lambda _
      (fun j => measurable_pi_apply (initializationHiddenWeightRowCoordinate n r i j))
  let h' := h.comp hreindex measurable_id
  refine h'.congr (Filter.Eventually.of_forall ?_) (Filter.Eventually.of_forall ?_)
  · intro z
    funext j
    simp [initializationHiddenWeightRowVector,
      initializationHiddenWeightRowSubtupleToVector,
      initializationHiddenWeightRowCoordinate, Function.comp_apply]
  · intro z
    rfl

/-- The hidden-weight row is jointly Gaussian under the exact initialization
product law. -/
theorem initialization_hiddenWeightRowVector_hasGaussianLaw
    (n r : ℕ) (i : Fin r) :
    HasGaussianLaw (initializationHiddenWeightRowVector n r i)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  have hIndep : iIndepFun (fun j (z : InitializationCoordinate n r → ℝ) =>
      z (.hiddenWeight i j))
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
    apply (initialization_iIndepFun n r).precomp
    intro j k hjk
    injection hjk
  apply hIndep.hasGaussianLaw
  intro j
  simpa only [initializationHiddenWeightRowVector] using
    (initialization_hiddenWeight_hasLaw n r i j).hasGaussianLaw

/-- Conditional on every coordinate outside one hidden-weight row, that row
retains its exact unconditional (jointly Gaussian) law. -/
theorem initialization_hiddenWeightRowVector_hasCondDistrib
    (n r : ℕ) (i : Fin r) :
    HasCondDistrib
      (initializationHiddenWeightRowVector n r i)
      (hiddenWeightRowEnvironmentTuple n r i)
      (Kernel.const
        ((Finset.univ \ initializationHiddenWeightRowCoordinates n r i :
          Finset (InitializationCoordinate n r)) → ℝ)
        ((initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).map
          (initializationHiddenWeightRowVector n r i)))
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  have hEnvironment : Measurable (hiddenWeightRowEnvironmentTuple n r i) := by
    unfold hiddenWeightRowEnvironmentTuple
    exact measurable_pi_lambda _
      (fun j => measurable_pi_apply (j : InitializationCoordinate n r))
  have hRow : Measurable (initializationHiddenWeightRowVector n r i) := by
    unfold initializationHiddenWeightRowVector
    exact measurable_pi_lambda _ (fun j => measurable_pi_apply _)
  refine ⟨(hEnvironment.prodMk hRow).aemeasurable, ?_⟩
  change (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
      (fun z => (hiddenWeightRowEnvironmentTuple n r i z,
        initializationHiddenWeightRowVector n r i z)) = _
  rw [Measure.compProd_const]
  have hIndep : IndepFun (initializationHiddenWeightRowVector n r i)
      (hiddenWeightRowEnvironmentTuple n r i)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) :=
    initialization_hiddenWeightRowVector_indepFun_environment n r i
  exact hIndep.symm.map_prod_eq_prod_map_map hEnvironment.aemeasurable hRow.aemeasurable

end

end MMNNTrain
