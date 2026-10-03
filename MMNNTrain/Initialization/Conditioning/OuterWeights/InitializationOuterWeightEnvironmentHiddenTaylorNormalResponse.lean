import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightEnvironmentHiddenTaylorGramSelector
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

/-!
Finite linear normal-matrix responses after exposing the initial hidden Taylor
phase.  This is the Gaussian surrogate interface for a later rank-five
calculation; it does not assert a covariance lower bound.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- A finite family of linear responses of an outer-weight matrix.  The `j`th
coordinate uses row weights `d j` and test vector `u j`. -/
def outerWeightMatrixNormalResponseAction (n r q : ℕ)
    (d : Fin q → Fin n → ℝ) (u : Fin q → Fin r → ℝ) :
    (Fin n → Fin r → ℝ) →L[ℝ] (Fin q → ℝ) := by
  let L : (Fin n → Fin r → ℝ) →ₗ[ℝ] (Fin q → ℝ) :=
    { toFun := fun A j ↦ ∑ k, ∑ i, d j k * u j i * A k i
      map_add' := by
        intro A B
        ext j
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c A
        ext j
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring }
  exact ContinuousLinearMap.mk L L.continuous_of_finiteDimensional

/-- Coordinate formula for a finite normal-matrix response. -/
theorem outerWeightMatrixNormalResponseAction_apply (n r q : ℕ)
    (d : Fin q → Fin n → ℝ) (u : Fin q → Fin r → ℝ)
    (A : Fin n → Fin r → ℝ) (j : Fin q) :
    outerWeightMatrixNormalResponseAction n r q d u A j =
      ∑ k, ∑ i, d j k * u j i * A k i := rfl

/-- The conditional kernel of a finite normal-matrix response after exposing
the outer-free environment and the selected hidden-Taylor phase. -/
def initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalResponseConditionalKernel
    (n r M q : ℕ) (d : Fin q → Fin n → ℝ) (u : Fin q → Fin r → ℝ) :
    Kernel (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ))
      (Fin q → ℝ) :=
  (initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel n r M).map
    (outerWeightMatrixNormalResponseAction n r q d u)

/-- The phase-exposed hidden-Taylor normal kernel is Markov. -/
theorem initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel_isMarkovKernel
    (n r M : ℕ) :
    IsMarkovKernel
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel n r M) := by
  let _ : IsMarkovKernel
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionConditionalKernel
        n r M) := by
    unfold initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionConditionalKernel
    exact initializationOuterWeightMatrixParametricMatrixPairConditionalKernel_isMarkovKernel n r
      (outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M)
      (outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix n r M)
      (measurable_outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M)
      (measurable_outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix n r M)
  unfold initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel
  infer_instance

/-- The finite normal-response kernel is Markov. -/
theorem
    initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalResponseKernel_isMarkovKernel
    (n r M q : ℕ) (d : Fin q → Fin n → ℝ) (u : Fin q → Fin r → ℝ) :
    IsMarkovKernel
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalResponseConditionalKernel
        n r M q d u) := by
  let _ : IsMarkovKernel
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel n r M) :=
    initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel_isMarkovKernel
      n r M
  unfold initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalResponseConditionalKernel
  exact Kernel.IsMarkovKernel.map _
    (outerWeightMatrixNormalResponseAction n r q d u).measurable

/-- The actual finite normal response has the displayed conditional law after
environment and phase exposure. -/
theorem
    initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalResponse_hasCondDistrib
    (n r M q : ℕ) (d : Fin q → Fin n → ℝ) (u : Fin q → Fin r → ℝ) :
    HasCondDistrib
      (fun z => outerWeightMatrixNormalResponseAction n r q d u
        ((initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
          n r M z).snd))
      (fun z =>
        (outerWeightMatrixEnvironmentTuple n r z,
          (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
            n r M z).fst))
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalResponseConditionalKernel
        n r M q d u)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  let _ : IsMarkovKernel
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel n r M) :=
    initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel_isMarkovKernel
      n r M
  simpa only [Function.comp_def,
    initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalResponseConditionalKernel] using
    (initializationOuterWeightMatrixEnvironmentHiddenTaylorNormal_hasCondDistrib_given_environment_phase
      n r M).comp_left
      (outerWeightMatrixNormalResponseAction n r q d u).measurable

/-- In every frozen environment-and-phase fiber, a finite normal response is
jointly Gaussian.  The later rank-five step must quantify its covariance. -/
theorem
    initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalResponseKernel_hasGaussianLaw
    (n r M q : ℕ) (d : Fin q → Fin n → ℝ) (u : Fin q → Fin r → ℝ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) :
    HasGaussianLaw id
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalResponseConditionalKernel
        n r M q d u ep) := by
  let L := (outerWeightMatrixNormalResponseAction n r q d u).comp
    (ContinuousLinearMap.snd ℝ (Fin n → Fin r → ℝ) (Fin n → Fin r → ℝ))
  have hPair :=
    initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionConditionalKernel_hasGaussianLaw
      n r M ep.1
  have hGaussian : HasGaussianLaw L
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionConditionalKernel
        n r M ep.1) := by
    exact hPair.map_fun L
  have hMap :
      initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalResponseConditionalKernel
        n r M q d u ep =
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionConditionalKernel
        n r M ep.1).map L := by
    unfold initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalResponseConditionalKernel
      initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel
    rw [Kernel.map_apply _ (outerWeightMatrixNormalResponseAction n r q d u).measurable,
      Kernel.prodMkRight_apply, Kernel.snd_apply,
      Measure.map_map (outerWeightMatrixNormalResponseAction n r q d u).measurable measurable_snd]
    rfl
  rw [hMap]
  exact hGaussian.isGaussian_map.hasGaussianLaw_id

end

end MMNNTrain
