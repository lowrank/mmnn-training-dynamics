import MMNNTrain.Initialization.Reference.InitializationFixedSubspaceOuterWeightNormalVariance
import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightEnvironmentHiddenTaylorNormalResponse

/-!
Exact scalar variance bookkeeping for the frozen normal hidden-Taylor fiber.
The result identifies a fiber response with the existing fixed-subspace
surrogate; it deliberately contains no quantitative lower bound.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- A scalar linear response of an outer-weight matrix. -/
def outerWeightMatrixScalarResponse (n r : ℕ) (d : Fin n → ℝ) (u : Fin r → ℝ)
    (A : Fin n → Fin r → ℝ) : ℝ :=
  ∑ k, ∑ i, d k * u i * A k i

/-- In a frozen environment, the coordinate normal response is precisely the
fixed-subspace normal surrogate. -/
theorem outerWeightMatrixEnvironmentHiddenTaylorScalarNormalResponse_eq_surrogate
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) (d : Fin n → ℝ) (u : Fin r → ℝ)
    (z : InitializationCoordinate n r → ℝ) :
    outerWeightMatrixScalarResponse n r d u
      ((outerWeightMatrixParametricMatrixPairFunctional n r
        (outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M)
        (outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix n r M)
        (e, initializationOuterWeightMatrix n r z)).snd) =
      initializationOuterWeightNormalScalarSurrogate
        (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M e) d
        ((EuclideanSpace.equiv (Fin r) ℝ).symm u) z := by
  rw [← inner_initializationOuterWeightNormalSurrogate_eq_scalar]
  rw [initializationOuterWeightNormalSurrogate_apply, inner_sum]
  unfold outerWeightMatrixScalarResponse outerWeightMatrixParametricMatrixPairFunctional
  apply Finset.sum_congr rfl
  intro k _
  rw [inner_smul_right, PiLp.inner_apply]
  simp only [Real.inner_apply]
  show (∑ i, d k * u i *
    (outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix n r M e).mulVec
      (initializationOuterWeightMatrix n r z k) i) = _
  rw [outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix_eq_normalProjectionMatrix,
    outerWeightNormalProjectionMatrix_mulVec]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hu : ((EuclideanSpace.equiv (Fin r) ℝ).symm u).ofLp i = u i := by
    change ((EuclideanSpace.equiv (Fin r) ℝ) ((EuclideanSpace.equiv (Fin r) ℝ).symm u)) i = u i
    rw [(EuclideanSpace.equiv (Fin r) ℝ).apply_symm_apply]
  have hrow : initializationOuterWeightRowEuclideanVector n r k z =
      (EuclideanSpace.equiv (Fin r) ℝ).symm (initializationOuterWeightMatrix n r z k) := by
    rfl
  have hcoord (x : OuterWeightRowEuclideanSpace r) :
      (EuclideanSpace.equiv (Fin r) ℝ x) i = x.ofLp i := by
    change (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin r ↦ ℝ) x) i = x.ofLp i
    rfl
  rw [hu, hrow]
  rw [hcoord]
  ring

/-- The phase-exposed normal conditional fiber has the exact fixed-subspace scalar variance.
The formula depends only on the frozen environment, and makes no lower-bound assertion. -/
theorem normalConditionalKernel_scalarResponse_variance
    (n r M : ℕ) (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ))
    (d : Fin n → ℝ) (u : Fin r → ℝ) :
    Var[outerWeightMatrixScalarResponse n r d u;
      initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel n r M ep] =
      (outerWeightVariance r : ℝ) * (∑ k, d k ^ 2) *
        ‖outerWeightNormalProjection r
          (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1)
          ((EuclideanSpace.equiv (Fin r) ℝ).symm u)‖ ^ 2 := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let G : (InitializationCoordinate n r → ℝ) →
      ((Fin n → Fin r → ℝ) × (Fin n → Fin r → ℝ)) := fun z =>
    outerWeightMatrixParametricMatrixPairFunctional n r
      (outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M)
      (outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix n r M)
      (ep.1, initializationOuterWeightMatrix n r z)
  let F : (InitializationCoordinate n r → ℝ) → Fin n → Fin r → ℝ := fun z => (G z).snd
  let κ := initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel n r M
  have hG : Measurable G := by
    exact (measurable_outerWeightMatrixParametricMatrixPairFunctional n r
      (outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M)
      (outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix n r M)
      (measurable_outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M)
      (measurable_outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix n r M)).comp
        (measurable_const.prodMk (measurable_initializationOuterWeightMatrix n r))
  have hF : Measurable F := by
    change Measurable (Prod.snd ∘ G)
    exact measurable_snd.comp hG
  have hResponse : Measurable (outerWeightMatrixScalarResponse n r d u) := by
    unfold outerWeightMatrixScalarResponse
    apply Finset.measurable_sum
    intro k _
    apply Finset.measurable_sum
    intro i _
    exact (measurable_const.mul measurable_const).mul
      ((measurable_pi_apply i).comp (measurable_pi_apply k))
  have hKernel : κ ep = μ.map F := by
    unfold κ initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel
      initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionConditionalKernel
    rw [Kernel.prodMkRight_apply, Kernel.snd_apply,
      initializationOuterWeightMatrixParametricMatrixPairConditionalKernel_apply n r
        (outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M)
        (outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix n r M)
        (measurable_outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M)
        (measurable_outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix n r M)]
    change (μ.map G).map Prod.snd = μ.map F
    rw [Measure.map_map measurable_snd hG]
    rfl
  change Var[outerWeightMatrixScalarResponse n r d u; κ ep] = _
  rw [hKernel, variance_map hResponse.aemeasurable hF.aemeasurable]
  change Var[(fun z => outerWeightMatrixScalarResponse n r d u (F z)); μ] = _
  rw [show (fun z => outerWeightMatrixScalarResponse n r d u (F z)) =
      initializationOuterWeightNormalScalarSurrogate
        (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1) d
        ((EuclideanSpace.equiv (Fin r) ℝ).symm u) by
        funext z
        simpa only [F, G] using
          outerWeightMatrixEnvironmentHiddenTaylorScalarNormalResponse_eq_surrogate
            n r M ep.1 d u z]
  exact initializationOuterWeightNormalScalarSurrogate_variance
    (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1) d
    ((EuclideanSpace.equiv (Fin r) ℝ).symm u)

end

end MMNNTrain
