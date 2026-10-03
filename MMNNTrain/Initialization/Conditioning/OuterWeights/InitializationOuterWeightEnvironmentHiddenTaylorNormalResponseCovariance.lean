import MMNNTrain.Initialization.Reference.InitializationFixedSubspaceOuterWeightNormalCovariance
import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightEnvironmentHiddenTaylorNormalResponseVariance

/-!
Exact cross-covariance of two scalar normal responses in a frozen initial
hidden-Taylor environment-and-phase fiber.  No covariance margin is asserted.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The phase-exposed normal fiber has the fixed-subspace scalar cross-covariance
at its frozen environment; the displayed formula is independent of the phase. -/
theorem normalConditionalKernel_scalarResponse_covariance
    (n r M : ℕ) (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ))
    (d e : Fin n → ℝ) (u v : Fin r → ℝ) :
    cov[outerWeightMatrixScalarResponse n r d u, outerWeightMatrixScalarResponse n r e v;
      initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel n r M ep] =
      (outerWeightVariance r : ℝ) * (∑ k, d k * e k) *
        inner ℝ
          (outerWeightNormalProjection r
            (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1)
            ((EuclideanSpace.equiv (Fin r) ℝ).symm u))
          (outerWeightNormalProjection r
            (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1)
            ((EuclideanSpace.equiv (Fin r) ℝ).symm v)) := by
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
  have hResponse (c : Fin n → ℝ) (w : Fin r → ℝ) :
      Measurable (outerWeightMatrixScalarResponse n r c w) := by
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
  change cov[outerWeightMatrixScalarResponse n r d u, outerWeightMatrixScalarResponse n r e v;
    κ ep] = _
  rw [hKernel, covariance_map (hResponse d u).aestronglyMeasurable
    (hResponse e v).aestronglyMeasurable hF.aemeasurable]
  change cov[(fun z => outerWeightMatrixScalarResponse n r d u (F z)),
    (fun z => outerWeightMatrixScalarResponse n r e v (F z)); μ] = _
  rw [show (fun z => outerWeightMatrixScalarResponse n r d u (F z)) =
      initializationOuterWeightNormalScalarSurrogate
        (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1) d
        ((EuclideanSpace.equiv (Fin r) ℝ).symm u) by
        funext z
        simpa only [F, G] using
          outerWeightMatrixEnvironmentHiddenTaylorScalarNormalResponse_eq_surrogate
            n r M ep.1 d u z,
    show (fun z => outerWeightMatrixScalarResponse n r e v (F z)) =
      initializationOuterWeightNormalScalarSurrogate
        (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1) e
        ((EuclideanSpace.equiv (Fin r) ℝ).symm v) by
        funext z
        simpa only [F, G] using
          outerWeightMatrixEnvironmentHiddenTaylorScalarNormalResponse_eq_surrogate
            n r M ep.1 e v z]
  exact initializationOuterWeightNormalScalarSurrogate_covariance
    (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1) d e
    ((EuclideanSpace.equiv (Fin r) ℝ).symm u) ((EuclideanSpace.equiv (Fin r) ℝ).symm v)

end

end MMNNTrain
