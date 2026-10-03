import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightEnvironmentHiddenTaylorNormalResponseCovariance

/-!
Exact coordinate covariance for arbitrary finite normal-response families in a
frozen hidden-Taylor fiber.  This is not a covariance-margin statement.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- Any two coordinates of a finite phase-exposed normal response have the
fixed-subspace covariance associated to their two row/test coefficient pairs. -/
theorem normalResponseCoordinate_covariance
    (n r M q : ℕ) (d : Fin q → Fin n → ℝ) (u : Fin q → Fin r → ℝ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ))
    (i j : Fin q) :
    cov[(fun x : Fin q → ℝ ↦ x i), (fun x : Fin q → ℝ ↦ x j);
      initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalResponseConditionalKernel
        n r M q d u ep] =
      (outerWeightVariance r : ℝ) * (∑ k, d i k * d j k) *
        inner ℝ
          (outerWeightNormalProjection r
            (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1)
            ((EuclideanSpace.equiv (Fin r) ℝ).symm (u i)))
          (outerWeightNormalProjection r
            (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1)
            ((EuclideanSpace.equiv (Fin r) ℝ).symm (u j))) := by
  unfold initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalResponseConditionalKernel
  rw [Kernel.map_apply _ (outerWeightMatrixNormalResponseAction n r q d u).measurable]
  rw [covariance_map (measurable_pi_apply i).aestronglyMeasurable
    (measurable_pi_apply j).aestronglyMeasurable
    (outerWeightMatrixNormalResponseAction n r q d u).measurable.aemeasurable]
  change cov[(fun A ↦ outerWeightMatrixNormalResponseAction n r q d u A i),
    (fun A ↦ outerWeightMatrixNormalResponseAction n r q d u A j);
    initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel n r M ep] = _
  rw [show (fun A ↦ outerWeightMatrixNormalResponseAction n r q d u A i) =
      outerWeightMatrixScalarResponse n r (d i) (u i) by
        funext A
        rw [outerWeightMatrixNormalResponseAction_apply]
        rfl,
    show (fun A ↦ outerWeightMatrixNormalResponseAction n r q d u A j) =
      outerWeightMatrixScalarResponse n r (d j) (u j) by
        funext A
        rw [outerWeightMatrixNormalResponseAction_apply]
        rfl]
  exact normalConditionalKernel_scalarResponse_covariance n r M ep (d i) (d j) (u i) (u j)

end

end MMNNTrain
