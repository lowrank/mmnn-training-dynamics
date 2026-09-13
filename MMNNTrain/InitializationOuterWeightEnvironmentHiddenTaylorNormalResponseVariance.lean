import MMNNTrain.InitializationFixedSubspaceOuterWeightNormalVariance
import MMNNTrain.InitializationOuterWeightEnvironmentHiddenTaylorNormalResponse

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
  change (∑ i, d k * u i *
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

end

end MMNNTrain
