import MMNNTrain.InitializationOuterWeightEnvironmentHiddenTaylorNormalResponseCoordinateCovariance

/-!
The covariance matrix of a finite normal-response family in one frozen
outer-weight environment-and-phase fiber.  This records only its exact entries;
it does not assert a rank, eigenvalue, or uniform covariance margin.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The coordinate covariance matrix of the finite normal-response law in a
frozen environment-and-phase fiber. -/
def outerWeightMatrixNormalResponseCovarianceMatrix
    (n r M q : ℕ) (d : Fin q → Fin n → ℝ) (u : Fin q → Fin r → ℝ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) :
    Matrix (Fin q) (Fin q) ℝ :=
  fun i j ↦ cov[(fun x : Fin q → ℝ ↦ x i), (fun x : Fin q → ℝ ↦ x j);
    initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalResponseConditionalKernel
      n r M q d u ep]

/-- Each covariance-matrix entry is the outer-weight variance times the row
coefficient inner product and the corresponding normal-projection inner product. -/
theorem outerWeightMatrixNormalResponseCovarianceMatrix_apply
    (n r M q : ℕ) (d : Fin q → Fin n → ℝ) (u : Fin q → Fin r → ℝ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ))
    (i j : Fin q) :
    outerWeightMatrixNormalResponseCovarianceMatrix n r M q d u ep i j =
      (outerWeightVariance r : ℝ) * (∑ k, d i k * d j k) *
        inner ℝ
          (outerWeightNormalProjection r
            (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1)
            ((EuclideanSpace.equiv (Fin r) ℝ).symm (u i)))
          (outerWeightNormalProjection r
            (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1)
            ((EuclideanSpace.equiv (Fin r) ℝ).symm (u j))) :=
  normalResponseCoordinate_covariance n r M q d u ep i j

end

end MMNNTrain
