import MMNNTrain.InitializationOuterWeightEnvironmentHiddenTaylorNormalResponseVariance

/-!
The exact coordinate bridge from the frozen hidden-Taylor normal matrix to the
fixed-subspace scalar surrogate.  This is only algebra for the frozen normal
component: it does not identify the response with the actual score or hidden kick.
-/

namespace MMNNTrain

noncomputable section

/-- After freezing the outer-free environment, each coordinate of a finite
normal response applied to the normal component is the fixed-subspace normal
scalar surrogate. -/
theorem outerWeightMatrixNormalResponseAction_parametricNormal_apply_eq_surrogate
    (n r M q : ℕ) (e : OuterWeightMatrixEnvironment n r)
    (d : Fin q → Fin n → ℝ) (u : Fin q → Fin r → ℝ) (j : Fin q)
    (z : InitializationCoordinate n r → ℝ) :
    outerWeightMatrixNormalResponseAction n r q d u
      ((outerWeightMatrixParametricMatrixPairFunctional n r
        (outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M)
        (outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix n r M)
        (e, initializationOuterWeightMatrix n r z)).snd) j =
      initializationOuterWeightNormalScalarSurrogate
        (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M e) (d j)
        ((EuclideanSpace.equiv (Fin r) ℝ).symm (u j)) z := by
  rw [outerWeightMatrixNormalResponseAction_apply]
  exact outerWeightMatrixEnvironmentHiddenTaylorScalarNormalResponse_eq_surrogate
    n r M e (d j) (u j) z

end

end MMNNTrain
