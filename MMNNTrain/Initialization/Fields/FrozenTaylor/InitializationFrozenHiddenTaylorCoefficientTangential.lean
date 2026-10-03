import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorResidual

/-!
Tangential invariance of the frozen hidden-Taylor coefficient field.

The hidden-Taylor phase only sees the selected tangential outer matrix.  Thus
the residual, cosine features, and coefficient vector used by the normal
Gaussian action can be frozen after tangential phase exposure.  This module
does not make a probabilistic or exact-score comparison claim.
-/

namespace MMNNTrain

noncomputable section

/-- The frozen sine feature depends only on the hidden-Taylor tangential part
of the exposed outer matrix. -/
theorem outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature_tangential_eq
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (k : Fin n) (x : ℝ) :
    outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature n r M e
      (fun l => (outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M e).mulVec (A l))
      k x =
    outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature n r M e A k x := by
  unfold outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature
  rw [outerWeightMatrixEnvironmentFrozenHiddenTaylorPhase_tangential_eq]

/-- The frozen cosine feature depends only on the hidden-Taylor tangential part
of the exposed outer matrix. -/
theorem outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature_tangential_eq
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (k : Fin n) (x : ℝ) :
    outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature n r M e
      (fun l => (outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M e).mulVec (A l))
      k x =
    outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature n r M e A k x := by
  unfold outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature
  rw [outerWeightMatrixEnvironmentFrozenHiddenTaylorPhase_tangential_eq]

/-- The frozen residual depends only on the hidden-Taylor tangential part of
the exposed outer matrix. -/
theorem outerWeightMatrixEnvironmentFrozenHiddenTaylorResidual_tangential_eq
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (x : ℝ) :
    outerWeightMatrixEnvironmentFrozenHiddenTaylorResidual n r M e
      (fun l => (outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M e).mulVec (A l))
      target x =
    outerWeightMatrixEnvironmentFrozenHiddenTaylorResidual n r M e A target x := by
  unfold outerWeightMatrixEnvironmentFrozenHiddenTaylorResidual
  apply congrArg (fun q : ℝ => outerWeightMatrixEnvironmentOutputBias n r e - target x + q)
  apply Finset.sum_congr rfl
  intro k _
  rw [outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature_tangential_eq]

/-- The frozen coefficient vector depends only on the hidden-Taylor tangential
part of the exposed outer matrix. -/
theorem outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient_tangential_eq
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target v : ℝ → ℝ) (k : Fin n) :
    outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M e
      (fun l => (outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M e).mulVec (A l))
      target v k =
    outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M e A target v k := by
  unfold outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient
  congr 2
  funext x
  rw [outerWeightMatrixEnvironmentFrozenHiddenTaylorResidual_tangential_eq,
    outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature_tangential_eq]

end

end MMNNTrain
