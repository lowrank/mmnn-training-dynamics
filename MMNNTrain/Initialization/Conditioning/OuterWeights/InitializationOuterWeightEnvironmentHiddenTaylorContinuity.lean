import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightEnvironmentHiddenTaylorMatrix
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformFixedHiddenTaylorContinuity

/-!
Continuity of hidden-Taylor data in the exposed outer-weight environment.
-/

namespace MMNNTrain

noncomputable section

/-- Reading the uniform fixed block from the exposed environment is continuous. -/
theorem continuous_uniformFixedBlockFromOuterWeightMatrixEnvironment (n r : ℕ) :
    Continuous (uniformFixedBlockFromOuterWeightMatrixEnvironment n r) := by
  unfold uniformFixedBlockFromOuterWeightMatrixEnvironment
  exact (continuous_pi fun j ↦ continuous_apply _).prodMk
    ((continuous_pi fun j ↦ continuous_apply _).prodMk
      (continuous_pi fun k ↦ continuous_apply _))

/-- Reading one hidden-weight row from the exposed environment is continuous. -/
theorem continuous_outerWeightMatrixEnvironmentHiddenWeightRow (n r : ℕ) (i : Fin r) :
    Continuous (fun e : OuterWeightMatrixEnvironment n r ↦
      outerWeightMatrixEnvironmentHiddenWeightRow n r e i) := by
  unfold outerWeightMatrixEnvironmentHiddenWeightRow
  exact continuous_pi fun j ↦ continuous_apply _

/-- Reading one hidden bias from the exposed environment is continuous. -/
theorem continuous_outerWeightMatrixEnvironmentHiddenBias (n r : ℕ) (i : Fin r) :
    Continuous (fun e : OuterWeightMatrixEnvironment n r ↦
      outerWeightMatrixEnvironmentHiddenBias n r e i) := by
  unfold outerWeightMatrixEnvironmentHiddenBias
  exact continuous_apply _

/-- The finite hidden-Taylor matrix is continuous in the exposed environment. -/
theorem continuous_outerWeightMatrixEnvironmentHiddenTaylorMatrix (n r M : ℕ) :
    Continuous (outerWeightMatrixEnvironmentHiddenTaylorMatrix n r M) := by
  unfold outerWeightMatrixEnvironmentHiddenTaylorMatrix
  apply continuous_pi
  intro i
  apply continuous_pi
  intro m
  have hlinear : Continuous (fun e : OuterWeightMatrixEnvironment n r ↦
      uniformFixedBlockHiddenTaylorLinearFunctional n r
        (uniformFixedBlockFromOuterWeightMatrixEnvironment n r e)
        (outerWeightMatrixEnvironmentHiddenWeightRow n r e i) m.1) :=
    (continuous_uniformFixedBlockHiddenTaylorLinearFunctional n r m.1).comp
      ((continuous_uniformFixedBlockFromOuterWeightMatrixEnvironment n r).prodMk
        (continuous_outerWeightMatrixEnvironmentHiddenWeightRow n r i))
  by_cases hm : m.1 = 0
  · simp only [hm, ↓reduceIte]
    have hlinearZero : Continuous (fun e : OuterWeightMatrixEnvironment n r ↦
        uniformFixedBlockHiddenTaylorLinearFunctional n r
          (uniformFixedBlockFromOuterWeightMatrixEnvironment n r e)
          (outerWeightMatrixEnvironmentHiddenWeightRow n r e i) 0) := by
      simpa only [hm] using hlinear
    exact (continuous_outerWeightMatrixEnvironmentHiddenBias n r i).add hlinearZero
  · simp only [hm, ↓reduceIte, zero_add]
    exact hlinear

end

end MMNNTrain
