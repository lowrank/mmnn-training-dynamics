import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorResidual
import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightEnvironmentHiddenTaylorContinuity

/-!
Joint finite-coordinate continuity of frozen hidden-Taylor phases and their
sine/cosine source features.
-/

namespace MMNNTrain

noncomputable section

private theorem continuous_uncurry_outerWeightMatrixEnvironmentHiddenTaylorPolynomial
    (n r M : ℕ) (i : Fin r) :
    Continuous (fun et : OuterWeightMatrixEnvironment n r × ℝ ↦
      outerWeightMatrixEnvironmentHiddenTaylorPolynomial n r M et.1 i et.2) := by
  unfold outerWeightMatrixEnvironmentHiddenTaylorPolynomial
  apply continuous_finsetSum
  intro m _
  have hmatrix : Continuous (fun et : OuterWeightMatrixEnvironment n r × ℝ ↦
      outerWeightMatrixEnvironmentHiddenTaylorMatrix n r M et.1 i m) :=
    ((continuous_apply m).comp ((continuous_apply i).comp
      (continuous_outerWeightMatrixEnvironmentHiddenTaylorMatrix n r M))).comp continuous_fst
  exact (continuous_const.mul hmatrix).mul (continuous_snd.pow m.1)

private theorem continuous_outerWeightMatrixEnvironmentOuterBias
    (n r : ℕ) (k : Fin n) :
    Continuous (fun e : OuterWeightMatrixEnvironment n r ↦
      (uniformFixedBlockFromOuterWeightMatrixEnvironment n r e).2.2 k) :=
  (continuous_apply k).comp (continuous_snd.comp
    (continuous_snd.comp (continuous_uniformFixedBlockFromOuterWeightMatrixEnvironment n r)))

/-- The frozen hidden-Taylor phase is jointly continuous in the exposed
environment, outer matrix, and source coordinate. -/
theorem continuous_uncurry_outerWeightMatrixEnvironmentFrozenHiddenTaylorPhase
    (n r M : ℕ) (k : Fin n) :
    Continuous (fun eat : (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) × ℝ ↦
      outerWeightMatrixEnvironmentFrozenHiddenTaylorPhase n r M eat.1.1 eat.1.2 k eat.2) := by
  unfold outerWeightMatrixEnvironmentFrozenHiddenTaylorPhase
  refine (continuous_outerWeightMatrixEnvironmentOuterBias n r k).comp continuous_fst.fst |>.add ?_
  apply continuous_finsetSum
  intro i _
  have hmatrix : Continuous (fun eat :
      (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) × ℝ ↦ eat.1.2 k i) :=
    ((continuous_apply i).comp ((continuous_apply k).comp
      (continuous_snd.comp continuous_fst)))
  have hpoly : Continuous (fun eat :
      (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) × ℝ ↦
      outerWeightMatrixEnvironmentHiddenTaylorPolynomial n r M eat.1.1 i eat.2) :=
    (continuous_uncurry_outerWeightMatrixEnvironmentHiddenTaylorPolynomial n r M i).comp
      (continuous_fst.fst.prodMk continuous_snd)
  exact hmatrix.mul hpoly

/-- The frozen hidden-Taylor sine feature is jointly continuous in its finite
environment, outer matrix, and source coordinate. -/
theorem continuous_uncurry_outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature
    (n r M : ℕ) (k : Fin n) :
    Continuous (fun eat : (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) × ℝ ↦
      outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature n r M eat.1.1 eat.1.2 k eat.2) := by
  unfold outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature
  apply Real.continuous_sin.comp
  exact (continuous_uncurry_outerWeightMatrixEnvironmentFrozenHiddenTaylorPhase n r M k).comp
    (continuous_fst.prodMk ((continuous_snd.add continuous_const).div continuous_const
      (fun _ ↦ by norm_num)))

/-- The frozen hidden-Taylor cosine feature is jointly continuous in its finite
environment, outer matrix, and source coordinate. -/
theorem continuous_uncurry_outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature
    (n r M : ℕ) (k : Fin n) :
    Continuous (fun eat : (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) × ℝ ↦
      outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature n r M
        eat.1.1 eat.1.2 k eat.2) := by
  unfold outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature
  apply Real.continuous_cos.comp
  exact (continuous_uncurry_outerWeightMatrixEnvironmentFrozenHiddenTaylorPhase n r M k).comp
    (continuous_fst.prodMk ((continuous_snd.add continuous_const).div continuous_const
      (fun _ ↦ by norm_num)))

end

end MMNNTrain
