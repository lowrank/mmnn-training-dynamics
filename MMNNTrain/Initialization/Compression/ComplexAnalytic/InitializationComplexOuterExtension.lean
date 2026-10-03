import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexHiddenExtension

/-!
The deterministic entire extensions of the initialized outer phase and outer
sine feature.  This is the exact real-axis bridge for the Cauchy Taylor route;
it deliberately contains no disk bound, probability event, or tail estimate.
-/

namespace MMNNTrain

noncomputable section

/-- The complex entire continuation of one initialized outer affine phase. -/
def complexOuterPhase {n r : ℕ} (fixed : FixedParameters n r)
    (trainable : TrainableParameters n r) (k : Fin n) (z : ℂ) : ℂ :=
  fixed.outerBias k +
    ∑ i, fixed.outerWeight k i * complexHiddenCoordinate fixed trainable i z

/-- The complex outer phase is entire. -/
theorem differentiable_complexOuterPhase {n r : ℕ} (fixed : FixedParameters n r)
    (trainable : TrainableParameters n r) (k : Fin n) :
    Differentiable ℂ (complexOuterPhase fixed trainable k) := by
  unfold complexOuterPhase
  apply Differentiable.add (differentiable_const _)
  have hsum : Differentiable ℂ (∑ i : Fin r, fun z : ℂ =>
      (fixed.outerWeight k i : ℂ) * complexHiddenCoordinate fixed trainable i z) := by
    apply Differentiable.sum
    intro i _
    exact (differentiable_const _).mul
      (differentiable_complexHiddenCoordinate fixed trainable i)
  have hsum_apply : (fun z : ℂ => ∑ i,
      (fixed.outerWeight k i : ℂ) * complexHiddenCoordinate fixed trainable i z) =
      ∑ i : Fin r, fun z : ℂ =>
        (fixed.outerWeight k i : ℂ) * complexHiddenCoordinate fixed trainable i z := by
    funext z
    simp
  rw [hsum_apply]
  exact hsum

/-- On real inputs the complex outer phase agrees exactly with the real one. -/
theorem complexOuterPhase_ofReal {n r : ℕ} (fixed : FixedParameters n r)
    (trainable : TrainableParameters n r) (k : Fin n) (x : ℝ) :
    complexOuterPhase fixed trainable k x = outerPhase fixed trainable k x := by
  simp [complexOuterPhase, outerPhase, hiddenCurve,
    complexHiddenCoordinate_ofReal]

/-- The complex entire continuation of one initialized outer sine feature. -/
def complexOuterFeature {n r : ℕ} (fixed : FixedParameters n r)
    (trainable : TrainableParameters n r) (k : Fin n) (z : ℂ) : ℂ :=
  Complex.sin (complexOuterPhase fixed trainable k z)

/-- The complex outer sine feature is entire. -/
theorem differentiable_complexOuterFeature {n r : ℕ} (fixed : FixedParameters n r)
    (trainable : TrainableParameters n r) (k : Fin n) :
    Differentiable ℂ (complexOuterFeature fixed trainable k) := by
  unfold complexOuterFeature
  exact Complex.differentiable_sin.comp
    (differentiable_complexOuterPhase fixed trainable k)

/-- On real inputs the complex outer feature agrees exactly with the real
outer feature. -/
theorem complexOuterFeature_ofReal {n r : ℕ} (fixed : FixedParameters n r)
    (trainable : TrainableParameters n r) (k : Fin n) (x : ℝ) :
    complexOuterFeature fixed trainable k x = outerFeature fixed trainable k x := by
  simp [complexOuterFeature, outerFeature, complexOuterPhase_ofReal,
    Complex.ofReal_sin]

/-- The source-rescaled complex outer phase. -/
def sourceTaylorRescaledComplexOuterPhase {n r : ℕ} (fixed : FixedParameters n r)
    (trainable : TrainableParameters n r) (k : Fin n) (z : ℂ) : ℂ :=
  complexOuterPhase fixed trainable k (2 * z - 1)

/-- The source-rescaled complex outer phase is entire. -/
theorem differentiable_sourceTaylorRescaledComplexOuterPhase {n r : ℕ}
    (fixed : FixedParameters n r) (trainable : TrainableParameters n r) (k : Fin n) :
    Differentiable ℂ (sourceTaylorRescaledComplexOuterPhase fixed trainable k) := by
  unfold sourceTaylorRescaledComplexOuterPhase
  apply (differentiable_complexOuterPhase fixed trainable k).comp
  fun_prop

/-- Exact real-axis restriction of the source-rescaled outer phase. -/
theorem sourceTaylorRescaledComplexOuterPhase_restricts {n r : ℕ}
    (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (k : Fin n) (t : ℝ) :
    sourceTaylorRescaled (outerPhase fixed trainable k) t =
      (sourceTaylorRescaledComplexOuterPhase fixed trainable k t).re := by
  unfold sourceTaylorRescaled sourceTaylorRescaledComplexOuterPhase
  rw [show ((2 : ℂ) * (t : ℂ) - 1) = ((2 * t - 1 : ℝ) : ℂ) by norm_num]
  rw [complexOuterPhase_ofReal]
  rfl

/-- The source-rescaled complex outer sine feature. -/
def sourceTaylorRescaledComplexOuterFeature {n r : ℕ} (fixed : FixedParameters n r)
    (trainable : TrainableParameters n r) (k : Fin n) (z : ℂ) : ℂ :=
  complexOuterFeature fixed trainable k (2 * z - 1)

/-- The source-rescaled complex outer sine feature is entire. -/
theorem differentiable_sourceTaylorRescaledComplexOuterFeature {n r : ℕ}
    (fixed : FixedParameters n r) (trainable : TrainableParameters n r) (k : Fin n) :
    Differentiable ℂ (sourceTaylorRescaledComplexOuterFeature fixed trainable k) := by
  unfold sourceTaylorRescaledComplexOuterFeature
  apply (differentiable_complexOuterFeature fixed trainable k).comp
  fun_prop

/-- Exact real-axis restriction used by the complex Cauchy bridge for an
outer sine feature. -/
theorem sourceTaylorRescaledComplexOuterFeature_restricts {n r : ℕ}
    (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (k : Fin n) (t : ℝ) :
    sourceTaylorRescaled (outerFeature fixed trainable k) t =
      (sourceTaylorRescaledComplexOuterFeature fixed trainable k t).re := by
  unfold sourceTaylorRescaled sourceTaylorRescaledComplexOuterFeature
  rw [show ((2 : ℂ) * (t : ℂ) - 1) = ((2 * t - 1 : ℝ) : ℂ) by norm_num]
  rw [complexOuterFeature_ofReal]
  rfl

end

end MMNNTrain
