import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexOuterExtension
import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterResponseTaylor

/-!
The deterministic entire extension of an initialized cosine--outer-weight
response column.  This supplies only the exact complex continuation and its
real-axis bridge; disk bounds, probability events, and Taylor tails belong to
later modules.
-/

namespace MMNNTrain

noncomputable section

/-- The complex entire continuation of one initialized cosine--outer-weight
response column. -/
def complexOuterWeightCosineFeature {n r : ℕ} (fixed : FixedParameters n r)
    (trainable : TrainableParameters n r) (k : Fin n) (i : Fin r) (z : ℂ) : ℂ :=
  fixed.outerWeight k i * Complex.cos (complexOuterPhase fixed trainable k z)

/-- The complex response column is entire. -/
theorem differentiable_complexOuterWeightCosineFeature {n r : ℕ}
    (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (k : Fin n) (i : Fin r) :
    Differentiable ℂ (complexOuterWeightCosineFeature fixed trainable k i) := by
  unfold complexOuterWeightCosineFeature
  exact (differentiable_const _).mul
    (Complex.differentiable_cos.comp
      (differentiable_complexOuterPhase fixed trainable k))

/-- On real inputs the complex response continuation agrees exactly with the
real cosine--outer-weight response column. -/
theorem complexOuterWeightCosineFeature_ofReal {n r : ℕ}
    (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (k : Fin n) (i : Fin r) (x : ℝ) :
    complexOuterWeightCosineFeature fixed trainable k i x =
      outerWeightCosineFeature fixed trainable k i x := by
  simp [complexOuterWeightCosineFeature, outerWeightCosineFeature,
    complexOuterPhase_ofReal, Complex.ofReal_cos, mul_comm]

/-- The source-rescaled complex response column. -/
def sourceTaylorRescaledComplexOuterWeightCosineFeature {n r : ℕ}
    (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (k : Fin n) (i : Fin r) (z : ℂ) : ℂ :=
  complexOuterWeightCosineFeature fixed trainable k i (2 * z - 1)

/-- The source-rescaled complex response column is entire. -/
theorem differentiable_sourceTaylorRescaledComplexOuterWeightCosineFeature
    {n r : ℕ} (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (k : Fin n) (i : Fin r) :
    Differentiable ℂ
      (sourceTaylorRescaledComplexOuterWeightCosineFeature fixed trainable k i) := by
  unfold sourceTaylorRescaledComplexOuterWeightCosineFeature
  apply (differentiable_complexOuterWeightCosineFeature fixed trainable k i).comp
  fun_prop

/-- Exact real-axis restriction used by the complex Cauchy bridge for a
cosine--outer-weight response column. -/
theorem sourceTaylorRescaledComplexOuterWeightCosineFeature_restricts {n r : ℕ}
    (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (k : Fin n) (i : Fin r) (t : ℝ) :
    sourceTaylorRescaled (outerWeightCosineFeature fixed trainable k i) t =
      (sourceTaylorRescaledComplexOuterWeightCosineFeature fixed trainable k i t).re := by
  unfold sourceTaylorRescaled sourceTaylorRescaledComplexOuterWeightCosineFeature
  rw [show ((2 : ℂ) * (t : ℂ) - 1) = ((2 * t - 1 : ℝ) : ℂ) by norm_num]
  rw [complexOuterWeightCosineFeature_ofReal]
  rfl

end

end MMNNTrain
