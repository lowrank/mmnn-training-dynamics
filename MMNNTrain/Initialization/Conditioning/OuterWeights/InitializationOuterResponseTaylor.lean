import MMNNTrain.Initialization.Fields.Uniform.InitializationOuterFeatureTaylor

/-!
Taylor envelopes for the cosine--outer-weight response columns.  Cosine is
handled by an outer-bias shift of `pi / 2`, reusing the verified outer-sine
Faà di Bruno calculation rather than duplicating it.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- Shift every outer bias by one fixed scalar, leaving all feature weights
and inner parameters unchanged. -/
def outerBiasShift {n r : ℕ} (fixed : FixedParameters n r) (γ : ℝ) : FixedParameters n r where
  innerFrequency := fixed.innerFrequency
  innerPhase := fixed.innerPhase
  outerWeight := fixed.outerWeight
  outerBias := fun k => fixed.outerBias k + γ

/-- A common outer-bias shift adds the same scalar to each outer phase. -/
theorem outerPhase_outerBiasShift {n r : ℕ} (fixed : FixedParameters n r)
    (trainable : TrainableParameters n r) (γ : ℝ) (k : Fin n) (x : ℝ) :
    outerPhase (outerBiasShift fixed γ) trainable k x =
      outerPhase fixed trainable k x + γ := by
  unfold outerPhase hiddenCurve hiddenCoordinate innerFeature outerBiasShift
  ring

/-- One cosine--outer-weight column in the hidden response family. -/
def outerWeightCosineFeature {n r : ℕ} (fixed : FixedParameters n r)
    (trainable : TrainableParameters n r) (k : Fin n) (i : Fin r) (x : ℝ) : ℝ :=
  Real.cos (outerPhase fixed trainable k x) * fixed.outerWeight k i

/-- A cosine column is a scalar multiple of a sine outer feature after the
common `pi / 2` outer-bias shift. -/
theorem outerWeightCosineFeature_eq_shiftedOuterFeature {n r : ℕ}
    (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (k : Fin n) (i : Fin r) :
    outerWeightCosineFeature fixed trainable k i =
      fun x => fixed.outerWeight k i *
        outerFeature (outerBiasShift fixed (Real.pi / 2)) trainable k x := by
  funext x
  unfold outerWeightCosineFeature outerFeature
  rw [outerPhase_outerBiasShift, Real.sin_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
  ring

/-- The named envelope of a cosine--outer-weight response column. -/
def outerWeightCosineDerivativeEnvelope {n r : ℕ} (fixed : FixedParameters n r)
    (trainable : TrainableParameters n r) (k : Fin n) (i : Fin r) (m : ℕ) : ℝ :=
  |fixed.outerWeight k i| * outerFeatureDerivativeEnvelope fixed trainable k m

/-- The response-column derivative envelope is nonnegative. -/
theorem outerWeightCosineDerivativeEnvelope_nonneg {n r : ℕ}
    (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (k : Fin n) (i : Fin r) (m : ℕ) :
    0 ≤ outerWeightCosineDerivativeEnvelope fixed trainable k i m := by
  unfold outerWeightCosineDerivativeEnvelope
  exact mul_nonneg (abs_nonneg _) (outerFeatureDerivativeEnvelope_nonneg fixed trainable k m)

/-- The source rescaling of a response column is a scalar multiple of the
corresponding shifted outer feature. -/
theorem sourceTaylorRescaled_outerWeightCosineFeature {n r : ℕ}
    (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (k : Fin n) (i : Fin r) :
    sourceTaylorRescaled (outerWeightCosineFeature fixed trainable k i) =
      fun t => fixed.outerWeight k i *
        sourceTaylorRescaled (outerFeature (outerBiasShift fixed (Real.pi / 2)) trainable k) t := by
  rw [outerWeightCosineFeature_eq_shiftedOuterFeature]
  rfl

/-- The rescaled response column is smooth at every finite order. -/
theorem contDiff_sourceTaylorRescaled_outerWeightCosineFeature {n r : ℕ}
    (m : ℕ) (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (k : Fin n) (i : Fin r) :
    ContDiff ℝ m (sourceTaylorRescaled (outerWeightCosineFeature fixed trainable k i)) := by
  rw [sourceTaylorRescaled_outerWeightCosineFeature]
  exact contDiff_const.mul
    (contDiff_sourceTaylorRescaled_outerFeature (m := m)
      (outerBiasShift fixed (Real.pi / 2)) trainable k)

/-- The shifted-sine envelope controls every response-column derivative. -/
theorem norm_iteratedDerivWithin_sourceTaylorRescaled_outerWeightCosineFeature_le
    {n r : ℕ} (m : ℕ) (fixed : FixedParameters n r)
    (trainable : TrainableParameters n r) (k : Fin n) (i : Fin r)
    (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
    ‖iteratedDerivWithin m
        (sourceTaylorRescaled (outerWeightCosineFeature fixed trainable k i)) (Icc 0 1) y‖ ≤
      outerWeightCosineDerivativeEnvelope fixed trainable k i m := by
  rw [sourceTaylorRescaled_outerWeightCosineFeature, iteratedDerivWithin_const_mul_field]
  rw [Real.norm_eq_abs, abs_mul]
  simpa only [outerWeightCosineDerivativeEnvelope, outerFeatureDerivativeEnvelope,
    outerPhaseDerivativeEnvelope, outerBiasShift, ← Real.norm_eq_abs] using
    mul_le_mul_of_nonneg_left
      (norm_iteratedDerivWithin_sourceTaylorRescaled_outerFeature_le m
        (outerBiasShift fixed (Real.pi / 2)) trainable k y hy)
      (abs_nonneg _)

/-- A response column belongs to normalized source `L²`. -/
theorem outerWeightCosineFeature_memLpTwo {n r : ℕ}
    (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (k : Fin n) (i : Fin r) :
    MemLp (outerWeightCosineFeature fixed trainable k i) 2 normalizedIntervalMeasure := by
  rw [outerWeightCosineFeature_eq_shiftedOuterFeature]
  exact (outerFeature_memLpTwo (outerBiasShift fixed (Real.pi / 2)) trainable k).const_mul _

/-- The direct source Taylor candidate for a response column has a factorial
normalized-`L²` remainder bound. -/
theorem norm_sub_outerWeightCosineFeature_sourceTaylorPolynomialTestL2_le {n r : ℕ}
    (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (k : Fin n) (i : Fin r) (M : ℕ) :
    ‖(outerWeightCosineFeature_memLpTwo fixed trainable k i).toLp
        (outerWeightCosineFeature fixed trainable k i) -
        sourcePolynomialTestL2
          (sourceTaylorPolynomial (outerWeightCosineFeature fixed trainable k i) M)‖ ≤
      outerWeightCosineDerivativeEnvelope fixed trainable k i (M + 1) / M.factorial := by
  apply norm_sub_sourceTaylorPolynomialTestL2_le
    (outerWeightCosineFeature_memLpTwo fixed trainable k i)
    (outerWeightCosineDerivativeEnvelope_nonneg fixed trainable k i (M + 1))
    (contDiff_sourceTaylorRescaled_outerWeightCosineFeature (M + 1) fixed trainable k i).contDiffOn
  intro y hy
  exact norm_iteratedDerivWithin_sourceTaylorRescaled_outerWeightCosineFeature_le
    (M + 1) fixed trainable k i y hy

end

end MMNNTrain
