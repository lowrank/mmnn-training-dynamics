import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryComplexOuterCauchyTail

/-!
Full-entry complex Cauchy tails for outer-weight cosine response columns.
The shared outer-phase circle estimate avoids a second hidden-disk argument.
-/

namespace MMNNTrain

open Metric Set MeasureTheory

noncomputable section

/-- The full-entry radius-two source-circle envelope for an outer-weight
cosine response column. -/
def entryComplexOuterWeightCosineFeatureRadiusTwoEnvelope
    (n r : ℕ) (W H : ℝ) : ℝ :=
  W * entryComplexOuterFeatureRadiusTwoEnvelope n r W H

/-- Every actual outer-weight cosine response is bounded on every radius-two
source circle by the entry outer-weight cap times the shared outer envelope. -/
theorem fullEntryEvent_sourceTaylorRescaledComplexOuterWeightCosineFeature_circle_bound
    {n r : ℕ} (B A W H : ℝ) (hH : 0 ≤ H)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ fullEntryEvent n r B A W H) (k : Fin n) (i : Fin r)
    (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1)
    (ζ : ℂ) (hζ : ζ ∈ sphere (y : ℂ) 2) :
    ‖sourceTaylorRescaledComplexOuterWeightCosineFeature
      (decodeInitialization z).1 (decodeInitialization z).2 k i ζ‖ ≤
      entryComplexOuterWeightCosineFeatureRadiusTwoEnvelope n r W H := by
  have hweight := fullEntryEvent_decoded_outerWeight_bounds B A W H z hz k i
  have hW : 0 ≤ W := (abs_nonneg _).trans hweight
  unfold sourceTaylorRescaledComplexOuterWeightCosineFeature
    complexOuterWeightCosineFeature
  calc
    ‖((decodeInitialization z).1.outerWeight k i : ℂ) *
        Complex.cos (complexOuterPhase (decodeInitialization z).1
          (decodeInitialization z).2 k (2 * ζ - 1))‖ =
        |(decodeInitialization z).1.outerWeight k i| *
          ‖Complex.cos (complexOuterPhase (decodeInitialization z).1
            (decodeInitialization z).2 k (2 * ζ - 1))‖ := by
      rw [norm_mul]
      simp
    _ ≤ |(decodeInitialization z).1.outerWeight k i| *
        Real.exp |(complexOuterPhase (decodeInitialization z).1
          (decodeInitialization z).2 k (2 * ζ - 1)).im| := by
      gcongr
      exact norm_complex_cos_le_exp_abs_im _
    _ ≤ W * Real.exp (Real.pi + (r : ℝ) * W *
        entryComplexHiddenRadiusSevenEnvelope n H) := by
      apply mul_le_mul hweight
      · gcongr
        calc
          |(complexOuterPhase (decodeInitialization z).1
              (decodeInitialization z).2 k (2 * ζ - 1)).im| ≤
              ‖complexOuterPhase (decodeInitialization z).1
                (decodeInitialization z).2 k (2 * ζ - 1)‖ :=
            Complex.abs_im_le_norm _
          _ ≤ Real.pi + (r : ℝ) * W *
              entryComplexHiddenRadiusSevenEnvelope n H := by
            simpa only [sourceTaylorRescaledComplexOuterPhase] using
              (fullEntryEvent_sourceTaylorRescaledComplexOuterPhase_circle_bound
                B A W H hH hz k y hy ζ hζ)
      · exact le_of_lt (Real.exp_pos _)
      · exact hW
    _ = entryComplexOuterWeightCosineFeatureRadiusTwoEnvelope n r W H := by rfl

/-- The full-entry radius-two response-circle bound gives an actual
outer-weight cosine direct-Taylor `H^10` tail with geometric factor `1/2`. -/
theorem fullEntryEvent_normalizedIntervalH10Norm_sub_outerWeightCosineFeature_sourceTaylorPolynomial_le_of_complex
    {n r : ℕ} (B A W H : ℝ) (hH : 0 ≤ H)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ fullEntryEvent n r B A W H) (k : Fin n) (i : Fin r)
    (M : ℕ) (hM : 10 ≤ M) :
    normalizedIntervalH10Norm
      (outerWeightCosineFeature (decodeInitialization z).1 (decodeInitialization z).2 k i -
        sourcePolynomialTest (sourceTaylorPolynomial
          (outerWeightCosineFeature (decodeInitialization z).1
            (decodeInitialization z).2 k i) M))
      ((contDiff_of_contDiff_sourceTaylorRescaled
        (outerWeightCosineFeature (decodeInitialization z).1 (decodeInitialization z).2 k i) 10
        ((contDiff_sourceTaylorRescaled_outerWeightCosineFeature (M + 1)
          (decodeInitialization z).1 (decodeInitialization z).2 k i).of_le
          (by exact_mod_cast hM.trans (Nat.le_succ _)))).sub
        (contDiff_sourcePolynomialTest (sourceTaylorPolynomial
          (outerWeightCosineFeature (decodeInitialization z).1
            (decodeInitialization z).2 k i) M) 10)) ≤
      √(∑ m : Fin 11, geometricTaylorH10DerivativeEnvelope M
        (entryComplexOuterWeightCosineFeatureRadiusTwoEnvelope n r W H)
        (2 : ℝ)⁻¹ m ^ 2) := by
  exact normalizedIntervalH10Norm_sub_outerWeightCosineFeature_sourceTaylorPolynomial_le_of_complex
    (decodeInitialization z).1 (decodeInitialization z).2 k i M hM
    (A := entryComplexOuterWeightCosineFeatureRadiusTwoEnvelope n r W H) (R := 2)
    (by norm_num) fun y hy ζ hζ =>
      fullEntryEvent_sourceTaylorRescaledComplexOuterWeightCosineFeature_circle_bound
        B A W H hH hz k i y hy ζ hζ

end

end MMNNTrain
