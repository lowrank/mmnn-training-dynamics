import MMNNTrain.InitializationFullEntryComplexRowEnvelope

/-!
Row-wise full-entry Cauchy-to-`H^10` tails for initialized outer columns.
The bounds retain the actual row phase envelope and, for response columns,
the literal outer-weight entry.
-/

namespace MMNNTrain

open Metric Set MeasureTheory

noncomputable section

/-- On a source radius-two circle, an actual response column is bounded by
its literal outer-weight entry times the row-wise outer-feature envelope. -/
theorem fullEntryEvent_sourceTaylorRescaledComplexOuterWeightCosineFeature_circle_bound_row
    {n r : ℕ} (B A W H : ℝ) {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ fullEntryEvent n r B A W H) (k : Fin n) (i : Fin r)
    (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1)
    (ζ : ℂ) (hζ : ζ ∈ sphere (y : ℂ) 2) :
    ‖sourceTaylorRescaledComplexOuterWeightCosineFeature
      (decodeInitialization z).1 (decodeInitialization z).2 k i ζ‖ ≤
      |(decodeInitialization z).1.outerWeight k i| *
        entryComplexOuterFeatureRowRadiusTwoEnvelope H
          (decodeInitialization z).1 (decodeInitialization z).2 k := by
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
    _ ≤ |(decodeInitialization z).1.outerWeight k i| *
        Real.exp ‖complexOuterPhase (decodeInitialization z).1
          (decodeInitialization z).2 k (2 * ζ - 1)‖ := by
      gcongr
      exact Complex.abs_im_le_norm _
    _ ≤ |(decodeInitialization z).1.outerWeight k i| *
        Real.exp (entryComplexOuterPhaseRowRadiusTwoEnvelope H
          (decodeInitialization z).1 (decodeInitialization z).2 k) := by
      gcongr
      simpa only [sourceTaylorRescaledComplexOuterPhase] using
        (fullEntryEvent_sourceTaylorRescaledComplexOuterPhase_circle_bound_row
          B A W H hz k y hy ζ hζ)
    _ = |(decodeInitialization z).1.outerWeight k i| *
        entryComplexOuterFeatureRowRadiusTwoEnvelope H
          (decodeInitialization z).1 (decodeInitialization z).2 k := by rfl

/-- The row-wise source-circle bound gives an actual outer-feature `H^10`
Taylor tail with geometric parameter `1 / 2`. -/
theorem fullEntryEvent_normalizedIntervalH10Norm_sub_outerFeature_sourceTaylorPolynomial_le_row
    {n r : ℕ} (B A W H : ℝ) {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ fullEntryEvent n r B A W H) (k : Fin n)
    (M : ℕ) (hM : 10 ≤ M) :
    normalizedIntervalH10Norm
      (outerFeature (decodeInitialization z).1 (decodeInitialization z).2 k -
        sourcePolynomialTest (sourceTaylorPolynomial
          (outerFeature (decodeInitialization z).1 (decodeInitialization z).2 k) M))
      ((contDiff_of_contDiff_sourceTaylorRescaled
        (outerFeature (decodeInitialization z).1 (decodeInitialization z).2 k) 10
        ((contDiff_sourceTaylorRescaled_outerFeature (M + 1)
          (decodeInitialization z).1 (decodeInitialization z).2 k).of_le
          (by exact_mod_cast hM.trans (Nat.le_succ _)))).sub
        (contDiff_sourcePolynomialTest (sourceTaylorPolynomial
          (outerFeature (decodeInitialization z).1 (decodeInitialization z).2 k) M) 10)) ≤
      √(∑ m : Fin 11, geometricTaylorH10DerivativeEnvelope M
        (entryComplexOuterFeatureRowRadiusTwoEnvelope H
          (decodeInitialization z).1 (decodeInitialization z).2 k)
        (2 : ℝ)⁻¹ m ^ 2) := by
  exact normalizedIntervalH10Norm_sub_outerFeature_sourceTaylorPolynomial_le_of_complex
    (decodeInitialization z).1 (decodeInitialization z).2 k M hM
    (A := entryComplexOuterFeatureRowRadiusTwoEnvelope H
      (decodeInitialization z).1 (decodeInitialization z).2 k) (R := 2)
    (by norm_num) fun y hy ζ hζ =>
      fullEntryEvent_sourceTaylorRescaledComplexOuterFeature_circle_bound_row
        B A W H hz k y hy ζ hζ

/-- The row-wise source-circle bound gives an actual response-column `H^10`
Taylor tail with its literal outer-weight entry retained. -/
theorem fullEntryEvent_normalizedIntervalH10Norm_sub_outerWeightCosineFeature_sourceTaylorPolynomial_le_row
    {n r : ℕ} (B A W H : ℝ) {z : InitializationCoordinate n r → ℝ}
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
        (|(decodeInitialization z).1.outerWeight k i| *
          entryComplexOuterFeatureRowRadiusTwoEnvelope H
            (decodeInitialization z).1 (decodeInitialization z).2 k)
        (2 : ℝ)⁻¹ m ^ 2) := by
  exact normalizedIntervalH10Norm_sub_outerWeightCosineFeature_sourceTaylorPolynomial_le_of_complex
    (decodeInitialization z).1 (decodeInitialization z).2 k i M hM
    (A := |(decodeInitialization z).1.outerWeight k i| *
      entryComplexOuterFeatureRowRadiusTwoEnvelope H
        (decodeInitialization z).1 (decodeInitialization z).2 k) (R := 2)
    (by norm_num) fun y hy ζ hζ =>
      fullEntryEvent_sourceTaylorRescaledComplexOuterWeightCosineFeature_circle_bound_row
        B A W H hz k i y hy ζ hζ

end

end MMNNTrain
