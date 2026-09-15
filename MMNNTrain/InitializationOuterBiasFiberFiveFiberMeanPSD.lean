import MMNNTrain.InitializationOuterBiasFiberFiveGramFiberMargin

/-!
Positive semidefiniteness of the exact product-phase fiber mean of the
width-rescaled five-mode row Gram matrix.

The result is deterministic: the fiber mean is an integral of positive
semidefinite row-Gram matrices.  It supplies no positive spectral margin.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- Each width-rescaled five-mode row Gram matrix is positive semidefinite. -/
theorem posSemidef_sourceTrigonometricFiveWidthRescaledRowGramMatrix
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterBiasCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) (b : Fin n → ℝ) :
    (sourceTrigonometricFiveWidthRescaledRowGramMatrix e b).PosSemidef := by
  change ((n : ℝ) • RealTrigPolynomial.sourceTrigonometricFiveOutputAnalysisRowGram
    (nonAmplitudeEnvironmentTuple n r (outerBiasFiberReassembly n r e b))).PosSemidef
  exact (RealTrigPolynomial.posSemidef_sourceTrigonometricFiveOutputAnalysisRowGram _).smul
    (Nat.cast_nonneg n)

private theorem integrable_sourceTrigonometricFiveNormalizedRowSum
    {n r : ℕ} (hn : n ≠ 0)
    (e : (Finset.univ \ initializationOuterBiasCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (i j : Fin 5) :
    Integrable (fun b ↦ sourceTrigonometricFiveNormalizedRowSum e b i j)
      (outerBiasFiberPhaseMeasure n) := by
  let _ : IsProbabilityMeasure fullPeriodUniformMeasure :=
    IsProbabilityMeasure.mk fullPeriodUniformMeasure_univ
  let _ : IsFiniteMeasure (outerBiasFiberPhaseMeasure n) := by
    unfold outerBiasFiberPhaseMeasure
    infer_instance
  unfold sourceTrigonometricFiveNormalizedRowSum
  apply integrable_finsetSum Finset.univ
  intro k _
  let hmeas :=
    measurable_sourceTrigonometricFiveNormalizedRowProduct_outerBiasFiber e i j k
  refine Integrable.of_bound hmeas.aestronglyMeasurable 1 ?_
  filter_upwards with b
  rw [Real.norm_eq_abs]
  exact abs_sourceTrigonometricFiveNormalizedRowProduct_le_one hn e b i j k

private theorem dotProduct_mulVec_sourceTrigonometricFiveNormalizedRowFiberMeanMatrix_eq_integral
    {n r : ℕ} (hn : n ≠ 0)
    (e : (Finset.univ \ initializationOuterBiasCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) (x : Fin 5 → ℝ) :
    dotProduct x (Matrix.mulVec (sourceTrigonometricFiveNormalizedRowFiberMeanMatrix e) x) =
      ∫ b, dotProduct x
        (Matrix.mulVec (sourceTrigonometricFiveWidthRescaledRowGramMatrix e b) x)
          ∂outerBiasFiberPhaseMeasure n := by
  have hintegrable (i j : Fin 5) :
      Integrable (fun b ↦ sourceTrigonometricFiveNormalizedRowSum e b i j)
        (outerBiasFiberPhaseMeasure n) :=
    integrable_sourceTrigonometricFiveNormalizedRowSum hn e i j
  change (∑ i, x i * ∑ j,
      (∫ b, sourceTrigonometricFiveNormalizedRowSum e b i j
        ∂outerBiasFiberPhaseMeasure n) * x j) = _
  calc
    ∑ i, x i * ∑ j,
        (∫ b, sourceTrigonometricFiveNormalizedRowSum e b i j
          ∂outerBiasFiberPhaseMeasure n) * x j =
        ∑ i, ∑ j, x i *
          ((∫ b, sourceTrigonometricFiveNormalizedRowSum e b i j
            ∂outerBiasFiberPhaseMeasure n) * x j) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
    _ = ∑ i, ∑ j, ∫ b, x i * sourceTrigonometricFiveNormalizedRowSum e b i j * x j
          ∂outerBiasFiberPhaseMeasure n := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      simp only [← integral_mul_const, ← integral_const_mul, mul_assoc]
    _ = ∫ b, ∑ i, ∑ j, x i * sourceTrigonometricFiveNormalizedRowSum e b i j * x j
        ∂outerBiasFiberPhaseMeasure n := by
      symm
      calc
        ∫ b, ∑ i, ∑ j, x i * sourceTrigonometricFiveNormalizedRowSum e b i j * x j
          ∂outerBiasFiberPhaseMeasure n =
            ∑ i, ∫ b, ∑ j, x i * sourceTrigonometricFiveNormalizedRowSum e b i j * x j
              ∂outerBiasFiberPhaseMeasure n :=
          integral_finsetSum Finset.univ fun i _ ↦
            integrable_finsetSum Finset.univ fun j _ ↦
              ((hintegrable i j).const_mul (x i)).mul_const (x j)
        _ = ∑ i, ∑ j, ∫ b, x i * sourceTrigonometricFiveNormalizedRowSum e b i j * x j
            ∂outerBiasFiberPhaseMeasure n := by
          apply Finset.sum_congr rfl
          intro i _
          exact integral_finsetSum Finset.univ fun j _ ↦
            ((hintegrable i j).const_mul (x i)).mul_const (x j)
    _ = ∫ b, dotProduct x
        (Matrix.mulVec (sourceTrigonometricFiveWidthRescaledRowGramMatrix e b) x)
          ∂outerBiasFiberPhaseMeasure n := by
      apply integral_congr_ae
      filter_upwards with b
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      unfold sourceTrigonometricFiveNormalizedRowSum
        sourceTrigonometricFiveWidthRescaledRowGramMatrix
      rw [sum_sourceTrigonometricFiveNormalizedRowProduct_eq_width_mul_rowGram]
      ring

/-- The exact product-phase fiber mean of the width-rescaled five-mode row
Gram matrix is positive semidefinite. -/
theorem posSemidef_sourceTrigonometricFiveNormalizedRowFiberMeanMatrix
    {n r : ℕ} (hn : n ≠ 0)
    (e : (Finset.univ \ initializationOuterBiasCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) :
    (sourceTrigonometricFiveNormalizedRowFiberMeanMatrix e).PosSemidef := by
  let _ : IsProbabilityMeasure fullPeriodUniformMeasure :=
    IsProbabilityMeasure.mk fullPeriodUniformMeasure_univ
  let _ : IsFiniteMeasure (outerBiasFiberPhaseMeasure n) := by
    unfold outerBiasFiberPhaseMeasure
    infer_instance
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · apply Matrix.IsHermitian.ext
    intro i j
    simp only [star_trivial]
    unfold sourceTrigonometricFiveNormalizedRowFiberMeanMatrix
      sourceTrigonometricFiveNormalizedRowFiberMean
    apply integral_congr_ae
    filter_upwards with b
    unfold sourceTrigonometricFiveNormalizedRowSum
    apply Finset.sum_congr rfl
    intro k _
    unfold sourceTrigonometricFiveNormalizedRowProduct
    ring
  · intro x
    simp only [star_trivial]
    rw [dotProduct_mulVec_sourceTrigonometricFiveNormalizedRowFiberMeanMatrix_eq_integral hn e x]
    exact integral_nonneg fun b ↦
      (posSemidef_sourceTrigonometricFiveWidthRescaledRowGramMatrix e b).dotProduct_mulVec_nonneg x

/-- The trace of the exact product-phase fiber mean is at most `5n`. -/
theorem trace_sourceTrigonometricFiveNormalizedRowFiberMeanMatrix_le_five_mul_width
    {n r : ℕ} (hn : n ≠ 0)
    (e : (Finset.univ \ initializationOuterBiasCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) :
    Matrix.trace (sourceTrigonometricFiveNormalizedRowFiberMeanMatrix e) ≤ 5 * (n : ℝ) := by
  let _ : IsProbabilityMeasure fullPeriodUniformMeasure :=
    IsProbabilityMeasure.mk fullPeriodUniformMeasure_univ
  let _ : IsFiniteMeasure (outerBiasFiberPhaseMeasure n) := by
    unfold outerBiasFiberPhaseMeasure
    infer_instance
  have hdiagonal (i : Fin 5) :
      (∫ b, sourceTrigonometricFiveNormalizedRowSum e b i i
        ∂outerBiasFiberPhaseMeasure n) ≤ (n : ℝ) := by
    calc
      (∫ b, sourceTrigonometricFiveNormalizedRowSum e b i i
          ∂outerBiasFiberPhaseMeasure n) ≤ ∫ _b, (n : ℝ) ∂outerBiasFiberPhaseMeasure n := by
        apply integral_mono_ae
        · exact integrable_sourceTrigonometricFiveNormalizedRowSum hn e i i
        · exact integrable_const _
        · filter_upwards with b
          unfold sourceTrigonometricFiveNormalizedRowSum
          calc
            ∑ k, sourceTrigonometricFiveNormalizedRowProduct e b i i k ≤
                ∑ _k : Fin n, (1 : ℝ) :=
              Finset.sum_le_sum fun k _ ↦
                (le_abs_self _).trans (abs_sourceTrigonometricFiveNormalizedRowProduct_le_one
                  hn e b i i k)
            _ = (n : ℝ) := by simp
      _ = (n : ℝ) := by
        rw [integral_const]
        simp [outerBiasFiberPhaseMeasure]
  change (∑ i : Fin 5, ∫ b, sourceTrigonometricFiveNormalizedRowSum e b i i
    ∂outerBiasFiberPhaseMeasure n) ≤ 5 * (n : ℝ)
  calc
    ∑ i : Fin 5, ∫ b, sourceTrigonometricFiveNormalizedRowSum e b i i
        ∂outerBiasFiberPhaseMeasure n ≤ ∑ _i : Fin 5, (n : ℝ) :=
      Finset.sum_le_sum fun i _ ↦ hdiagonal i
    _ = 5 * (n : ℝ) := by norm_num

end

end MMNNTrain
