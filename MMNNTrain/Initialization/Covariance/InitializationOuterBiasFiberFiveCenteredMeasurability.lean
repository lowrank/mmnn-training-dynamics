import MMNNTrain.Initialization.Covariance.InitializationOuterBiasFiberFiveHoeffding
import Mathlib.MeasureTheory.Integral.Prod

/-!
Joint measurability of the fixed-fiber centered five-mode Gram statistic.

The product-phase mean is retained as an explicit measurable function of the
non-bias environment.  This exposes the exact centered deviation needed when
the fixed-fiber tail is integrated against the conditional outer-bias kernel.
No population margin or unconditional tail is asserted here.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The exact product measure of all outer-bias phase coordinates. -/
def outerBiasFiberPhaseMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n ↦ fullPeriodUniformMeasure

/-- The width-rescaled five-mode Gram entry on a fixed outer-bias fiber. -/
def sourceTrigonometricFiveNormalizedRowSum {n r : ℕ}
    (e : (Finset.univ \ initializationOuterBiasCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (b : Fin n → ℝ) (i j : Fin 5) : ℝ :=
  ∑ k, sourceTrigonometricFiveNormalizedRowProduct e b i j k

/-- The product-phase expectation of a width-rescaled five-mode Gram entry
on a fixed non-bias fiber. -/
def sourceTrigonometricFiveNormalizedRowFiberMean {n r : ℕ}
    (e : (Finset.univ \ initializationOuterBiasCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (i j : Fin 5) : ℝ :=
  ∫ b, sourceTrigonometricFiveNormalizedRowSum e b i j ∂outerBiasFiberPhaseMeasure n

/-- The centered width-rescaled five-mode Gram entry on a fixed outer-bias
fiber. -/
def sourceTrigonometricFiveNormalizedRowCenteredDeviation {n r : ℕ}
    (e : (Finset.univ \ initializationOuterBiasCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (b : Fin n → ℝ) (i j : Fin 5) : ℝ :=
  sourceTrigonometricFiveNormalizedRowSum e b i j -
    sourceTrigonometricFiveNormalizedRowFiberMean e i j

/-- The actual normalized five-mode row sum is jointly measurable in its
non-bias environment and full outer-bias vector. -/
theorem measurable_uncurry_sourceTrigonometricFiveNormalizedRowSum
    {n r : ℕ} (i j : Fin 5) :
    Measurable
      (fun p : ((Finset.univ \ initializationOuterBiasCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) × (Fin n → ℝ) ↦
        sourceTrigonometricFiveNormalizedRowSum p.1 p.2 i j) := by
  unfold sourceTrigonometricFiveNormalizedRowSum
  apply Finset.measurable_sum
  intro k _
  unfold sourceTrigonometricFiveNormalizedRowProduct
  exact
    (measurable_const.mul
      (measurable_outerBiasFiberReassembly_sourceTrigonometricFiveAnalysisCoefficient i k)).mul
    (measurable_outerBiasFiberReassembly_sourceTrigonometricFiveAnalysisCoefficient j k)

/-- The exact product-fiber mean is measurable in the frozen non-bias
environment. -/
theorem measurable_sourceTrigonometricFiveNormalizedRowFiberMean
    {n r : ℕ} (i j : Fin 5) :
    Measurable (fun e : (Finset.univ \ initializationOuterBiasCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ ↦
      sourceTrigonometricFiveNormalizedRowFiberMean e i j) := by
  let _ : IsProbabilityMeasure fullPeriodUniformMeasure :=
    IsProbabilityMeasure.mk fullPeriodUniformMeasure_univ
  let _ : IsFiniteMeasure (outerBiasFiberPhaseMeasure n) := by
    unfold outerBiasFiberPhaseMeasure
    infer_instance
  unfold sourceTrigonometricFiveNormalizedRowFiberMean
  let hmeas :=
    measurable_uncurry_sourceTrigonometricFiveNormalizedRowSum (n := n) (r := r) i j
  exact hmeas.stronglyMeasurable.integral_prod_right'.measurable

/-- The centered row statistic is exactly the sum centered by the coordinate
wise product-phase means used in the fixed-fiber Hoeffding theorem. -/
theorem sourceTrigonometricFiveNormalizedRowCenteredDeviation_eq_sum_centered
    {n r : ℕ} (hn : n ≠ 0)
    (e : (Finset.univ \ initializationOuterBiasCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (b : Fin n → ℝ) (i j : Fin 5) :
    sourceTrigonometricFiveNormalizedRowCenteredDeviation e b i j =
      ∑ k, (sourceTrigonometricFiveNormalizedRowProduct e b i j k -
        (outerBiasFiberPhaseMeasure n)[fun b ↦
          sourceTrigonometricFiveNormalizedRowProduct e b i j k]) := by
  let _ : IsProbabilityMeasure fullPeriodUniformMeasure :=
    IsProbabilityMeasure.mk fullPeriodUniformMeasure_univ
  let _ : IsFiniteMeasure (outerBiasFiberPhaseMeasure n) := by
    unfold outerBiasFiberPhaseMeasure
    infer_instance
  have hintegrable (k : Fin n) :
      Integrable (fun b ↦ sourceTrigonometricFiveNormalizedRowProduct e b i j k)
        (outerBiasFiberPhaseMeasure n) := by
    let hmeas :=
      measurable_sourceTrigonometricFiveNormalizedRowProduct_outerBiasFiber e i j k
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 ?_
    filter_upwards with b
    rw [Real.norm_eq_abs]
    exact abs_sourceTrigonometricFiveNormalizedRowProduct_le_one hn e b i j k
  unfold sourceTrigonometricFiveNormalizedRowCenteredDeviation
  unfold sourceTrigonometricFiveNormalizedRowFiberMean
  unfold sourceTrigonometricFiveNormalizedRowSum
  rw [integral_finsetSum Finset.univ (fun k _ ↦ hintegrable k)]
  rw [← Finset.sum_sub_distrib]

/-- The actual centered five-mode row deviation is jointly measurable in the
non-bias environment and full outer-bias vector. -/
theorem measurable_uncurry_sourceTrigonometricFiveNormalizedRowCenteredDeviation
    {n r : ℕ} (i j : Fin 5) :
    Measurable
      (fun p : ((Finset.univ \ initializationOuterBiasCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) × (Fin n → ℝ) ↦
        sourceTrigonometricFiveNormalizedRowCenteredDeviation p.1 p.2 i j) := by
  unfold sourceTrigonometricFiveNormalizedRowCenteredDeviation
  exact (measurable_uncurry_sourceTrigonometricFiveNormalizedRowSum i j).sub
    ((measurable_sourceTrigonometricFiveNormalizedRowFiberMean i j).comp measurable_fst)

/-- Each upper centered-deviation event is measurable on the joint
environment--phase space. -/
theorem measurableSet_sourceTrigonometricFiveNormalizedRowCenteredDeviation_ge
    {n r : ℕ} (i j : Fin 5) (ε : ℝ) :
    MeasurableSet
      {p : ((Finset.univ \ initializationOuterBiasCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) × (Fin n → ℝ) |
        ε ≤ sourceTrigonometricFiveNormalizedRowCenteredDeviation p.1 p.2 i j} :=
  measurableSet_le measurable_const
    (measurable_uncurry_sourceTrigonometricFiveNormalizedRowCenteredDeviation i j)

/-- The fixed-fiber upper Hoeffding bound is available directly for the
named centered row statistic. -/
theorem measureReal_sourceTrigonometricFiveNormalizedRowCenteredDeviation_ge_le
    {n r : ℕ} (hn : n ≠ 0)
    (e : (Finset.univ \ initializationOuterBiasCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (i j : Fin 5) {ε : ℝ} (hε : 0 ≤ ε) :
    (outerBiasFiberPhaseMeasure n).real
      {b | ε ≤ sourceTrigonometricFiveNormalizedRowCenteredDeviation e b i j} ≤
      Real.exp (-ε ^ 2 /
        (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1)) := by
  simpa only [outerBiasFiberPhaseMeasure,
    sourceTrigonometricFiveNormalizedRowCenteredDeviation_eq_sum_centered hn e] using
    measureReal_sum_sourceTrigonometricFiveNormalizedRowProduct_ge_le hn e i j hε

/-- The fixed-fiber lower Hoeffding bound is available directly for the
named centered row statistic. -/
theorem measureReal_sourceTrigonometricFiveNormalizedRowCenteredDeviation_le_neg_le
    {n r : ℕ} (hn : n ≠ 0)
    (e : (Finset.univ \ initializationOuterBiasCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (i j : Fin 5) {ε : ℝ} (hε : 0 ≤ ε) :
    (outerBiasFiberPhaseMeasure n).real
      {b | sourceTrigonometricFiveNormalizedRowCenteredDeviation e b i j ≤ -ε} ≤
      Real.exp (-ε ^ 2 /
        (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1)) := by
  simpa only [outerBiasFiberPhaseMeasure,
    sourceTrigonometricFiveNormalizedRowCenteredDeviation_eq_sum_centered hn e] using
    measureReal_sum_sourceTrigonometricFiveNormalizedRowProduct_le_neg_le hn e i j hε

end

end MMNNTrain
