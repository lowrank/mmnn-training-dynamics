import MMNNTrain.Scaffold.Probability.Concentration.FiniteEmpiricalMeanHoeffding
import MMNNTrain.Initialization.Covariance.InitializationOuterBiasFiberCoefficientIndependence
import MMNNTrain.Initialization.Covariance.InitializationOuterBiasFiberFiveRowStatistic

/-!
Fixed-fiber Hoeffding tails for actual normalized five-mode Gram row sums.

The mean remains a fiber-dependent population quantity; this module proves no
uniform numerical lower margin and does not yet integrate a conditional kernel.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- A normalized five-mode row product is measurable as a function of the
full outer-bias vector on a fixed non-bias fiber. -/
theorem measurable_sourceTrigonometricFiveNormalizedRowProduct_outerBiasFiber
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterBiasCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (i j : Fin 5) (k : Fin n) :
    Measurable (fun b : Fin n → ℝ ↦
      sourceTrigonometricFiveNormalizedRowProduct e b i j k) := by
  simp_rw [sourceTrigonometricFiveNormalizedRowProduct,
    sourceTrigonometricFiveAnalysisCoefficient_outerBiasFiber_eq_rowCoefficient]
  have hcoefficient (m : Fin 5) :
      Measurable (fun b : Fin n → ℝ ↦
        outerBiasFiberTrigonometricFiveCoefficient e m k (b k)) :=
    (measurable_outerBiasFiberTrigonometricFiveCoefficient e m k).comp
      (measurable_pi_apply k)
  exact (measurable_const.mul (hcoefficient i)).mul (hcoefficient j)

/-- The normalized actual five-mode Gram summands are jointly independent on
each fixed outer-bias fiber. -/
theorem iIndepFun_sourceTrigonometricFiveNormalizedRowProduct_outerBiasFiber
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterBiasCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (i j : Fin 5) :
    iIndepFun (fun k b ↦ sourceTrigonometricFiveNormalizedRowProduct e b i j k)
      (Measure.pi fun _ : Fin n => fullPeriodUniformMeasure) := by
  refine ((iIndepFun_sourceTrigonometricFiveAnalysisCoefficient_mul_outerBiasFiber e i j).comp
    (fun _ x ↦ (n : ℝ) * x) (fun _ ↦ measurable_const.mul measurable_id)).congr ?_
  intro k
  filter_upwards with b
  unfold sourceTrigonometricFiveNormalizedRowProduct
  simp only [Function.comp_apply]
  ring

/-- On a fixed non-bias fiber, the upper deviation of an actual normalized
five-mode Gram row sum obeys the compiled finite Hoeffding bound. -/
theorem measureReal_sum_sourceTrigonometricFiveNormalizedRowProduct_ge_le
    {n r : ℕ} (hn : n ≠ 0)
    (e : (Finset.univ \ initializationOuterBiasCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (i j : Fin 5) {ε : ℝ} (hε : 0 ≤ ε) :
    let μ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n => fullPeriodUniformMeasure
    μ.real {b | ε ≤ ∑ k, (sourceTrigonometricFiveNormalizedRowProduct e b i j k -
      μ[fun b ↦ sourceTrigonometricFiveNormalizedRowProduct e b i j k])} ≤
      Real.exp (-ε ^ 2 /
        (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1)) := by
  dsimp only
  exact measureReal_sum_centered_ge_le_of_iIndepFun_mem_Icc
    (Measure.pi fun _ : Fin n => fullPeriodUniformMeasure)
    (fun k b ↦ sourceTrigonometricFiveNormalizedRowProduct e b i j k)
    (iIndepFun_sourceTrigonometricFiveNormalizedRowProduct_outerBiasFiber e i j)
    (fun k ↦
      (measurable_sourceTrigonometricFiveNormalizedRowProduct_outerBiasFiber e i j k).aemeasurable)
    (fun k ↦ Filter.Eventually.of_forall fun b ↦
      sourceTrigonometricFiveNormalizedRowProduct_mem_Icc_neg_one_one hn e b i j k)
    hε

/-- On a fixed non-bias fiber, the lower deviation of an actual normalized
five-mode Gram row sum obeys the same compiled Hoeffding bound. -/
theorem measureReal_sum_sourceTrigonometricFiveNormalizedRowProduct_le_neg_le
    {n r : ℕ} (hn : n ≠ 0)
    (e : (Finset.univ \ initializationOuterBiasCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (i j : Fin 5) {ε : ℝ} (hε : 0 ≤ ε) :
    let μ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n => fullPeriodUniformMeasure
    μ.real {b | (∑ k, (sourceTrigonometricFiveNormalizedRowProduct e b i j k -
      μ[fun b ↦ sourceTrigonometricFiveNormalizedRowProduct e b i j k])) ≤ -ε} ≤
      Real.exp (-ε ^ 2 /
        (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1)) := by
  dsimp only
  exact measureReal_sum_centered_le_neg_le_of_iIndepFun_mem_Icc
    (Measure.pi fun _ : Fin n => fullPeriodUniformMeasure)
    (fun k b ↦ sourceTrigonometricFiveNormalizedRowProduct e b i j k)
    (iIndepFun_sourceTrigonometricFiveNormalizedRowProduct_outerBiasFiber e i j)
    (fun k ↦
      (measurable_sourceTrigonometricFiveNormalizedRowProduct_outerBiasFiber e i j k).aemeasurable)
    (fun k ↦ Filter.Eventually.of_forall fun b ↦
      sourceTrigonometricFiveNormalizedRowProduct_mem_Icc_neg_one_one hn e b i j k)
    hε

end

end MMNNTrain
