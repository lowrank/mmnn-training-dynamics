import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberHiddenChordConditionalLaw
import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberFiveCoefficient

/-!
Source-test coordinates of one outer row on a fixed common-environment fiber.

This exposes the source integral inside a five-mode row coefficient.  The
subsequent covariance calculation still needs a bounded Fubini interchange.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The unnormalized source-test coordinate of a single complete outer row
on a fixed common-environment fiber. -/
def outerFeatureMatrixFiberRowTestCoefficient {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (k : Fin n) (p : ℝ × (Fin r → ℝ)) (test : ℝ → ℝ) : ℝ :=
  ∫ x, Real.sin (p.1 + outerFeatureMatrixRowPhaseOffset e k p.2 x) * test x
    ∂normalizedIntervalMeasure

/-- A trigonometric five-mode row coefficient is the normalized source-test
coordinate of its literal fixed-fiber sine feature. -/
theorem outerFeatureMatrixFiberTrigonometricFiveCoefficient_eq_scaled_testCoefficient
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (j : Fin 5) (k : Fin n) (p : ℝ × (Fin r → ℝ)) :
    outerFeatureMatrixFiberTrigonometricFiveCoefficient e j k p =
      (Real.sqrt (n : ℝ))⁻¹ *
        outerFeatureMatrixFiberRowTestCoefficient e k p (trigonometricFiveTest j) := by
  unfold outerFeatureMatrixFiberTrigonometricFiveCoefficient
    sourceTrigonometricFiveAnalysisCoefficient
    outerFeatureMatrixFiberRowTestCoefficient
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  unfold sourceInitialAmplitudeCoordinateFunction
  rw [initialOuterFeatureFromEnvironment_nonAmplitudeEnvironmentTuple,
    outerFeature_outerFeatureMatrixReassembly]
  simp only [outerFeatureMatrixConstantRows]
  ring

/-- A bounded Fubini interchange turns the covariance of two fixed-fiber
source-test coordinates into the source double integral of their row kernel.
The explicit integrability premise is discharged below for the five fixed
trigonometric tests. -/
theorem outerFeatureMatrixFiberRowTestCoefficient_mul_eq_gaussian_chord_integral
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (k : Fin n) (testLeft testRight : ℝ → ℝ)
    (hintegrable : Integrable
      (fun q : (ℝ × (Fin r → ℝ)) × (ℝ × ℝ) ↦
        (Real.sin (q.1.1 + outerFeatureMatrixRowPhaseOffset e k q.1.2 q.2.1) *
          testLeft q.2.1) *
          (Real.sin (q.1.1 + outerFeatureMatrixRowPhaseOffset e k q.1.2 q.2.2) *
            testRight q.2.2))
      (((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k)).prod
        (normalizedIntervalMeasure.prod normalizedIntervalMeasure))) :
    (∫ p, outerFeatureMatrixFiberRowTestCoefficient e k p testLeft *
      outerFeatureMatrixFiberRowTestCoefficient e k p testRight
      ∂((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k))) =
      ∫ x, ∫ y, Real.exp (-((outerWeightVariance r : ℝ) * ∑ i,
        (outerFeatureMatrixFiberHiddenCoordinateChord e x y i) ^ 2 / 2)) / 2 *
          testLeft x * testRight y ∂normalizedIntervalMeasure
        ∂normalizedIntervalMeasure := by
  let ν : Measure (ℝ × (Fin r → ℝ)) :=
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
      (initializationOuterFeatureRowPair n r k)
  let T : (ℝ × (Fin r → ℝ)) × (ℝ × ℝ) → ℝ := fun q ↦
    (Real.sin (q.1.1 + outerFeatureMatrixRowPhaseOffset e k q.1.2 q.2.1) *
      testLeft q.2.1) *
      (Real.sin (q.1.1 + outerFeatureMatrixRowPhaseOffset e k q.1.2 q.2.2) *
        testRight q.2.2)
  let _ : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
    rw [normalizedIntervalMeasure_univ]
    norm_num⟩
  let _ : IsProbabilityMeasure ν := by
    dsimp [ν]
    exact Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  have hT : Integrable T (ν.prod (normalizedIntervalMeasure.prod normalizedIntervalMeasure)) := by
    simpa only [ν, T] using hintegrable
  have hoffset (t : ℝ) : Measurable (fun w : Fin r → ℝ ↦
      outerFeatureMatrixRowPhaseOffset e k w t) := by
    change Measurable (fun w : Fin r → ℝ ↦
      ∑ i, w i * outerFeatureMatrixFiberHiddenCoordinate e i t)
    apply Finset.measurable_sum
    intro i _
    exact (measurable_pi_apply i).mul measurable_const
  have hsineIntegrable (x y : ℝ) : Integrable (fun p : ℝ × (Fin r → ℝ) ↦
      Real.sin (p.1 + outerFeatureMatrixRowPhaseOffset e k p.2 x) *
        Real.sin (p.1 + outerFeatureMatrixRowPhaseOffset e k p.2 y)) ν := by
    have hmeas : Measurable (fun p : ℝ × (Fin r → ℝ) ↦
        Real.sin (p.1 + outerFeatureMatrixRowPhaseOffset e k p.2 x) *
          Real.sin (p.1 + outerFeatureMatrixRowPhaseOffset e k p.2 y)) := by
      exact ((measurable_fst.add ((hoffset x).comp measurable_snd)).sin).mul
        ((measurable_fst.add ((hoffset y).comp measurable_snd)).sin)
    apply Integrable.of_bound hmeas.aestronglyMeasurable 1
    filter_upwards with p
    rw [Real.norm_eq_abs, abs_mul]
    calc
      |Real.sin (p.1 + outerFeatureMatrixRowPhaseOffset e k p.2 x)| *
          |Real.sin (p.1 + outerFeatureMatrixRowPhaseOffset e k p.2 y)| ≤ 1 * 1 :=
        mul_le_mul (Real.abs_sin_le_one _) (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one
      _ = 1 := by norm_num
  change (∫ p, outerFeatureMatrixFiberRowTestCoefficient e k p testLeft *
      outerFeatureMatrixFiberRowTestCoefficient e k p testRight ∂ν) = _
  calc
    (∫ p, outerFeatureMatrixFiberRowTestCoefficient e k p testLeft *
        outerFeatureMatrixFiberRowTestCoefficient e k p testRight ∂ν) =
        ∫ p, ∫ q, T (p, q) ∂normalizedIntervalMeasure.prod normalizedIntervalMeasure ∂ν := by
          apply integral_congr_ae
          filter_upwards with p
          unfold outerFeatureMatrixFiberRowTestCoefficient
          rw [← integral_prod_mul]
    _ = ∫ q, ∫ p, T (p, q) ∂ν ∂normalizedIntervalMeasure.prod normalizedIntervalMeasure :=
      integral_integral_swap hT
    _ = ∫ x, ∫ y, ∫ p, T (p, (x, y)) ∂ν ∂normalizedIntervalMeasure
        ∂normalizedIntervalMeasure :=
      integral_prod (fun q ↦ ∫ p, T (p, q) ∂ν) hT.integral_prod_right
    _ = ∫ x, ∫ y, Real.exp (-((outerWeightVariance r : ℝ) * ∑ i,
        (outerFeatureMatrixFiberHiddenCoordinateChord e x y i) ^ 2 / 2)) / 2 *
          testLeft x * testRight y ∂normalizedIntervalMeasure
        ∂normalizedIntervalMeasure := by
          apply integral_congr_ae
          filter_upwards with x
          apply integral_congr_ae
          filter_upwards with y
          rw [show (fun p : ℝ × (Fin r → ℝ) ↦ T (p, (x, y))) =
              (fun p ↦ Real.sin (p.1 + outerFeatureMatrixRowPhaseOffset e k p.2 x) *
                Real.sin (p.1 + outerFeatureMatrixRowPhaseOffset e k p.2 y) *
                  (testLeft x * testRight y)) by
                funext p
                dsimp [T]
                ring]
          rw [integral_mul_const]
          rw [outerFeatureMatrixFiberRow_sine_covariance_eq_gaussian_chord]
          ring

/-- The five fixed source tests have a uniform elementary pointwise bound. -/
theorem abs_trigonometricFiveTest_le_two (j : Fin 5) (x : ℝ) :
    |trigonometricFiveTest j x| ≤ 2 := by
  have hsqrt : Real.sqrt 2 ≤ 2 := by
    nlinarith [Real.sqrt_nonneg (2 : ℝ), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  fin_cases j
  · change |(1 : ℝ)| ≤ 2
    norm_num
  · change |Real.sqrt 2 * Real.cos (Real.pi * x)| ≤ 2
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc
      Real.sqrt 2 * |Real.cos (Real.pi * x)| ≤ Real.sqrt 2 * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.sqrt_nonneg _)
      _ = Real.sqrt 2 := by ring
      _ ≤ 2 := hsqrt
  · change |Real.sqrt 2 * Real.sin (Real.pi * x)| ≤ 2
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc
      Real.sqrt 2 * |Real.sin (Real.pi * x)| ≤ Real.sqrt 2 * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (Real.sqrt_nonneg _)
      _ = Real.sqrt 2 := by ring
      _ ≤ 2 := hsqrt
  · change |Real.sqrt 2 * Real.cos (Real.pi * 2 * x)| ≤ 2
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc
      Real.sqrt 2 * |Real.cos (Real.pi * 2 * x)| ≤ Real.sqrt 2 * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.sqrt_nonneg _)
      _ = Real.sqrt 2 := by ring
      _ ≤ 2 := hsqrt
  · change |Real.sqrt 2 * Real.sin (Real.pi * 2 * x)| ≤ 2
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc
      Real.sqrt 2 * |Real.sin (Real.pi * 2 * x)| ≤ Real.sqrt 2 * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (Real.sqrt_nonneg _)
      _ = Real.sqrt 2 := by ring
      _ ≤ 2 := hsqrt

/-- The three-variable integrand required for the row/source Fubini identity
is integrable for the concrete five trigonometric tests. -/
theorem integrable_outerFeatureMatrixFiberRowTrigonometricFivePair
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (i j : Fin 5) (k : Fin n) :
    Integrable
      (fun q : (ℝ × (Fin r → ℝ)) × (ℝ × ℝ) ↦
        (Real.sin (q.1.1 + outerFeatureMatrixRowPhaseOffset e k q.1.2 q.2.1) *
          trigonometricFiveTest i q.2.1) *
          (Real.sin (q.1.1 + outerFeatureMatrixRowPhaseOffset e k q.1.2 q.2.2) *
            trigonometricFiveTest j q.2.2))
      (((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k)).prod
        (normalizedIntervalMeasure.prod normalizedIntervalMeasure)) := by
  let ν : Measure (ℝ × (Fin r → ℝ)) :=
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
      (initializationOuterFeatureRowPair n r k)
  let _ : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
    rw [normalizedIntervalMeasure_univ]
    norm_num⟩
  let _ : IsProbabilityMeasure ν := by
    dsimp [ν]
    exact Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  change Integrable _ (ν.prod (normalizedIntervalMeasure.prod normalizedIntervalMeasure))
  have hphase {source : (ℝ × (Fin r → ℝ)) × (ℝ × ℝ) → ℝ}
      (hsource : Measurable source) :
      Measurable (fun q ↦ q.1.1 + outerFeatureMatrixRowPhaseOffset e k q.1.2 (source q)) := by
    apply Measurable.add measurable_fst.fst
    unfold outerFeatureMatrixRowPhaseOffset
    apply Finset.measurable_sum
    intro a _
    apply ((measurable_pi_apply a).comp measurable_fst.snd).mul
    apply Measurable.add measurable_const
    apply Finset.measurable_sum
    intro b _
    exact measurable_const.mul ((measurable_const.mul hsource).add measurable_const).sin
  have hleftPhase := hphase (measurable_fst.comp measurable_snd)
  have hrightPhase := hphase (measurable_snd.comp measurable_snd)
  have hmeas : Measurable (fun q : (ℝ × (Fin r → ℝ)) × (ℝ × ℝ) ↦
      (Real.sin (q.1.1 + outerFeatureMatrixRowPhaseOffset e k q.1.2 q.2.1) *
        trigonometricFiveTest i q.2.1) *
        (Real.sin (q.1.1 + outerFeatureMatrixRowPhaseOffset e k q.1.2 q.2.2) *
          trigonometricFiveTest j q.2.2)) := by
    exact (hleftPhase.sin.mul
      ((continuous_trigonometricFiveTest i).measurable.comp
        (measurable_fst.comp measurable_snd))).mul
      (hrightPhase.sin.mul
        ((continuous_trigonometricFiveTest j).measurable.comp
          (measurable_snd.comp measurable_snd)))
  apply Integrable.of_bound hmeas.aestronglyMeasurable 4
  filter_upwards with q
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
  have hleft : |Real.sin (q.1.1 + outerFeatureMatrixRowPhaseOffset e k q.1.2 q.2.1)| *
      |trigonometricFiveTest i q.2.1| ≤ 2 := by
    calc
      |Real.sin (q.1.1 + outerFeatureMatrixRowPhaseOffset e k q.1.2 q.2.1)| *
          |trigonometricFiveTest i q.2.1| ≤ 1 * 2 :=
        mul_le_mul (Real.abs_sin_le_one _) (abs_trigonometricFiveTest_le_two i q.2.1)
          (abs_nonneg _) zero_le_one
      _ = 2 := by norm_num
  have hright : |Real.sin (q.1.1 + outerFeatureMatrixRowPhaseOffset e k q.1.2 q.2.2)| *
      |trigonometricFiveTest j q.2.2| ≤ 2 := by
    calc
      |Real.sin (q.1.1 + outerFeatureMatrixRowPhaseOffset e k q.1.2 q.2.2)| *
          |trigonometricFiveTest j q.2.2| ≤ 1 * 2 :=
        mul_le_mul (Real.abs_sin_le_one _) (abs_trigonometricFiveTest_le_two j q.2.2)
          (abs_nonneg _) zero_le_one
      _ = 2 := by norm_num
  calc
    |Real.sin (q.1.1 + outerFeatureMatrixRowPhaseOffset e k q.1.2 q.2.1)| *
        |trigonometricFiveTest i q.2.1| *
        (|Real.sin (q.1.1 + outerFeatureMatrixRowPhaseOffset e k q.1.2 q.2.2)| *
          |trigonometricFiveTest j q.2.2|) ≤ 2 * 2 :=
      mul_le_mul hleft hright (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)
    _ = 4 := by norm_num

/-- The expectation of one width-normalized five-mode Gram summand is the
fixed-fiber Gaussian source kernel. -/
theorem outerFeatureMatrixFiberTrigonometricFiveNormalizedRowProduct_integral_eq_gaussian_chord
    {n r : ℕ} (hn : n ≠ 0)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (i j : Fin 5) (k : Fin n) :
    (∫ p, outerFeatureMatrixFiberTrigonometricFiveNormalizedRowProduct e i j k p
      ∂((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k))) =
      ∫ x, ∫ y, Real.exp (-((outerWeightVariance r : ℝ) * ∑ a,
        (outerFeatureMatrixFiberHiddenCoordinateChord e x y a) ^ 2 / 2)) / 2 *
          trigonometricFiveTest i x * trigonometricFiveTest j y
          ∂normalizedIntervalMeasure
        ∂normalizedIntervalMeasure := by
  have hnormalization : (n : ℝ) * (Real.sqrt (n : ℝ))⁻¹ ^ 2 = 1 := by
    rw [← abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    exact sourceNormalization_sq_eq_one n hn
  unfold outerFeatureMatrixFiberTrigonometricFiveNormalizedRowProduct
  calc
    (∫ p, (n : ℝ) * outerFeatureMatrixFiberTrigonometricFiveCoefficient e i k p *
        outerFeatureMatrixFiberTrigonometricFiveCoefficient e j k p
        ∂((initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).map
            (initializationOuterFeatureRowPair n r k))) =
        ∫ p, (n : ℝ) * ((Real.sqrt (n : ℝ))⁻¹ *
          outerFeatureMatrixFiberRowTestCoefficient e k p (trigonometricFiveTest i)) *
          ((Real.sqrt (n : ℝ))⁻¹ *
            outerFeatureMatrixFiberRowTestCoefficient e k p (trigonometricFiveTest j))
          ∂((initializationProbabilitySpace n r :
            Measure (InitializationCoordinate n r → ℝ)).map
              (initializationOuterFeatureRowPair n r k)) := by
          apply integral_congr_ae
          filter_upwards with p
          rw [outerFeatureMatrixFiberTrigonometricFiveCoefficient_eq_scaled_testCoefficient e i k p,
            outerFeatureMatrixFiberTrigonometricFiveCoefficient_eq_scaled_testCoefficient e j k p]
    _ = ((n : ℝ) * (Real.sqrt (n : ℝ))⁻¹ ^ 2) *
          ∫ p, outerFeatureMatrixFiberRowTestCoefficient e k p (trigonometricFiveTest i) *
            outerFeatureMatrixFiberRowTestCoefficient e k p (trigonometricFiveTest j)
            ∂((initializationProbabilitySpace n r :
              Measure (InitializationCoordinate n r → ℝ)).map
                (initializationOuterFeatureRowPair n r k)) := by
          rw [← integral_const_mul]
          apply integral_congr_ae
          filter_upwards with p
          ring
    _ = ∫ x, ∫ y, Real.exp (-((outerWeightVariance r : ℝ) * ∑ a,
          (outerFeatureMatrixFiberHiddenCoordinateChord e x y a) ^ 2 / 2)) / 2 *
            trigonometricFiveTest i x * trigonometricFiveTest j y
            ∂normalizedIntervalMeasure
          ∂normalizedIntervalMeasure := by
            rw [hnormalization, one_mul]
            exact outerFeatureMatrixFiberRowTestCoefficient_mul_eq_gaussian_chord_integral
              e k _ _ (integrable_outerFeatureMatrixFiberRowTrigonometricFivePair e i j k)

end

end MMNNTrain
