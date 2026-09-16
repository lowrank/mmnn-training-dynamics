import MMNNTrain.InitializationOuterFeatureMatrixFiberFiveMeanSourceKernel
import MMNNTrain.NormalizedIntegralBounds

/-!
The bounded Gaussian hidden-chord kernel governing fixed-fiber five-mode means.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The common-environment Gaussian kernel left after averaging one complete
outer row. -/
def outerFeatureMatrixFiberGaussianChordKernel {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (x y : ℝ) : ℝ :=
  Real.exp (-((outerWeightVariance r : ℝ) * ∑ a,
    (outerFeatureMatrixFiberHiddenCoordinateChord e x y a) ^ 2 / 2)) / 2

/-- For a fixed common environment, the Gaussian hidden-chord kernel is
measurable in its two source variables. -/
theorem measurable_outerFeatureMatrixFiberGaussianChordKernel_source
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) :
    Measurable (fun p : ℝ × ℝ ↦
      outerFeatureMatrixFiberGaussianChordKernel e p.1 p.2) := by
  unfold outerFeatureMatrixFiberGaussianChordKernel
    outerFeatureMatrixFiberHiddenCoordinateChord
    outerFeatureMatrixFiberHiddenCoordinate
  fun_prop

/-- The Gaussian hidden-chord kernel is nonnegative. -/
theorem outerFeatureMatrixFiberGaussianChordKernel_nonneg
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (x y : ℝ) :
    0 ≤ outerFeatureMatrixFiberGaussianChordKernel e x y := by
  unfold outerFeatureMatrixFiberGaussianChordKernel
  positivity

/-- The Gaussian hidden-chord kernel is bounded above by one half. -/
theorem outerFeatureMatrixFiberGaussianChordKernel_le_half
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (x y : ℝ) :
    outerFeatureMatrixFiberGaussianChordKernel e x y ≤ 1 / 2 := by
  unfold outerFeatureMatrixFiberGaussianChordKernel
  apply div_le_div_of_nonneg_right
  · rw [Real.exp_le_one_iff]
    apply neg_nonpos.mpr
    positivity
  · norm_num

/-- The complete fixed-fiber five-mode mean is width times the double source
integral of the bounded common-environment Gaussian hidden-chord kernel. -/
theorem outerFeatureMatrixFiberTrigonometricFiveNormalizedRowMean_eq_gaussianChordKernel_integral
    {n r : ℕ} (hn : n ≠ 0)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (i j : Fin 5) :
    outerFeatureMatrixFiberTrigonometricFiveNormalizedRowMean e i j =
      (n : ℝ) * ∫ x, ∫ y,
        outerFeatureMatrixFiberGaussianChordKernel e x y *
          trigonometricFiveTest i x * trigonometricFiveTest j y
        ∂normalizedIntervalMeasure
      ∂normalizedIntervalMeasure := by
  simpa only [outerFeatureMatrixFiberGaussianChordKernel] using
    outerFeatureMatrixFiberTrigonometricFiveNormalizedRowMean_eq_gaussian_chord_integral
      hn e i j

/-- A uniform source-kernel error transfers directly to one fixed-fiber
five-mode mean entry.  This is the deterministic final step needed after a
future finite-source approximation supplies the displayed kernel error. -/
theorem abs_outerFeatureMatrixFiberTrigonometricFiveNormalizedRowMean_sub_kernelIntegral_le
    {n r : ℕ} (hn : n ≠ 0)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (i j : Fin 5) (K : ℝ → ℝ → ℝ)
    (hkernel : Integrable (fun p : ℝ × ℝ ↦
      outerFeatureMatrixFiberGaussianChordKernel e p.1 p.2 *
        trigonometricFiveTest i p.1 * trigonometricFiveTest j p.2)
      (normalizedIntervalMeasure.prod normalizedIntervalMeasure))
    (hK : Integrable (fun p : ℝ × ℝ ↦ K p.1 p.2 *
      trigonometricFiveTest i p.1 * trigonometricFiveTest j p.2)
      (normalizedIntervalMeasure.prod normalizedIntervalMeasure))
    {epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    (happrox : ∀ x y, |outerFeatureMatrixFiberGaussianChordKernel e x y - K x y| ≤ epsilon) :
    |outerFeatureMatrixFiberTrigonometricFiveNormalizedRowMean e i j -
      (n : ℝ) * ∫ x, ∫ y, K x y * trigonometricFiveTest i x * trigonometricFiveTest j y
        ∂normalizedIntervalMeasure ∂normalizedIntervalMeasure| ≤
      (n : ℝ) * 4 * epsilon := by
  let _ : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
    rw [normalizedIntervalMeasure_univ]
    norm_num⟩
  have hdouble :
      (∫ x, ∫ y,
        outerFeatureMatrixFiberGaussianChordKernel e x y *
          trigonometricFiveTest i x * trigonometricFiveTest j y
        ∂normalizedIntervalMeasure ∂normalizedIntervalMeasure) -
        ∫ x, ∫ y, K x y * trigonometricFiveTest i x * trigonometricFiveTest j y
          ∂normalizedIntervalMeasure ∂normalizedIntervalMeasure =
      ∫ x, ∫ y,
        (outerFeatureMatrixFiberGaussianChordKernel e x y - K x y) *
          trigonometricFiveTest i x * trigonometricFiveTest j y
        ∂normalizedIntervalMeasure ∂normalizedIntervalMeasure := by
    rw [← integral_integral_sub hkernel hK]
    apply integral_congr_ae
    filter_upwards with x
    apply integral_congr_ae
    filter_upwards with y
    ring
  have herror :
      |∫ x, ∫ y,
        (outerFeatureMatrixFiberGaussianChordKernel e x y - K x y) *
          trigonometricFiveTest i x * trigonometricFiveTest j y
        ∂normalizedIntervalMeasure ∂normalizedIntervalMeasure| ≤ 4 * epsilon := by
    apply abs_integral_normalizedIntervalMeasure_le_of_abs_le
    intro x
    apply abs_integral_normalizedIntervalMeasure_le_of_abs_le
    intro y
    rw [abs_mul, abs_mul]
    calc
      |outerFeatureMatrixFiberGaussianChordKernel e x y - K x y| *
          |trigonometricFiveTest i x| * |trigonometricFiveTest j y| ≤
          epsilon * 2 * 2 := by
        gcongr
        · exact happrox x y
        · exact abs_trigonometricFiveTest_le_two i x
        · exact abs_trigonometricFiveTest_le_two j y
      _ = 4 * epsilon := by ring
  rw [outerFeatureMatrixFiberTrigonometricFiveNormalizedRowMean_eq_gaussianChordKernel_integral
    hn e i j]
  rw [← mul_sub]
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
  calc
    (n : ℝ) *
        |(∫ x, ∫ y,
          outerFeatureMatrixFiberGaussianChordKernel e x y *
            trigonometricFiveTest i x * trigonometricFiveTest j y
          ∂normalizedIntervalMeasure ∂normalizedIntervalMeasure) -
          ∫ x, ∫ y, K x y * trigonometricFiveTest i x * trigonometricFiveTest j y
            ∂normalizedIntervalMeasure ∂normalizedIntervalMeasure| =
        (n : ℝ) *
          |∫ x, ∫ y,
            (outerFeatureMatrixFiberGaussianChordKernel e x y - K x y) *
              trigonometricFiveTest i x * trigonometricFiveTest j y
            ∂normalizedIntervalMeasure ∂normalizedIntervalMeasure| := by rw [hdouble]
    _ ≤ (n : ℝ) * (4 * epsilon) :=
      mul_le_mul_of_nonneg_left herror (Nat.cast_nonneg n)
    _ = (n : ℝ) * 4 * epsilon := by ring

end

end MMNNTrain
