import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberFiveMeanSourceKernel
import MMNNTrain.Model.Target.NormalizedIntegralBounds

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

/-- A measurable source kernel with a uniform absolute bound has an integrable
weighted five-mode source integrand. -/
theorem integrable_trigonometricFiveWeightedKernel_of_bound
    (i j : Fin 5) (K : ℝ → ℝ → ℝ)
    (hmeas : Measurable (fun p : ℝ × ℝ ↦ K p.1 p.2))
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x y, |K x y| ≤ C) :
    Integrable (fun p : ℝ × ℝ ↦ K p.1 p.2 *
      trigonometricFiveTest i p.1 * trigonometricFiveTest j p.2)
      (normalizedIntervalMeasure.prod normalizedIntervalMeasure) := by
  let _ : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
    rw [normalizedIntervalMeasure_univ]
    norm_num⟩
  have hintegrand : Measurable (fun p : ℝ × ℝ ↦ K p.1 p.2 *
      trigonometricFiveTest i p.1 * trigonometricFiveTest j p.2) :=
    (hmeas.mul ((continuous_trigonometricFiveTest i).measurable.comp measurable_fst)).mul
      ((continuous_trigonometricFiveTest j).measurable.comp measurable_snd)
  refine Integrable.of_bound hintegrand.aestronglyMeasurable (4 * C) ?_
  filter_upwards with p
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  calc
    |K p.1 p.2| * |trigonometricFiveTest i p.1| *
        |trigonometricFiveTest j p.2| ≤ C * 2 * 2 := by
      gcongr
      · exact hbound p.1 p.2
      · exact abs_trigonometricFiveTest_le_two i p.1
      · exact abs_trigonometricFiveTest_le_two j p.2
    _ = 4 * C := by ring

/-- The actual bounded Gaussian hidden-chord kernel has an integrable weighted
five-mode source integrand. -/
theorem integrable_outerFeatureMatrixFiberGaussianChordKernel_weighted
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (i j : Fin 5) :
    Integrable (fun p : ℝ × ℝ ↦
      outerFeatureMatrixFiberGaussianChordKernel e p.1 p.2 *
        trigonometricFiveTest i p.1 * trigonometricFiveTest j p.2)
      (normalizedIntervalMeasure.prod normalizedIntervalMeasure) := by
  apply integrable_trigonometricFiveWeightedKernel_of_bound i j
    (C := (1 / 2 : ℝ))
    (outerFeatureMatrixFiberGaussianChordKernel e)
  · exact measurable_outerFeatureMatrixFiberGaussianChordKernel_source e
  · norm_num
  · intro x y
    rw [abs_of_nonneg (outerFeatureMatrixFiberGaussianChordKernel_nonneg e x y)]
    exact outerFeatureMatrixFiberGaussianChordKernel_le_half e x y

/-- Product-measure form of the fixed-fiber Gaussian hidden-chord identity. -/
theorem
    outerFeatureMatrixFiberFiveMean_eq_gaussianChordKernel_integral_prod
    {n r : ℕ} (hn : n ≠ 0)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (i j : Fin 5) :
    outerFeatureMatrixFiberTrigonometricFiveNormalizedRowMean e i j =
      (n : ℝ) * ∫ p : ℝ × ℝ,
        outerFeatureMatrixFiberGaussianChordKernel e p.1 p.2 *
          trigonometricFiveTest i p.1 * trigonometricFiveTest j p.2
        ∂(normalizedIntervalMeasure.prod normalizedIntervalMeasure) := by
  let _ : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
    rw [normalizedIntervalMeasure_univ]
    norm_num⟩
  rw [outerFeatureMatrixFiberTrigonometricFiveNormalizedRowMean_eq_gaussianChordKernel_integral
    hn e i j]
  congr 1
  exact (integral_prod _
    (integrable_outerFeatureMatrixFiberGaussianChordKernel_weighted e i j)).symm

/-- A source-square kernel error transfers directly to one fixed-fiber
five-mode mean entry.  Only `[-1,1]^2` is needed because the normalized source
measure is supported there. -/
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
    (happrox : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      |outerFeatureMatrixFiberGaussianChordKernel e x y - K x y| ≤ epsilon) :
    |outerFeatureMatrixFiberTrigonometricFiveNormalizedRowMean e i j -
      (n : ℝ) * ∫ x, ∫ y, K x y * trigonometricFiveTest i x * trigonometricFiveTest j y
        ∂normalizedIntervalMeasure ∂normalizedIntervalMeasure| ≤
      (n : ℝ) * 4 * epsilon := by
  let _ : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
    rw [normalizedIntervalMeasure_univ]
    norm_num⟩
  have hIcc : ∀ᵐ x ∂normalizedIntervalMeasure, x ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [normalizedIntervalMeasure]
    exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) (1 / 2 : ENNReal)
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
    rw [← Real.norm_eq_abs]
    calc
      ‖∫ x, ∫ y,
          (outerFeatureMatrixFiberGaussianChordKernel e x y - K x y) *
            trigonometricFiveTest i x * trigonometricFiveTest j y
          ∂normalizedIntervalMeasure ∂normalizedIntervalMeasure‖ ≤
          ∫ _x, 4 * epsilon ∂normalizedIntervalMeasure := by
            apply norm_integral_le_of_norm_le
              (integrable_const_normalizedIntervalMeasure (4 * epsilon))
            filter_upwards [hIcc] with x hx
            calc
              ‖∫ y,
                  (outerFeatureMatrixFiberGaussianChordKernel e x y - K x y) *
                    trigonometricFiveTest i x * trigonometricFiveTest j y
                  ∂normalizedIntervalMeasure‖ ≤
                  ∫ _y, 4 * epsilon ∂normalizedIntervalMeasure := by
                    apply norm_integral_le_of_norm_le
                      (integrable_const_normalizedIntervalMeasure (4 * epsilon))
                    filter_upwards [hIcc] with y hy
                    rw [Real.norm_eq_abs, abs_mul, abs_mul]
                    calc
                      |outerFeatureMatrixFiberGaussianChordKernel e x y - K x y| *
                          |trigonometricFiveTest i x| * |trigonometricFiveTest j y| ≤
                          epsilon * 2 * 2 := by
                        gcongr
                        · exact happrox x hx y hy
                        · exact abs_trigonometricFiveTest_le_two i x
                        · exact abs_trigonometricFiveTest_le_two j y
                      _ = 4 * epsilon := by ring
              _ = 4 * epsilon := by
                rw [integral_const]
                rw [show normalizedIntervalMeasure.real Set.univ = 1 by
                  rw [Measure.real, normalizedIntervalMeasure_univ]
                  norm_num]
                ring
      _ = 4 * epsilon := by
        rw [integral_const]
        rw [show normalizedIntervalMeasure.real Set.univ = 1 by
          rw [Measure.real, normalizedIntervalMeasure_univ]
          norm_num]
        ring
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

/-- The kernel-stability bound with the actual Gaussian-kernel integrability
premise discharged once and for all. -/
theorem
    abs_outerFeatureMatrixFiberFiveMean_sub_kernelIntegral_le_of_integrable
    {n r : ℕ} (hn : n ≠ 0)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (i j : Fin 5) (K : ℝ → ℝ → ℝ)
    (hK : Integrable (fun p : ℝ × ℝ ↦ K p.1 p.2 *
      trigonometricFiveTest i p.1 * trigonometricFiveTest j p.2)
      (normalizedIntervalMeasure.prod normalizedIntervalMeasure))
    {epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    (happrox : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      |outerFeatureMatrixFiberGaussianChordKernel e x y - K x y| ≤ epsilon) :
    |outerFeatureMatrixFiberTrigonometricFiveNormalizedRowMean e i j -
      (n : ℝ) * ∫ x, ∫ y, K x y * trigonometricFiveTest i x * trigonometricFiveTest j y
        ∂normalizedIntervalMeasure ∂normalizedIntervalMeasure| ≤
      (n : ℝ) * 4 * epsilon := by
  exact abs_outerFeatureMatrixFiberTrigonometricFiveNormalizedRowMean_sub_kernelIntegral_le
    hn e i j K (integrable_outerFeatureMatrixFiberGaussianChordKernel_weighted e i j) hK
    hepsilon happrox

end

end MMNNTrain
