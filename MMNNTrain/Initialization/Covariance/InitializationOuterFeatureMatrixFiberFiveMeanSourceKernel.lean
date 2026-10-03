import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberRowSourceCoefficient
import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberFiveCentered

/-!
The exact source-kernel formula for the complete fixed-fiber five-mode mean.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The complete fixed-fiber five-mode mean is width times the double source
integral of the common-environment Gaussian hidden-chord kernel. -/
theorem outerFeatureMatrixFiberTrigonometricFiveNormalizedRowMean_eq_gaussian_chord_integral
    {n r : ℕ} (hn : n ≠ 0)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (i j : Fin 5) :
    outerFeatureMatrixFiberTrigonometricFiveNormalizedRowMean e i j =
      (n : ℝ) * ∫ x, ∫ y, Real.exp (-((outerWeightVariance r : ℝ) * ∑ a,
        (outerFeatureMatrixFiberHiddenCoordinateChord e x y a) ^ 2 / 2)) / 2 *
          trigonometricFiveTest i x * trigonometricFiveTest j y
          ∂normalizedIntervalMeasure
        ∂normalizedIntervalMeasure := by
  let K : ℝ := ∫ x, ∫ y, Real.exp (-((outerWeightVariance r : ℝ) * ∑ a,
    (outerFeatureMatrixFiberHiddenCoordinateChord e x y a) ^ 2 / 2)) / 2 *
      trigonometricFiveTest i x * trigonometricFiveTest j y
      ∂normalizedIntervalMeasure
    ∂normalizedIntervalMeasure
  let μ : Fin n → Measure (ℝ × (Fin r → ℝ)) := fun k ↦
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
      (initializationOuterFeatureRowPair n r k)
  let _ : ∀ k, IsProbabilityMeasure (μ k) := fun k ↦ by
    dsimp [μ]
    exact Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let _ : IsFiniteMeasure (Measure.pi μ) := by infer_instance
  have hintegrable (k : Fin n) :
      Integrable (fun rows ↦
        outerFeatureMatrixFiberTrigonometricFiveNormalizedRowProduct e i j k (rows k))
        (Measure.pi μ) := by
    have hmeas := measurable_outerFeatureMatrixFiberTrigonometricFiveNormalizedRowProduct
      e i j k
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 ?_
    filter_upwards with rows
    rw [Real.norm_eq_abs]
    exact abs_outerFeatureMatrixFiberTrigonometricFiveNormalizedRowProduct_le_one
      hn e i j k (rows k)
  have hrow (k : Fin n) :
      (∫ rows, outerFeatureMatrixFiberTrigonometricFiveNormalizedRowProduct e i j k (rows k)
        ∂Measure.pi μ) = K := by
    have hmeas : Measurable
        (outerFeatureMatrixFiberTrigonometricFiveNormalizedRowProduct e i j k) :=
      (measurable_const.mul
        (measurable_outerFeatureMatrixFiberTrigonometricFiveCoefficient e i k)).mul
          (measurable_outerFeatureMatrixFiberTrigonometricFiveCoefficient e j k)
    calc
      (∫ rows, outerFeatureMatrixFiberTrigonometricFiveNormalizedRowProduct e i j k (rows k)
        ∂Measure.pi μ) =
          ∫ p, outerFeatureMatrixFiberTrigonometricFiveNormalizedRowProduct e i j k p ∂μ k :=
        integral_comp_eval (μ := μ) (i := k) hmeas.aestronglyMeasurable
      _ = K := by
        change (∫ p, outerFeatureMatrixFiberTrigonometricFiveNormalizedRowProduct e i j k p
          ∂((initializationProbabilitySpace n r :
            Measure (InitializationCoordinate n r → ℝ)).map
              (initializationOuterFeatureRowPair n r k))) = K
        exact
          outerFeatureMatrixFiberTrigonometricFiveNormalizedRowProduct_integral_eq_gaussian_chord
            hn e i j k
  change (∫ rows, ∑ k,
    outerFeatureMatrixFiberTrigonometricFiveNormalizedRowProduct e i j k (rows k)
      ∂Measure.pi μ) = (n : ℝ) * K
  rw [integral_finsetSum Finset.univ fun k _ ↦ hintegrable k]
  calc
    (∑ k, ∫ rows,
      outerFeatureMatrixFiberTrigonometricFiveNormalizedRowProduct e i j k (rows k)
        ∂Measure.pi μ) = ∑ _k : Fin n, K := by
          apply Finset.sum_congr rfl
          intro k _
          exact hrow k
    _ = (n : ℝ) * K := by simp

end

end MMNNTrain
