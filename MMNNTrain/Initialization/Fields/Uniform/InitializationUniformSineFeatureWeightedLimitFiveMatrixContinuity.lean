import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureWeightedLimitFiveMatrix

/-!
Continuity of the limiting Gaussian-chord five-test matrix with respect to its
compact source section.  Since the parameter space is infinite dimensional,
the proof uses local dominated convergence rather than compact-parameter
integration.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

private theorem diagonalGaussianChordReferenceLimitKernel_nonneg_continuity (x y : ℝ) :
    0 ≤ diagonalGaussianChordReferenceLimitKernel x y := by
  unfold diagonalGaussianChordReferenceLimitKernel
  positivity

private theorem diagonalGaussianChordReferenceLimitKernel_le_half_continuity (x y : ℝ) :
    diagonalGaussianChordReferenceLimitKernel x y ≤ 1 / 2 := by
  unfold diagonalGaussianChordReferenceLimitKernel
  apply (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)).mpr
  exact Real.exp_le_one_iff.mpr (by
    have := uniformSineChordSqMean_nonneg x y
    linarith)

private theorem continuousAt_weightedFiveMatrixLimit_entry
    (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) (i j : Fin 5) :
    ContinuousAt
      (fun w ↦ (diagonalGaussianChordReferenceWeightedFiveTestMatrixLimit w) i j) v := by
  let _ : IsFiniteMeasure normalizedIntervalMeasure :=
    ⟨by rw [normalizedIntervalMeasure_univ]; norm_num⟩
  let F : C(Set.Icc (-1 : ℝ) 1, ℝ) → ℝ × ℝ → ℝ := fun w p ↦
    diagonalGaussianChordReferenceLimitKernel p.1 p.2 *
      (uniformSineFeatureCompactDensityExtension w p.1 * trigonometricFiveTest i p.1) *
        (uniformSineFeatureCompactDensityExtension w p.2 * trigonometricFiveTest j p.2)
  change ContinuousAt
    (fun w ↦ ∫ p, F w p
      ∂(normalizedIntervalMeasure.prod normalizedIntervalMeasure)) v
  apply continuousAt_of_dominated
      (bound := fun _ ↦ 2 * (‖v‖ + 1) ^ 2)
  · filter_upwards with w
    have hkernel : Continuous (fun p : ℝ × ℝ ↦
        diagonalGaussianChordReferenceLimitKernel p.1 p.2) := by
      rw [show (fun p : ℝ × ℝ ↦ diagonalGaussianChordReferenceLimitKernel p.1 p.2) =
          fun p ↦ uniformSineFeatureGaussianWeight p.1 *
            uniformSineFeatureGaussianWeight p.2 *
            Real.exp (uniformSineFeatureInner p.1 p.2 / 9) / 2 by
        funext p
        exact diagonalGaussianChordReferenceLimitKernel_eq_radial_inner p.1 p.2]
      exact (((continuous_uniformSineFeatureGaussianWeight.comp continuous_fst).mul
        (continuous_uniformSineFeatureGaussianWeight.comp continuous_snd)).mul
          (Real.continuous_exp.comp
            (continuous_uniformSineFeatureInner.div_const 9))).div_const 2
    exact ((hkernel.mul
      ((continuous_uniformSineFeatureCompactDensityExtension w).comp continuous_fst |>.mul
        ((continuous_trigonometricFiveTest i).comp continuous_fst))).mul
      ((continuous_uniformSineFeatureCompactDensityExtension w).comp continuous_snd |>.mul
        ((continuous_trigonometricFiveTest j).comp continuous_snd))).aestronglyMeasurable
  · filter_upwards [Metric.closedBall_mem_nhds v zero_lt_one] with w hw
    filter_upwards with p
    have hwnorm : ‖w‖ ≤ ‖v‖ + 1 := by
      calc
        ‖w‖ = ‖(w - v) + v‖ := by congr 1; abel
        _ ≤ ‖w - v‖ + ‖v‖ := norm_add_le _ _
        _ = dist w v + ‖v‖ := by rw [dist_eq_norm]
        _ ≤ ‖v‖ + 1 := by
          change dist w v ≤ 1 at hw
          linarith
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul]
    have hkernel : |diagonalGaussianChordReferenceLimitKernel p.1 p.2| ≤ 1 / 2 := by
      rw [abs_of_nonneg
        (diagonalGaussianChordReferenceLimitKernel_nonneg_continuity p.1 p.2)]
      exact diagonalGaussianChordReferenceLimitKernel_le_half_continuity p.1 p.2
    calc
      |diagonalGaussianChordReferenceLimitKernel p.1 p.2| *
            (|uniformSineFeatureCompactDensityExtension w p.1| *
              |trigonometricFiveTest i p.1|) *
            (|uniformSineFeatureCompactDensityExtension w p.2| *
              |trigonometricFiveTest j p.2|) ≤
          (1 / 2 : ℝ) * (‖w‖ * 2) * (‖w‖ * 2) := by
        gcongr
        · exact abs_uniformSineFeatureCompactDensityExtension_le_norm w p.1
        · exact abs_trigonometricFiveTest_le_two i p.1
        · exact abs_uniformSineFeatureCompactDensityExtension_le_norm w p.2
        · exact abs_trigonometricFiveTest_le_two j p.2
      _ = 2 * ‖w‖ ^ 2 := by ring
      _ ≤ 2 * (‖v‖ + 1) ^ 2 := by
        gcongr
  · exact integrable_const _
  · filter_upwards with p
    dsimp only [F]
    have hleft : ContinuousAt
        (fun w : C(Set.Icc (-1 : ℝ) 1, ℝ) ↦
          uniformSineFeatureCompactDensityExtension w p.1) v := by
      change ContinuousAt
        (fun w : C(Set.Icc (-1 : ℝ) 1, ℝ) ↦
          w (Set.projIcc (-1 : ℝ) 1 (by norm_num) p.1)) v
      exact (continuous_eval_const _).continuousAt
    have hright : ContinuousAt
        (fun w : C(Set.Icc (-1 : ℝ) 1, ℝ) ↦
          uniformSineFeatureCompactDensityExtension w p.2) v := by
      change ContinuousAt
        (fun w : C(Set.Icc (-1 : ℝ) 1, ℝ) ↦
          w (Set.projIcc (-1 : ℝ) 1 (by norm_num) p.2)) v
      exact (continuous_eval_const _).continuousAt
    exact (continuousAt_const.mul (hleft.mul continuousAt_const)).mul
      (hright.mul continuousAt_const)

/-- The limiting weighted five-test matrix depends continuously on its compact section. -/
theorem continuous_diagonalGaussianChordReferenceWeightedFiveTestMatrixLimit :
    Continuous diagonalGaussianChordReferenceWeightedFiveTestMatrixLimit := by
  apply continuous_matrix
  intro i j
  rw [continuous_iff_continuousAt]
  exact fun v ↦ continuousAt_weightedFiveMatrixLimit_entry v i j

/-- The determinant of the limiting weighted five-test matrix is continuous in its section. -/
theorem continuous_det_diagonalGaussianChordReferenceWeightedFiveTestMatrixLimit :
    Continuous fun v : C(Set.Icc (-1 : ℝ) 1, ℝ) ↦
      (diagonalGaussianChordReferenceWeightedFiveTestMatrixLimit v).det :=
  continuous_diagonalGaussianChordReferenceWeightedFiveTestMatrixLimit.matrix_det

end

end MMNNTrain
