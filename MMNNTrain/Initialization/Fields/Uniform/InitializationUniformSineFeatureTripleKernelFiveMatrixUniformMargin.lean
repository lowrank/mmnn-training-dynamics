import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureTripleKernelFiveMatrix
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureLimitCompactSectionContinuity

/-!
# Uniform compact-chart margin for the limiting triple-kernel matrix

The triple-kernel five matrix varies continuously with its compact source
section.  Pointwise strict positivity on the compactified endpoint chart can
therefore be upgraded to one positive determinant floor on the whole chart.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

set_option maxRecDepth 4096

private theorem tripleKernel_limitKernel_nonneg (x y : ℝ) :
    0 ≤ diagonalGaussianChordReferenceLimitKernel x y := by
  unfold diagonalGaussianChordReferenceLimitKernel
  positivity

private theorem tripleKernel_limitKernel_le_half (x y : ℝ) :
    diagonalGaussianChordReferenceLimitKernel x y ≤ 1 / 2 := by
  unfold diagonalGaussianChordReferenceLimitKernel
  apply (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)).mpr
  exact Real.exp_le_one_iff.mpr (by
    have := uniformSineChordSqMean_nonneg x y
    linarith)

private theorem continuousAt_tripleKernelFiveMatrixLimit_entry
    (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) (i j : Fin 5) :
    ContinuousAt
      (fun w ↦ (diagonalGaussianChordReferenceTripleKernelFiveTestMatrixLimit w) i j) v := by
  let _ : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
    rw [normalizedIntervalMeasure_univ]
    norm_num⟩
  let ψi := diagonalGaussianChordReferenceLimitKernelActionLinearMap
    (trigonometricFiveCompactTest i)
  let ψj := diagonalGaussianChordReferenceLimitKernelActionLinearMap
    (trigonometricFiveCompactTest j)
  let F : C(Set.Icc (-1 : ℝ) 1, ℝ) → ℝ × ℝ → ℝ := fun w p ↦
    diagonalGaussianChordReferenceLimitKernel p.1 p.2 *
      uniformSineFeatureCompactDensityExtension (w * ψi) p.1 *
        uniformSineFeatureCompactDensityExtension (w * ψj) p.2
  change ContinuousAt (fun w ↦ ∫ p, F w p
    ∂(normalizedIntervalMeasure.prod normalizedIntervalMeasure)) v
  apply continuousAt_of_dominated
      (bound := fun _ ↦ 2 * (‖v‖ + 1) ^ 2 * ‖ψi‖ * ‖ψj‖)
  · filter_upwards with w
    have hk : Continuous (fun p : ℝ × ℝ ↦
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
    exact ((hk.mul
      ((continuous_uniformSineFeatureCompactDensityExtension (w * ψi)).comp
        continuous_fst)).mul
      ((continuous_uniformSineFeatureCompactDensityExtension (w * ψj)).comp
        continuous_snd)).aestronglyMeasurable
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
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    rw [abs_of_nonneg (tripleKernel_limitKernel_nonneg p.1 p.2)]
    calc
      diagonalGaussianChordReferenceLimitKernel p.1 p.2 *
            |uniformSineFeatureCompactDensityExtension (w * ψi) p.1| *
            |uniformSineFeatureCompactDensityExtension (w * ψj) p.2| ≤
          (1 / 2 : ℝ) * (‖w‖ * ‖ψi‖) * (‖w‖ * ‖ψj‖) := by
        gcongr
        · exact tripleKernel_limitKernel_le_half p.1 p.2
        · exact (abs_uniformSineFeatureCompactDensityExtension_le_norm (w * ψi) p.1).trans
            (norm_mul_le w ψi)
        · exact (abs_uniformSineFeatureCompactDensityExtension_le_norm (w * ψj) p.2).trans
            (norm_mul_le w ψj)
      _ ≤ 2 * (‖v‖ + 1) ^ 2 * ‖ψi‖ * ‖ψj‖ := by
        have hψi : 0 ≤ ‖ψi‖ := norm_nonneg _
        have hψj : 0 ≤ ‖ψj‖ := norm_nonneg _
        have hsq : ‖w‖ ^ 2 ≤ (‖v‖ + 1) ^ 2 := by
          nlinarith [norm_nonneg w, norm_nonneg v]
        calc
          (1 / 2 : ℝ) * (‖w‖ * ‖ψi‖) * (‖w‖ * ‖ψj‖) =
              (1 / 2 : ℝ) * ‖w‖ ^ 2 * ‖ψi‖ * ‖ψj‖ := by ring
          _ ≤ (1 / 2 : ℝ) * (‖v‖ + 1) ^ 2 * ‖ψi‖ * ‖ψj‖ := by gcongr
          _ ≤ 2 * (‖v‖ + 1) ^ 2 * ‖ψi‖ * ‖ψj‖ := by
            have hq : 0 ≤ (‖v‖ + 1) ^ 2 * ‖ψi‖ * ‖ψj‖ := by positivity
            nlinarith
  · exact integrable_const _
  · filter_upwards with p
    dsimp only [F]
    have hi : ContinuousAt (fun w : C(Set.Icc (-1 : ℝ) 1, ℝ) ↦
        uniformSineFeatureCompactDensityExtension (w * ψi) p.1) v := by
      change ContinuousAt (fun w : C(Set.Icc (-1 : ℝ) 1, ℝ) ↦
        w (Set.projIcc (-1 : ℝ) 1 (by norm_num) p.1) *
          ψi (Set.projIcc (-1 : ℝ) 1 (by norm_num) p.1)) v
      exact (continuous_eval_const _).continuousAt.mul continuousAt_const
    have hj : ContinuousAt (fun w : C(Set.Icc (-1 : ℝ) 1, ℝ) ↦
        uniformSineFeatureCompactDensityExtension (w * ψj) p.2) v := by
      change ContinuousAt (fun w : C(Set.Icc (-1 : ℝ) 1, ℝ) ↦
        w (Set.projIcc (-1 : ℝ) 1 (by norm_num) p.2) *
          ψj (Set.projIcc (-1 : ℝ) 1 (by norm_num) p.2)) v
      exact (continuous_eval_const _).continuousAt.mul continuousAt_const
    exact (continuousAt_const.mul hi).mul hj

/-- The limiting triple-kernel five matrix depends continuously on the compact section. -/
theorem continuous_diagonalGaussianChordReferenceTripleKernelFiveTestMatrixLimit :
    Continuous diagonalGaussianChordReferenceTripleKernelFiveTestMatrixLimit := by
  apply continuous_matrix
  intro i j
  rw [continuous_iff_continuousAt]
  exact fun v ↦ continuousAt_tripleKernelFiveMatrixLimit_entry v i j

/-- The limiting triple-kernel determinant is continuous in the compact section. -/
theorem continuous_det_diagonalGaussianChordReferenceTripleKernelFiveTestMatrixLimit :
    Continuous fun v : C(Set.Icc (-1 : ℝ) 1, ℝ) ↦
      (diagonalGaussianChordReferenceTripleKernelFiveTestMatrixLimit v).det :=
  continuous_diagonalGaussianChordReferenceTripleKernelFiveTestMatrixLimit.matrix_det

/-- One positive determinant floor holds over the entire compact endpoint chart. -/
theorem exists_pos_uniform_compactifiedTripleKernelFiveTestMatrixLimit_det_lower :
    ∃ d : ℝ, 0 < d ∧
      ∀ xy : Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1,
        d ≤ (diagonalGaussianChordReferenceTripleKernelFiveTestMatrixLimit
          (uniformSineFeatureLimitCompactifiedChordCompactSection xy.1 xy.2)).det := by
  have hpair : Continuous (fun xy : Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1 ↦
      ((xy.1 : ℝ), (xy.2 : ℝ))) :=
    (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)
  have hsection : Continuous (fun xy : Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1 ↦
      uniformSineFeatureLimitCompactifiedChordCompactSection xy.1 xy.2) :=
    continuous_uniformSineFeatureLimitCompactifiedChordCompactSection.comp hpair
  have hf : Continuous (fun xy : Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1 ↦
      (diagonalGaussianChordReferenceTripleKernelFiveTestMatrixLimit
        (uniformSineFeatureLimitCompactifiedChordCompactSection xy.1 xy.2)).det) :=
    continuous_det_diagonalGaussianChordReferenceTripleKernelFiveTestMatrixLimit.comp hsection
  obtain ⟨d, hd, hfloor⟩ :=
    (isCompact_univ : IsCompact
      (Set.univ : Set (Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1))).exists_forall_le'
      hf.continuousOn (fun xy _ ↦
        det_diagonalGaussianChordReferenceTripleKernelFiveTestMatrixLimit_compactified_pos
          xy.1.property xy.2.property)
  exact ⟨d, hd, fun xy ↦ hfloor xy (Set.mem_univ xy)⟩

end

end MMNNTrain
