import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorFiberGaussianChordFiveMean

/-!
# A bounded row/source covariance identity against an arbitrary L² test

This is the one general Fubini lemma needed to identify the Bochner
population image with its explicit Gaussian-chord kernel action.  The first
source direction remains one of the five bounded manuscript tests, while the
second direction may be any source `L²` vector.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- A bounded row/source feature with pointwise covariance kernel `K` has the
expected mixed covariance formula against one trigonometric test and one
arbitrary `L²` test. -/
theorem integral_rowSourceFiveTestCoefficient_mul_l2Coefficient_eq_kernel
    {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsFiniteMeasure ν]
    (u : α → ℝ → ℝ) (K : ℝ → ℝ → ℝ)
    (hu : Measurable (fun q : α × ℝ ↦ u q.1 q.2))
    (hubound : ∀ p x, |u p x| ≤ 1)
    (hcov : ∀ x y, (∫ p, u p x * u p y ∂ν) = K x y)
    (i : Fin 5) (g : Lp ℝ 2 normalizedIntervalMeasure) :
    (∫ p, (∫ x, u p x * trigonometricFiveTest i x ∂normalizedIntervalMeasure) *
      (∫ y, u p y * g y ∂normalizedIntervalMeasure) ∂ν) =
      ∫ x, ∫ y, K x y * trigonometricFiveTest i x * g y
        ∂normalizedIntervalMeasure ∂normalizedIntervalMeasure := by
  let _ : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
    rw [normalizedIntervalMeasure_univ]
    norm_num⟩
  let T : α × (ℝ × ℝ) → ℝ := fun q ↦
    (u q.1 q.2.1 * trigonometricFiveTest i q.2.1) * (u q.1 q.2.2 * g q.2.2)
  have hleft : Measurable (fun q : α × (ℝ × ℝ) ↦ u q.1 q.2.1) :=
    hu.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hright : Measurable (fun q : α × (ℝ × ℝ) ↦ u q.1 q.2.2) :=
    hu.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hgmeas : Measurable (fun q : α × (ℝ × ℝ) ↦ g q.2.2) :=
    (Lp.stronglyMeasurable g).measurable.comp (measurable_snd.comp measurable_snd)
  have hTmeas : Measurable T := by
    exact (hleft.mul ((continuous_trigonometricFiveTest i).measurable.comp
      (measurable_fst.comp measurable_snd))).mul (hright.mul hgmeas)
  have hgint : Integrable g normalizedIntervalMeasure :=
    (Lp.memLp g).integrable (by norm_num)
  have hdom : Integrable (fun q : α × (ℝ × ℝ) ↦ 2 * |g q.2.2|)
      (ν.prod (normalizedIntervalMeasure.prod normalizedIntervalMeasure)) := by
    exact ((hgint.norm.comp_snd normalizedIntervalMeasure).comp_snd ν).const_mul 2
  have hT : Integrable T
      (ν.prod (normalizedIntervalMeasure.prod normalizedIntervalMeasure)) := by
    apply Integrable.mono' hdom hTmeas.aestronglyMeasurable
    filter_upwards with q
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
    calc
      |u q.1 q.2.1| * |trigonometricFiveTest i q.2.1| *
          (|u q.1 q.2.2| * |g q.2.2|) ≤ 1 * 2 * (1 * |g q.2.2|) := by
        gcongr
        · exact hubound q.1 q.2.1
        · exact abs_trigonometricFiveTest_le_two i q.2.1
        · exact hubound q.1 q.2.2
      _ = 2 * |g q.2.2| := by ring
  calc
    (∫ p, (∫ x, u p x * trigonometricFiveTest i x ∂normalizedIntervalMeasure) *
        (∫ y, u p y * g y ∂normalizedIntervalMeasure) ∂ν) =
        ∫ p, ∫ q, T (p, q)
          ∂normalizedIntervalMeasure.prod normalizedIntervalMeasure ∂ν := by
      apply integral_congr_ae
      filter_upwards with p
      dsimp [T]
      rw [← integral_prod_mul]
    _ = ∫ q, ∫ p, T (p, q) ∂ν
        ∂normalizedIntervalMeasure.prod normalizedIntervalMeasure :=
      integral_integral_swap hT
    _ = ∫ x, ∫ y, ∫ p, T (p, (x, y)) ∂ν
        ∂normalizedIntervalMeasure ∂normalizedIntervalMeasure :=
      integral_prod (fun q ↦ ∫ p, T (p, q) ∂ν) hT.integral_prod_right
    _ = ∫ x, ∫ y, K x y * trigonometricFiveTest i x * g y
        ∂normalizedIntervalMeasure ∂normalizedIntervalMeasure := by
      apply integral_congr_ae
      filter_upwards with x
      apply integral_congr_ae
      filter_upwards with y
      rw [show (fun p ↦ T (p, (x, y))) =
          (fun p ↦ u p x * u p y * (trigonometricFiveTest i x * g y)) by
        funext p
        dsimp [T]
        ring]
      rw [integral_mul_const, hcov]
      ring

end

end MMNNTrain
