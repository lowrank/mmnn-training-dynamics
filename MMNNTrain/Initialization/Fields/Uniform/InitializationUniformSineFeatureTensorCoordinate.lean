import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureTensorMoment
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureCoordinate

/-!
Tensor representation of powers of the separating compact sine coordinate.

The compact coordinate is an integral of the sine feature over a fixed
frequency/phase box.  Its finite powers are therefore exact finite product
integrals of the sine tensor, multiplied by a zero-one box indicator.  This
is the short bridge from tensor-moment vanishing to the polynomial algebra
used by the compact strictness argument.
-/

namespace MMNNTrain

open Filter MeasureTheory Set

noncomputable section

/-- The zero-one indicator that restricts every member of a finite feature
tuple to the compact separating frequency/phase box. -/
def uniformSineFeatureCoordinateTensorIndicator
    (m : ℕ) (u : Fin m → Fin 2 → ℝ) : ℝ :=
  ∏ q, uniformSineFeatureCoordinateBox.indicator (fun _ ↦ (1 : ℝ)) (u q)

/-- The finite box indicator is measurable in the complete feature tuple. -/
theorem measurable_uniformSineFeatureCoordinateTensorIndicator (m : ℕ) :
    Measurable (uniformSineFeatureCoordinateTensorIndicator m) := by
  unfold uniformSineFeatureCoordinateTensorIndicator
  apply (Finset.univ.stronglyMeasurable_fun_prod ?_).measurable
  intro q _
  exact ((measurable_const.indicator measurableSet_uniformSineFeatureCoordinateBox).comp
    (measurable_pi_apply q)).stronglyMeasurable

/-- The finite box indicator has absolute value at most one. -/
theorem abs_uniformSineFeatureCoordinateTensorIndicator_le_one
    (m : ℕ) (u : Fin m → Fin 2 → ℝ) :
    |uniformSineFeatureCoordinateTensorIndicator m u| ≤ 1 := by
  unfold uniformSineFeatureCoordinateTensorIndicator
  rw [Finset.abs_prod]
  apply Finset.prod_le_one
  · intro _ _
    exact abs_nonneg _
  · intro q _
    by_cases hq : u q ∈ uniformSineFeatureCoordinateBox
    · simp only [Set.indicator_of_mem hq, abs_one]
      norm_num
    · simp only [Set.indicator_of_notMem hq, abs_zero]
      norm_num

/-- Each power of the compact separating coordinate is the tensor integral
against the finite box indicator. -/
theorem uniformSineFeatureBoxCoordinate_pow_eq_integral_tensorIndicator
    (m : ℕ) (x : ℝ) :
    uniformSineFeatureBoxCoordinate x ^ m =
      ∫ u : Fin m → Fin 2 → ℝ,
        uniformSineFeatureCoordinateTensorIndicator m u *
          uniformSineFeatureTensorProduct m u x
      ∂uniformSineFeatureTensorMeasure m := by
  unfold uniformSineFeatureBoxCoordinate
  calc
    (∫ v : Fin 2 → ℝ,
      uniformSineFeatureCoordinateBox.indicator
        (fun w ↦ Real.sin (w 0 * x + w 1)) v
      ∂Measure.pi (fun _ : Fin 2 ↦ normalizedIntervalMeasure)) ^ m =
        ∫ u : Fin m → Fin 2 → ℝ,
          ∏ q, uniformSineFeatureCoordinateBox.indicator
            (fun w ↦ Real.sin (w 0 * x + w 1)) (u q)
          ∂Measure.pi (fun _ : Fin m ↦
            Measure.pi (fun _ : Fin 2 ↦ normalizedIntervalMeasure)) := by
            simpa only [Fintype.card_fin] using
              (MeasureTheory.integral_fintype_prod_eq_pow (ι := Fin m)
                (μ := Measure.pi (fun _ : Fin 2 ↦ normalizedIntervalMeasure))
                (fun v ↦ uniformSineFeatureCoordinateBox.indicator
                  (fun w ↦ Real.sin (w 0 * x + w 1)) v)).symm
    _ = ∫ u : Fin m → Fin 2 → ℝ,
          uniformSineFeatureCoordinateTensorIndicator m u *
            uniformSineFeatureTensorProduct m u x
          ∂uniformSineFeatureTensorMeasure m := by
            apply integral_congr_ae
            filter_upwards with u
            rw [show (∏ q, uniformSineFeatureCoordinateBox.indicator
              (fun w ↦ Real.sin (w 0 * x + w 1)) (u q)) =
                (∏ q, uniformSineFeatureCoordinateBox.indicator (fun _ ↦ (1 : ℝ)) (u q)) *
                  ∏ q, Real.sin (u q 0 * x + u q 1) by
              rw [← Finset.prod_mul_distrib]
              apply Finset.prod_congr rfl
              intro q _
              by_cases hq : u q ∈ uniformSineFeatureCoordinateBox
              · simp only [Set.indicator_of_mem hq, one_mul]
              · simp only [Set.indicator_of_notMem hq, zero_mul]]
            rfl

/-- Almost-everywhere vanishing of one finite tensor moment annihilates the
corresponding power of the compact separating coordinate. -/
theorem integral_mul_uniformSineFeatureBoxCoordinate_pow_eq_zero_of_tensorMoment_ae_eq_zero
    (h : ℝ → ℝ) (m : ℕ) {B : ℝ} (hh : Measurable h) (hB : 0 ≤ B)
    (hbound : ∀ x, |h x| ≤ B)
    (htensor : uniformSineFeatureTensorMoment h m =ᵐ[
      uniformSineFeatureTensorMeasure m] 0) :
    (∫ x, h x * uniformSineFeatureBoxCoordinate x ^ m ∂normalizedIntervalMeasure) = 0 := by
  let ν : Measure ℝ := normalizedIntervalMeasure
  let μ : Measure (Fin m → Fin 2 → ℝ) := uniformSineFeatureTensorMeasure m
  let F : ℝ × (Fin m → Fin 2 → ℝ) → ℝ := fun q ↦
    h q.1 * uniformSineFeatureCoordinateTensorIndicator m q.2 *
      uniformSineFeatureTensorProduct m q.2 q.1
  let _ : IsFiniteMeasure ν := ⟨by
    dsimp only [ν]
    rw [normalizedIntervalMeasure_univ]
    norm_num⟩
  let _ : IsFiniteMeasure μ := by
    dsimp only [μ, uniformSineFeatureTensorMeasure]
    infer_instance
  have hFmeas : Measurable F := by
    dsimp only [F]
    have htensor : Measurable (fun q : ℝ × (Fin m → Fin 2 → ℝ) ↦
        uniformSineFeatureTensorProduct m q.2 q.1) := by
      simpa only [Function.comp_def] using
        (continuous_uniformSineFeatureTensorProduct m).measurable.comp
          (measurable_snd.prodMk measurable_fst)
    exact
      ((hh.comp measurable_fst).mul
        ((measurable_uniformSineFeatureCoordinateTensorIndicator m).comp measurable_snd)).mul
        htensor
  have hFint : Integrable F (ν.prod μ) := by
    refine Integrable.of_bound hFmeas.aestronglyMeasurable B ?_
    filter_upwards with q
    rw [Real.norm_eq_abs]
    dsimp only [F]
    rw [abs_mul, abs_mul]
    calc
      |h q.1| * |uniformSineFeatureCoordinateTensorIndicator m q.2| *
          |uniformSineFeatureTensorProduct m q.2 q.1| ≤ (B * 1) * 1 := by
            exact mul_le_mul
              (mul_le_mul (hbound q.1)
                (abs_uniformSineFeatureCoordinateTensorIndicator_le_one m q.2)
                (abs_nonneg _) hB)
              (abs_uniformSineFeatureTensorProduct_le_one m q.2 q.1)
              (abs_nonneg _) (mul_nonneg hB (by norm_num))
      _ = B := by ring
  have hleft (x : ℝ) :
      (∫ u, F (x, u) ∂μ) = h x * uniformSineFeatureBoxCoordinate x ^ m := by
    calc
      (∫ u, F (x, u) ∂μ) =
          ∫ u, h x *
            (uniformSineFeatureCoordinateTensorIndicator m u *
              uniformSineFeatureTensorProduct m u x) ∂μ := by
            apply integral_congr_ae
            filter_upwards with u
            dsimp only [F]
            ring
      _ = h x * ∫ u, uniformSineFeatureCoordinateTensorIndicator m u *
            uniformSineFeatureTensorProduct m u x ∂μ := by
            rw [integral_const_mul]
      _ = h x * uniformSineFeatureBoxCoordinate x ^ m := by
            rw [← uniformSineFeatureBoxCoordinate_pow_eq_integral_tensorIndicator]
  calc
    (∫ x, h x * uniformSineFeatureBoxCoordinate x ^ m ∂normalizedIntervalMeasure) =
        ∫ x, ∫ u, F (x, u) ∂μ ∂ν := by
          apply integral_congr_ae
          filter_upwards with x
          simpa only [ν] using (hleft x).symm
    _ = ∫ u, ∫ x, F (x, u) ∂ν ∂μ := integral_integral_swap hFint
    _ = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [htensor] with u hu
      calc
        (∫ x, F (x, u) ∂ν) =
            uniformSineFeatureCoordinateTensorIndicator m u *
              ∫ x, h x * uniformSineFeatureTensorProduct m u x ∂ν := by
                rw [← integral_const_mul]
                apply integral_congr_ae
                filter_upwards with x
                dsimp only [F]
                ring
        _ = uniformSineFeatureCoordinateTensorIndicator m u *
              uniformSineFeatureTensorMoment h m u := by
                rfl
        _ = 0 := by simp only [hu, Pi.zero_apply, mul_zero]

/-- If the bounded exponential sine-feature kernel form vanishes, all powers
of the compact separating coordinate have zero moment against the density. -/
theorem integral_mul_uniformSineFeatureBoxCoordinate_pow_eq_zero_of_expQuadratic_eq_zero
    (h : ℝ → ℝ) {B : ℝ} (hh : Measurable h) (hB : 0 ≤ B)
    (hbound : ∀ x, |h x| ≤ B)
    (hzero : ∫ p : ℝ × ℝ,
      Real.exp (uniformSineFeatureInner p.1 p.2 / 9) * h p.1 * h p.2
      ∂(normalizedIntervalMeasure.prod normalizedIntervalMeasure) = 0)
    (m : ℕ) :
    (∫ x, h x * uniformSineFeatureBoxCoordinate x ^ m ∂normalizedIntervalMeasure) = 0 := by
  apply integral_mul_uniformSineFeatureBoxCoordinate_pow_eq_zero_of_tensorMoment_ae_eq_zero
    h m hh hB hbound
  exact ae_eq_zero_uniformSineFeatureTensorMoment_of_expQuadratic_eq_zero
    h hh hB hbound hzero m

end

end MMNNTrain
