import MMNNTrain.Initialization.Fields.Uniform.InitializationLimitSineFeatureSeparation
import MMNNTrain.Model.Initialization.InitializationRawSupport

/-!
An actual `L²` coordinate of the uniform sine-feature map.

The coordinate is obtained by pairing the sine feature with the indicator of
a compact frequency/phase box.  On that box the frequency is positive and the
phase is small, which is the economical route to an exact separating linear
coordinate of the feature map without point evaluation in `L²`.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

private instance : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
  rw [normalizedIntervalMeasure_univ]
  norm_num⟩

private instance : IsProbabilityMeasure normalizedIntervalMeasure := ⟨by
  rw [normalizedIntervalMeasure_univ]
  ⟩

/-- A compact frequency/phase box contained in the interior of the two
uniform initialization coordinates. -/
def uniformSineFeatureCoordinateBox : Set (Fin 2 → ℝ) :=
  (fun u : Fin 2 → ℝ ↦ u 0) ⁻¹' Set.Icc (1 / 4 : ℝ) (1 / 2) ∩
    (fun u : Fin 2 → ℝ ↦ u 1) ⁻¹' Set.Icc (-(1 / 4 : ℝ)) (1 / 4)

/-- The frequency/phase box is Borel measurable. -/
theorem measurableSet_uniformSineFeatureCoordinateBox :
    MeasurableSet uniformSineFeatureCoordinateBox := by
  unfold uniformSineFeatureCoordinateBox
  exact (isClosed_Icc.measurableSet.preimage (measurable_pi_apply 0)).inter
    (isClosed_Icc.measurableSet.preimage (measurable_pi_apply 1))

/-- An open box around the interior witness, used to transfer positivity from
measure-theoretic support to the sine-feature coordinate. -/
def uniformSineFeatureCoordinateWitnessBox : Set (Fin 2 → ℝ) :=
  (fun u : Fin 2 → ℝ ↦ u 0) ⁻¹' Set.Ioo (1 / 3 : ℝ) (5 / 12) ∩
    (fun u : Fin 2 → ℝ ↦ u 1) ⁻¹' Set.Ioo (-(1 / 6 : ℝ)) (1 / 6)

/-- The witness box is open. -/
theorem isOpen_uniformSineFeatureCoordinateWitnessBox :
    IsOpen uniformSineFeatureCoordinateWitnessBox := by
  unfold uniformSineFeatureCoordinateWitnessBox
  exact (isOpen_Ioo.preimage (continuous_apply 0)).inter
    (isOpen_Ioo.preimage (continuous_apply 1))

/-- The witness box is contained in the compact coordinate box. -/
theorem uniformSineFeatureCoordinateWitnessBox_subset_coordinateBox :
    uniformSineFeatureCoordinateWitnessBox ⊆ uniformSineFeatureCoordinateBox := by
  intro u hu
  rcases hu with ⟨hu0, hu1⟩
  exact ⟨⟨by linarith [hu0.1], by linarith [hu0.2]⟩,
    ⟨by linarith [hu1.1], by linarith [hu1.2]⟩⟩

/-- The open witness box has strictly positive mass under the exact
two-coordinate initialization law. -/
theorem measure_uniformSineFeatureCoordinateWitnessBox_pos :
    0 < Measure.pi (fun _ : Fin 2 ↦ normalizedIntervalMeasure)
      uniformSineFeatureCoordinateWitnessBox := by
  let u : Fin 2 → ℝ := fun q ↦ if q = 0 then 3 / 8 else 0
  have hu_support : u ∈ (Measure.pi (fun _ : Fin 2 ↦ normalizedIntervalMeasure)).support := by
    apply mem_support_pi_of_mem_support
    intro q
    apply mem_support_normalizedIntervalMeasure
    fin_cases q <;> norm_num [u]
  have hu_witness : u ∈ uniformSineFeatureCoordinateWitnessBox := by
    constructor <;> norm_num [uniformSineFeatureCoordinateWitnessBox, u]
  rw [Measure.support_eq_forall_isOpen] at hu_support
  exact hu_support uniformSineFeatureCoordinateWitnessBox hu_witness
    isOpen_uniformSineFeatureCoordinateWitnessBox

/-- On the coordinate box, every sine feature is strictly increasing in the
source variable throughout the training interval. -/
theorem sineFeature_lt_of_mem_uniformSineFeatureCoordinateBox {u : Fin 2 → ℝ}
    (hu : u ∈ uniformSineFeatureCoordinateBox) {x y : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hy : y ∈ Set.Icc (-1 : ℝ) 1) (hxy : x < y) :
    Real.sin (u 0 * x + u 1) < Real.sin (u 0 * y + u 1) := by
  rcases hu with ⟨hu0, hu1⟩
  have hu0_nonneg : 0 ≤ u 0 := by linarith [hu0.1]
  have harg_mem (z : ℝ) (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
      u 0 * z + u 1 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    have hlower : -(1 / 2 : ℝ) ≤ u 0 * z := by
      calc
        -(1 / 2 : ℝ) ≤ -(u 0) := by linarith [hu0.2]
        _ = u 0 * (-1) := by ring
        _ ≤ u 0 * z := mul_le_mul_of_nonneg_left hz.1 hu0_nonneg
    have hupper : u 0 * z ≤ 1 / 2 := by
      calc
        u 0 * z ≤ u 0 * 1 := mul_le_mul_of_nonneg_left hz.2 hu0_nonneg
        _ = u 0 := by ring
        _ ≤ 1 / 2 := hu0.2
    constructor <;> nlinarith [Real.pi_gt_three, hu1.1, hu1.2]
  apply Real.strictMonoOn_sin (harg_mem x hx) (harg_mem y hy)
  have hscaled : u 0 * x < u 0 * y :=
    mul_lt_mul_of_pos_left hxy (by linarith [hu0.1])
  linarith

/-- The literal linear `L²` coordinate of the uniform sine feature against
the compact frequency/phase box. -/
def uniformSineFeatureBoxCoordinate (x : ℝ) : ℝ :=
  ∫ u : Fin 2 → ℝ,
    uniformSineFeatureCoordinateBox.indicator
      (fun v ↦ Real.sin (v 0 * x + v 1)) u
    ∂Measure.pi (fun _ : Fin 2 ↦ normalizedIntervalMeasure)

private theorem integrable_uniformSineFeatureBoxCoordinate_integrand (x : ℝ) :
    Integrable (fun u : Fin 2 → ℝ ↦
      uniformSineFeatureCoordinateBox.indicator
        (fun v ↦ Real.sin (v 0 * x + v 1)) u)
      (Measure.pi (fun _ : Fin 2 ↦ normalizedIntervalMeasure)) := by
  let μ : Measure (Fin 2 → ℝ) := Measure.pi (fun _ : Fin 2 ↦ normalizedIntervalMeasure)
  let _ : IsFiniteMeasure μ := by
    dsimp only [μ]
    infer_instance
  have hmeas : Measurable (fun u : Fin 2 → ℝ ↦ Real.sin (u 0 * x + u 1)) := by
    fun_prop
  change Integrable (uniformSineFeatureCoordinateBox.indicator
    (fun u : Fin 2 → ℝ ↦ Real.sin (u 0 * x + u 1))) μ
  refine Integrable.of_bound
    (hmeas.indicator measurableSet_uniformSineFeatureCoordinateBox).aestronglyMeasurable 1 ?_
  filter_upwards with u
  by_cases hu : u ∈ uniformSineFeatureCoordinateBox
  · rw [Set.indicator_of_mem hu, Real.norm_eq_abs]
    exact Real.abs_sin_le_one _
  · rw [Set.indicator_of_notMem hu]
    norm_num

private theorem integrable_uniformSineFeatureBoxCoordinate_difference_integrand (x y : ℝ) :
    Integrable (fun u : Fin 2 → ℝ ↦
      uniformSineFeatureCoordinateBox.indicator
        (fun v ↦ Real.sin (v 0 * y + v 1) - Real.sin (v 0 * x + v 1)) u)
      (Measure.pi (fun _ : Fin 2 ↦ normalizedIntervalMeasure)) := by
  let μ : Measure (Fin 2 → ℝ) := Measure.pi (fun _ : Fin 2 ↦ normalizedIntervalMeasure)
  let _ : IsFiniteMeasure μ := by
    dsimp only [μ]
    infer_instance
  have hmeas : Measurable (fun u : Fin 2 → ℝ ↦
      Real.sin (u 0 * y + u 1) - Real.sin (u 0 * x + u 1)) := by
    fun_prop
  change Integrable (uniformSineFeatureCoordinateBox.indicator
    (fun u : Fin 2 → ℝ ↦ Real.sin (u 0 * y + u 1) - Real.sin (u 0 * x + u 1))) μ
  refine Integrable.of_bound
    (hmeas.indicator measurableSet_uniformSineFeatureCoordinateBox).aestronglyMeasurable 2 ?_
  filter_upwards with u
  by_cases hu : u ∈ uniformSineFeatureCoordinateBox
  · rw [Set.indicator_of_mem hu, Real.norm_eq_abs]
    calc
      |Real.sin (u 0 * y + u 1) - Real.sin (u 0 * x + u 1)| ≤
          |Real.sin (u 0 * y + u 1)| + |Real.sin (u 0 * x + u 1)| := by
            calc
              |Real.sin (u 0 * y + u 1) - Real.sin (u 0 * x + u 1)| ≤
                  |Real.sin (u 0 * y + u 1) - 0| +
                    |0 - Real.sin (u 0 * x + u 1)| := abs_sub_le _ 0 _
              _ = |Real.sin (u 0 * y + u 1)| +
                    |Real.sin (u 0 * x + u 1)| := by simp
      _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
      _ = 2 := by norm_num
  · rw [Set.indicator_of_notMem hu]
    norm_num

/-- The compactly supported `L²` coordinate strictly separates source points
on the full training interval. -/
theorem strictMonoOn_uniformSineFeatureBoxCoordinate :
    StrictMonoOn uniformSineFeatureBoxCoordinate (Set.Icc (-1 : ℝ) 1) := by
  intro x hx y hy hxy
  let μ : Measure (Fin 2 → ℝ) := Measure.pi (fun _ : Fin 2 ↦ normalizedIntervalMeasure)
  let F : (Fin 2 → ℝ) → ℝ := fun u ↦
    uniformSineFeatureCoordinateBox.indicator
      (fun v ↦ Real.sin (v 0 * y + v 1) - Real.sin (v 0 * x + v 1)) u
  have hFintegrable : Integrable F μ := by
    simpa only [μ, F] using
      integrable_uniformSineFeatureBoxCoordinate_difference_integrand x y
  have hnonneg (u : Fin 2 → ℝ) : 0 ≤ F u := by
    dsimp only [F]
    by_cases hu : u ∈ uniformSineFeatureCoordinateBox
    · rw [Set.indicator_of_mem hu]
      exact sub_nonneg.mpr
        (sineFeature_lt_of_mem_uniformSineFeatureCoordinateBox hu hx hy hxy).le
    · rw [Set.indicator_of_notMem hu]
  have hsupport : 0 < μ (Function.support F) := by
    apply lt_of_lt_of_le (by
      simpa only [μ] using measure_uniformSineFeatureCoordinateWitnessBox_pos)
    apply measure_mono
    intro u hu
    rw [Function.mem_support]
    dsimp only [F]
    rw [Set.indicator_of_mem
      (uniformSineFeatureCoordinateWitnessBox_subset_coordinateBox hu)]
    exact (sub_pos.mpr (sineFeature_lt_of_mem_uniformSineFeatureCoordinateBox
      (uniformSineFeatureCoordinateWitnessBox_subset_coordinateBox hu) hx hy hxy)).ne'
  have hpositive : 0 < ∫ u, F u ∂μ :=
    (MeasureTheory.integral_pos_iff_support_of_nonneg hnonneg hFintegrable).mpr hsupport
  have hcoordinate_difference : uniformSineFeatureBoxCoordinate y -
      uniformSineFeatureBoxCoordinate x = ∫ u, F u ∂μ := by
    dsimp only [uniformSineFeatureBoxCoordinate]
    rw [← integral_sub
      (integrable_uniformSineFeatureBoxCoordinate_integrand y)
      (integrable_uniformSineFeatureBoxCoordinate_integrand x)]
    apply integral_congr_ae
    filter_upwards with u
    dsimp only [F, μ]
    by_cases hu : u ∈ uniformSineFeatureCoordinateBox
    · simp only [Set.indicator_of_mem hu]
    · simp only [Set.indicator_of_notMem hu]
      ring
  apply sub_pos.mp
  rw [hcoordinate_difference]
  exact hpositive

/-- The exact separating coordinate is globally one-Lipschitz. -/
theorem abs_sub_uniformSineFeatureBoxCoordinate_le (x y : ℝ) :
    |uniformSineFeatureBoxCoordinate x - uniformSineFeatureBoxCoordinate y| ≤ |x - y| := by
  let μ : Measure (Fin 2 → ℝ) := Measure.pi (fun _ : Fin 2 ↦ normalizedIntervalMeasure)
  let F : (Fin 2 → ℝ) → ℝ := fun u ↦
    uniformSineFeatureCoordinateBox.indicator
      (fun v ↦ Real.sin (v 0 * x + v 1) - Real.sin (v 0 * y + v 1)) u
  let _ : IsFiniteMeasure μ := by
    dsimp only [μ]
    infer_instance
  let _ : IsProbabilityMeasure μ := by
    dsimp only [μ]
    infer_instance
  have hFintegrable : Integrable F μ := by
    simpa only [μ, F] using
      integrable_uniformSineFeatureBoxCoordinate_difference_integrand y x
  have hpointwise (u : Fin 2 → ℝ) : ‖F u‖ ≤ |x - y| := by
    dsimp only [F]
    by_cases hu : u ∈ uniformSineFeatureCoordinateBox
    · rw [Set.indicator_of_mem hu, Real.norm_eq_abs]
      have hu0_nonneg : 0 ≤ u 0 := by linarith [hu.1.1]
      have hu0_abs : |u 0| ≤ 1 := by
        rw [abs_of_nonneg hu0_nonneg]
        linarith [hu.1.2]
      calc
        |Real.sin (u 0 * x + u 1) - Real.sin (u 0 * y + u 1)| ≤
            |(u 0 * x + u 1) - (u 0 * y + u 1)| := Real.abs_sin_sub_sin_le _ _
        _ = |u 0| * |x - y| := by
          rw [show (u 0 * x + u 1) - (u 0 * y + u 1) = u 0 * (x - y) by ring,
            abs_mul]
        _ ≤ 1 * |x - y| := mul_le_mul_of_nonneg_right hu0_abs (abs_nonneg _)
        _ = |x - y| := one_mul _
    · rw [Set.indicator_of_notMem hu]
      simpa using (abs_nonneg (x - y))
  have hcoordinate_difference : uniformSineFeatureBoxCoordinate x -
      uniformSineFeatureBoxCoordinate y = ∫ u, F u ∂μ := by
    dsimp only [uniformSineFeatureBoxCoordinate]
    rw [← integral_sub
      (integrable_uniformSineFeatureBoxCoordinate_integrand x)
      (integrable_uniformSineFeatureBoxCoordinate_integrand y)]
    apply integral_congr_ae
    filter_upwards with u
    dsimp only [F, μ]
    by_cases hu : u ∈ uniformSineFeatureCoordinateBox
    · simp only [Set.indicator_of_mem hu]
    · simp only [Set.indicator_of_notMem hu]
      ring
  calc
    |uniformSineFeatureBoxCoordinate x - uniformSineFeatureBoxCoordinate y| =
        ‖uniformSineFeatureBoxCoordinate x - uniformSineFeatureBoxCoordinate y‖ :=
      (Real.norm_eq_abs _).symm
    _ = ‖∫ u, F u ∂μ‖ := by rw [hcoordinate_difference]
    _ ≤ ∫ _ : Fin 2 → ℝ, |x - y| ∂μ := by
      apply norm_integral_le_of_norm_le (integrable_const _)
      exact Filter.Eventually.of_forall hpointwise
    _ = |x - y| := by simp

/-- The exact separating coordinate is continuous. -/
theorem continuous_uniformSineFeatureBoxCoordinate :
    Continuous uniformSineFeatureBoxCoordinate := by
  rw [Metric.continuous_iff]
  intro x epsilon hepsilon
  refine ⟨epsilon, hepsilon, ?_⟩
  intro y hy
  simpa only [Real.dist_eq] using
    (lt_of_le_of_lt (abs_sub_uniformSineFeatureBoxCoordinate_le y x)
      (by simpa only [Real.dist_eq] using hy))

/-- The literal separating coordinate, viewed as a continuous source function
on the compact training interval. -/
def uniformSineFeatureBoxCoordinateUnitInterval : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
  ⟨fun x ↦ uniformSineFeatureBoxCoordinate x,
    continuous_uniformSineFeatureBoxCoordinate.comp continuous_subtype_val⟩

@[simp]
theorem uniformSineFeatureBoxCoordinateUnitInterval_apply (x : Set.Icc (-1 : ℝ) 1) :
    uniformSineFeatureBoxCoordinateUnitInterval x = uniformSineFeatureBoxCoordinate x := rfl

/-- The real subalgebra generated by the literal `L²` coordinate separates
points of the compact training interval. -/
theorem uniformSineFeatureBoxCoordinateUnitInterval_adjoin_separatesPoints :
    (Algebra.adjoin ℝ
      ({uniformSineFeatureBoxCoordinateUnitInterval} : Set C(Set.Icc (-1 : ℝ) 1, ℝ))).SeparatesPoints := by
  intro x y hxy
  refine ⟨(uniformSineFeatureBoxCoordinateUnitInterval : Set.Icc (-1 : ℝ) 1 → ℝ),
    ⟨uniformSineFeatureBoxCoordinateUnitInterval,
      Algebra.subset_adjoin (Set.mem_singleton _), rfl⟩, ?_⟩
  intro hcoordinate
  apply hxy
  apply Subtype.ext
  exact strictMonoOn_uniformSineFeatureBoxCoordinate.injOn x.property y.property hcoordinate

/-- Every continuous source function is uniformly approximated by polynomials
in the literal compact-box `L²` coordinate. -/
theorem exists_mem_uniformSineFeatureBoxCoordinateUnitInterval_adjoin_near
    (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ g : Algebra.adjoin ℝ
        ({uniformSineFeatureBoxCoordinateUnitInterval} : Set C(Set.Icc (-1 : ℝ) 1, ℝ)),
      ‖(g : C(Set.Icc (-1 : ℝ) 1, ℝ)) - f‖ < epsilon := by
  exact ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
    (Algebra.adjoin ℝ
      ({uniformSineFeatureBoxCoordinateUnitInterval} : Set C(Set.Icc (-1 : ℝ) 1, ℝ)))
    uniformSineFeatureBoxCoordinateUnitInterval_adjoin_separatesPoints f epsilon hepsilon

end

end MMNNTrain
