import MMNNTrain.Initialization.Fields.Uniform.InitializationLimitSineFeatureSeparation
import MMNNTrain.Model.Initialization.InitializationRawSupport
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformFixedBlockHiddenChordProfileMean

/-!
Strict separation for the common uniform-block sine-chord profile.

The frequency/phase product law charges a neighbourhood of the interior
frequency--zero-phase witness.  At that witness, the squared chord is nonzero
for distinct source points in the training interval.  Positivity of the
integral follows from continuity and the measure-theoretic support lemma.
-/

namespace MMNNTrain

open Filter MeasureTheory ProbabilityTheory Set

noncomputable section

private instance : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
  rw [normalizedIntervalMeasure_univ]
  norm_num⟩

private instance : IsProbabilityMeasure normalizedIntervalMeasure := ⟨by
  rw [normalizedIntervalMeasure_univ]
  ⟩

/-- Distinct source points have a strictly positive common squared
sine-chord mean under the two-coordinate uniform initialization law. -/
theorem uniformSineChordSqMean_pos_of_ne_of_mem_unitInterval {x y : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hy : y ∈ Set.Icc (-1 : ℝ) 1) (hxy : x ≠ y) :
    0 < uniformSineChordSqMean x y := by
  let μ : Measure (Fin 2 → ℝ) := Measure.pi (fun _ : Fin 2 ↦ normalizedIntervalMeasure)
  let F : (Fin 2 → ℝ) → ℝ := fun u ↦
    (Real.sin (u 0 * x + u 1) - Real.sin (u 0 * y + u 1)) ^ 2
  let u : Fin 2 → ℝ := fun q ↦ if q = 0 then 1 / 2 else 0
  let _ : IsFiniteMeasure μ := by
    dsimp only [μ]
    infer_instance
  have hFcont : Continuous F := by
    dsimp only [F]
    fun_prop
  have hFmeas : AEStronglyMeasurable F μ := hFcont.measurable.aestronglyMeasurable
  have hFintegrable : Integrable F μ := by
    refine Integrable.of_bound hFmeas 4 ?_
    filter_upwards with v
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hbound : |Real.sin (v 0 * x + v 1) - Real.sin (v 0 * y + v 1)| ≤ 2 := by
      calc
        |Real.sin (v 0 * x + v 1) - Real.sin (v 0 * y + v 1)| ≤
            |Real.sin (v 0 * x + v 1)| + |Real.sin (v 0 * y + v 1)| :=
          calc
            |Real.sin (v 0 * x + v 1) - Real.sin (v 0 * y + v 1)| ≤
                |Real.sin (v 0 * x + v 1) - 0| +
                  |0 - Real.sin (v 0 * y + v 1)| := abs_sub_le _ 0 _
            _ = |Real.sin (v 0 * x + v 1)| +
                |Real.sin (v 0 * y + v 1)| := by simp
        _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
        _ = 2 := by norm_num
    rw [← sq_abs]
    calc
      |Real.sin (v 0 * x + v 1) - Real.sin (v 0 * y + v 1)| ^ 2 ≤ (2 : ℝ) ^ 2 :=
        (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr hbound
      _ = 4 := by norm_num
  have hu_support : u ∈ μ.support := by
    dsimp only [μ]
    apply mem_support_pi_of_mem_support
    intro q
    apply mem_support_normalizedIntervalMeasure
    fin_cases q <;> norm_num [u]
  have hu_coord (z : ℝ) : u 0 * z + u 1 = z / 2 := by
    change (1 / 2 : ℝ) * z + 0 = z / 2
    ring
  have hFu : F u ≠ 0 := by
    apply pow_ne_zero 2
    apply sub_ne_zero.mpr
    simpa only [hu_coord x, hu_coord y] using
      (sin_half_ne_of_ne_of_mem_unitInterval hx hy hxy)
  have hsupport : 0 < μ (Function.support F) := by
    rw [Measure.support_eq_forall_isOpen] at hu_support
    exact hu_support (Function.support F) (by simpa only [Function.mem_support] using hFu)
      hFcont.isOpen_support
  have hpositive : 0 < ∫ v, F v ∂μ :=
    (MeasureTheory.integral_pos_iff_support_of_nonneg (fun v ↦ sq_nonneg _) hFintegrable).mpr
      hsupport
  simpa only [uniformSineChordSqMean, μ, F] using hpositive

/-- On the training interval, the common squared sine-chord mean vanishes
exactly on the diagonal. -/
theorem uniformSineChordSqMean_eq_zero_iff_of_mem_unitInterval {x y : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    uniformSineChordSqMean x y = 0 ↔ x = y := by
  constructor
  · intro hmean
    by_contra hxy
    exact (ne_of_gt (uniformSineChordSqMean_pos_of_ne_of_mem_unitInterval hx hy hxy)) hmean
  · intro hxy
    subst y
    simp [uniformSineChordSqMean]

/-- The common squared sine-chord mean is symmetric in its two source
arguments. -/
theorem uniformSineChordSqMean_comm (x y : ℝ) :
    uniformSineChordSqMean x y = uniformSineChordSqMean y x := by
  unfold uniformSineChordSqMean
  apply integral_congr_ae
  filter_upwards with u
  ring

/-- The common squared sine-chord mean vanishes on the source diagonal. -/
theorem uniformSineChordSqMean_self (x : ℝ) : uniformSineChordSqMean x x = 0 := by
  simp [uniformSineChordSqMean]

end

end MMNNTrain
