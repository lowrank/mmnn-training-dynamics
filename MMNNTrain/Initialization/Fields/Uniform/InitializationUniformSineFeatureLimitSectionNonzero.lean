import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureHilbertIdentity
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineChordSeparation
import MMNNTrain.Model.Initialization.InitializationRawSupport

/-!
Nontriviality of limiting sine-feature point and off-diagonal chord sections.

These are the algebraic nonzero inputs for the later analytic zero-set
argument.  The diagonal divided-difference section is treated separately.
-/

namespace MMNNTrain

open Filter MeasureTheory Set

noncomputable section

private instance : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
  rw [normalizedIntervalMeasure_univ]
  norm_num⟩

private instance : IsProbabilityMeasure normalizedIntervalMeasure := ⟨by
  rw [normalizedIntervalMeasure_univ]⟩

/-- The limiting sine-feature inner product is symmetric. -/
theorem uniformSineFeatureInner_comm (x y : ℝ) :
    uniformSineFeatureInner x y = uniformSineFeatureInner y x := by
  unfold uniformSineFeatureInner
  apply integral_congr_ae
  filter_upwards with u
  ring

/-- Its diagonal is the squared feature norm. -/
theorem uniformSineFeatureInner_self (x : ℝ) :
    uniformSineFeatureInner x x = uniformSineFeatureNormSq x := by
  unfold uniformSineFeatureInner uniformSineFeatureNormSq
  apply integral_congr_ae
  filter_upwards with u
  ring

/-- Every limiting sine feature has strictly positive squared norm. -/
theorem uniformSineFeatureNormSq_pos (x : ℝ) :
    0 < uniformSineFeatureNormSq x := by
  let μ : Measure (Fin 2 → ℝ) := Measure.pi (fun _ : Fin 2 ↦ normalizedIntervalMeasure)
  let F : (Fin 2 → ℝ) → ℝ := fun u ↦ Real.sin (u 0 * x + u 1) ^ 2
  let u₀ : Fin 2 → ℝ := fun q ↦ if q = 0 then 0 else 1 / 2
  let _ : IsFiniteMeasure μ := by
    dsimp only [μ]
    infer_instance
  have hFcont : Continuous F := by
    dsimp only [F]
    fun_prop
  have hFint : Integrable F μ := by
    refine Integrable.of_bound hFcont.aestronglyMeasurable 1 ?_
    filter_upwards with u
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    simpa only [one_pow] using
      (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr (Real.abs_sin_le_one _)
  have hu₀ : u₀ ∈ μ.support := by
    dsimp only [μ]
    apply mem_support_pi_of_mem_support
    intro q
    apply mem_support_normalizedIntervalMeasure
    fin_cases q <;> norm_num [u₀]
  have hFu₀ : F u₀ ≠ 0 := by
    have hsin : 0 < Real.sin (1 / 2 : ℝ) :=
      Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by nlinarith [Real.pi_gt_three])
    dsimp only [F, u₀]
    norm_num
    exact hsin.ne'
  have hsupport : 0 < μ (Function.support F) := by
    rw [Measure.support_eq_forall_isOpen] at hu₀
    exact hu₀ (Function.support F) (by simpa only [Function.mem_support] using hFu₀)
      hFcont.isOpen_support
  have hpositive : 0 < ∫ u, F u ∂μ :=
    (integral_pos_iff_support_of_nonneg (fun u ↦ sq_nonneg _) hFint).mpr hsupport
  simpa only [uniformSineFeatureNormSq, μ, F] using hpositive

/-- The limiting point section at `x`. -/
def uniformSineFeatureLimitPointSection (x z : ℝ) : ℝ :=
  uniformSineFeatureInner x z

/-- Every limiting point section is nonzero. -/
theorem uniformSineFeatureLimitPointSection_ne_zero (x : ℝ) :
    uniformSineFeatureLimitPointSection x ≠ 0 := by
  intro hzero
  have hx := congrFun hzero x
  rw [uniformSineFeatureLimitPointSection, uniformSineFeatureInner_self] at hx
  exact (uniformSineFeatureNormSq_pos x).ne' hx

/-- The numerator of the limiting off-diagonal divided-difference section. -/
def uniformSineFeatureLimitChordDifferenceSection (x y z : ℝ) : ℝ :=
  uniformSineFeatureInner x z - uniformSineFeatureInner y z

/-- Distinct training points give a nonzero limiting chord-difference
section. -/
theorem uniformSineFeatureLimitChordDifferenceSection_ne_zero
    {x y : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hy : y ∈ Set.Icc (-1 : ℝ) 1)
    (hxy : x ≠ y) :
    uniformSineFeatureLimitChordDifferenceSection x y ≠ 0 := by
  intro hzero
  have hxx := congrFun hzero x
  have hyy := congrFun hzero y
  have hmean : uniformSineChordSqMean x y = 0 := by
    rw [uniformSineChordSqMean_eq_normSq_add_normSq_sub_two_inner]
    rw [uniformSineFeatureLimitChordDifferenceSection,
      uniformSineFeatureInner_self, uniformSineFeatureInner_comm y x] at hxx
    rw [uniformSineFeatureLimitChordDifferenceSection,
      uniformSineFeatureInner_self] at hyy
    simp only [Pi.zero_apply] at hxx hyy
    linarith
  exact hxy ((uniformSineChordSqMean_eq_zero_iff_of_mem_unitInterval hx hy).mp hmean)

end

end MMNNTrain
