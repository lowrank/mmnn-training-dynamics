import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureWeightContinuity
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
Uniform control of the exponential series in the sine-feature kernel.

The strictness reduction needs to expand the radial-free factor
`exp (⟪ϕ x, ϕ y⟫ / 9)`.  This module supplies the analytic control of that
scalar expansion: the feature inner product is bounded by one, and the
resulting exponential series converges uniformly on all pairs of source
points.  The still-missing step is to interchange this series with the two
source integrals and identify every resulting tensor moment.
-/

namespace MMNNTrain

open Filter MeasureTheory Set

noncomputable section

/-- Every uniform sine-feature inner product has absolute value at most one. -/
theorem abs_uniformSineFeatureInner_le_one (x y : ℝ) :
    |uniformSineFeatureInner x y| ≤ 1 := by
  let μ : Measure (Fin 2 → ℝ) := Measure.pi (fun _ : Fin 2 ↦ normalizedIntervalMeasure)
  let _ : IsProbabilityMeasure normalizedIntervalMeasure :=
    IsProbabilityMeasure.mk normalizedIntervalMeasure_univ
  let _ : IsProbabilityMeasure μ := by
    dsimp only [μ]
    infer_instance
  change |∫ u, Real.sin (u 0 * x + u 1) * Real.sin (u 0 * y + u 1) ∂μ| ≤ 1
  calc
    |∫ u, Real.sin (u 0 * x + u 1) * Real.sin (u 0 * y + u 1) ∂μ| =
        ‖∫ u, Real.sin (u 0 * x + u 1) * Real.sin (u 0 * y + u 1) ∂μ‖ :=
      (Real.norm_eq_abs _).symm
    _ ≤ 1 * μ.real Set.univ := norm_integral_le_of_norm_le_const (by
      filter_upwards with u
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_one₀ (Real.abs_sin_le_one _) (abs_nonneg _) (Real.abs_sin_le_one _))
    _ = 1 := by simp

/-- The sine-feature inner product is continuous jointly in its two source points. -/
theorem continuous_uniformSineFeatureInner :
    Continuous (fun p : ℝ × ℝ ↦ uniformSineFeatureInner p.1 p.2) := by
  let μ : Measure (Fin 2 → ℝ) := Measure.pi (fun _ : Fin 2 ↦ normalizedIntervalMeasure)
  let _ : IsFiniteMeasure μ := by
    dsimp only [μ]
    infer_instance
  change Continuous fun p : ℝ × ℝ ↦
    ∫ u, Real.sin (u 0 * p.1 + u 1) * Real.sin (u 0 * p.2 + u 1) ∂μ
  apply continuous_of_dominated (bound := fun _ ↦ (1 : ℝ))
  · intro p
    have hmeas : Measurable (fun u : Fin 2 → ℝ ↦
        Real.sin (u 0 * p.1 + u 1) * Real.sin (u 0 * p.2 + u 1)) := by
      fun_prop
    exact hmeas.aestronglyMeasurable
  · intro p
    filter_upwards with u
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_one₀ (Real.abs_sin_le_one _) (abs_nonneg _) (Real.abs_sin_le_one _)
  · exact integrable_const _
  · filter_upwards with u
    fun_prop

/-- The `m`-th scalar term in the radial-free Gaussian sine-feature expansion. -/
def uniformSineFeatureExponentialTerm (m : ℕ) (x y : ℝ) : ℝ :=
  (uniformSineFeatureInner x y / 9) ^ m / (Nat.factorial m : ℝ)

/-- Each scalar exponential-series term is continuous jointly in the two source points. -/
theorem continuous_uniformSineFeatureExponentialTerm (m : ℕ) :
    Continuous (fun p : ℝ × ℝ ↦ uniformSineFeatureExponentialTerm m p.1 p.2) := by
  unfold uniformSineFeatureExponentialTerm
  exact ((continuous_uniformSineFeatureInner.div_const 9).pow m).div_const
    (Nat.factorial m : ℝ)

/-- Each term is controlled by the factorial majorant at the fixed argument `1 / 9`. -/
theorem norm_uniformSineFeatureExponentialTerm_le (m : ℕ) (x y : ℝ) :
    ‖uniformSineFeatureExponentialTerm m x y‖ ≤
      (1 / 9 : ℝ) ^ m / (Nat.factorial m : ℝ) := by
  have hratio : |uniformSineFeatureInner x y / 9| ≤ (1 / 9 : ℝ) := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 9)]
    gcongr
    exact abs_uniformSineFeatureInner_le_one x y
  calc
    ‖uniformSineFeatureExponentialTerm m x y‖ =
        |uniformSineFeatureInner x y / 9| ^ m / (Nat.factorial m : ℝ) := by
      simp only [uniformSineFeatureExponentialTerm, Real.norm_eq_abs, abs_div, abs_pow]
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Nat.factorial m : ℝ))]
    _ ≤ (1 / 9 : ℝ) ^ m / (Nat.factorial m : ℝ) := by
      gcongr

/-- The exponential series equals the radial-free sine-feature factor pointwise. -/
theorem uniformSineFeatureExponentialTerm_hasSum (x y : ℝ) :
    HasSum (fun m ↦ uniformSineFeatureExponentialTerm m x y)
      (Real.exp (uniformSineFeatureInner x y / 9)) := by
  simpa only [uniformSineFeatureExponentialTerm, Real.exp_eq_exp_ℝ] using
    (NormedSpace.expSeries_div_hasSum_exp (uniformSineFeatureInner x y / 9))

/-- The radial-free exponential series converges uniformly on all source pairs. -/
theorem hasSumUniformlyOn_uniformSineFeatureExponentialTerm :
    HasSumUniformlyOn (fun m (p : ℝ × ℝ) ↦ uniformSineFeatureExponentialTerm m p.1 p.2)
      (fun p ↦ Real.exp (uniformSineFeatureInner p.1 p.2 / 9)) Set.univ := by
  have huniform := HasSumUniformlyOn.of_norm_le_summable
    (Real.summable_pow_div_factorial (1 / 9 : ℝ))
    (s := Set.univ)
    (fun m (p : ℝ × ℝ) _ ↦ norm_uniformSineFeatureExponentialTerm_le m p.1 p.2)
  apply huniform.congr_right
  intro p hp
  exact (uniformSineFeatureExponentialTerm_hasSum p.1 p.2).tsum_eq

end

end MMNNTrain
