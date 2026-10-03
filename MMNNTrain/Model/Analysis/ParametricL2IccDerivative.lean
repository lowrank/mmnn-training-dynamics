import MMNNTrain.Model.Analysis.ParametricL2Icc
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Differentiating compact-source fields after the `L²` lift

The compact-source lift factors through a bounded linear map from continuous
functions on `[-1,1]` to normalized source `L²`.  Consequently a uniform
derivative of the continuous-map-valued field passes to `L²` with no loss of
dimension or constant.  The uniform derivative hypothesis must be proved
from the concrete jointly smooth field in applications.
-/

namespace MMNNTrain

open MeasureTheory
open scoped Topology

noncomputable section

/-- A derivative in the uniform norm on the compact source interval passes
through the canonical linear map into normalized `L²`. -/
theorem hasDerivAt_parametricL2Icc_of_hasDerivAt_sourceIccContinuousMap
    (F D : ℝ × Set.Icc (-1 : ℝ) 1 → ℝ)
    (hF : Continuous F) (hD : Continuous D) (y : ℝ)
    (hderiv : HasDerivAt (sourceIccContinuousMap F hF)
      (sourceIccContinuousMap D hD y) y) :
    HasDerivAt (parametricL2Icc F hF) (parametricL2Icc D hD y) y := by
  convert
    ((sourceIccL2LinearMap.hasFDerivAt
      (x := sourceIccContinuousMap F hF y)).comp_hasDerivAt y hderiv) using 1
  all_goals rfl

/-- The same transfer in the difference-quotient form: convergence in the
uniform norm of continuous source sections is sufficient for convergence
and differentiability in normalized `L²`. -/
theorem hasDerivAt_parametricL2Icc_of_uniform_slope
    (F D : ℝ × Set.Icc (-1 : ℝ) 1 → ℝ)
    (hF : Continuous F) (hD : Continuous D) (y : ℝ)
    (huniform : Filter.Tendsto (slope (sourceIccContinuousMap F hF) y)
      (𝓝[≠] y) (𝓝 (sourceIccContinuousMap D hD y))) :
    HasDerivAt (parametricL2Icc F hF) (parametricL2Icc D hD y) y := by
  exact hasDerivAt_parametricL2Icc_of_hasDerivAt_sourceIccContinuousMap
    F D hF hD y (hasDerivAt_iff_tendsto_slope.mpr huniform)

/-- A pointwise formulation of uniform difference-quotient convergence.
The quantifier over source points is inside the eventual quantifier, so the
radius in the chart parameter is independent of the source point. -/
theorem hasDerivAt_parametricL2Icc_of_uniform_pointwise_slope
    (F D : ℝ × Set.Icc (-1 : ℝ) 1 → ℝ)
    (hF : Continuous F) (hD : Continuous D) (y : ℝ)
    (huniform : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ z in 𝓝[≠] y, ∀ x : Set.Icc (-1 : ℝ) 1,
        ‖slope (sourceIccContinuousMap F hF) y z x - D (y, x)‖ < ε) :
    HasDerivAt (parametricL2Icc F hF) (parametricL2Icc D hD y) y := by
  apply hasDerivAt_parametricL2Icc_of_uniform_slope F D hF hD y
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  filter_upwards [huniform ε hε] with z hz
  rw [dist_eq_norm]
  apply (ContinuousMap.norm_lt_iff _ hε).mpr
  intro x
  simpa only [ContinuousMap.sub_apply, sourceIccContinuousMap_apply] using hz x

/-- A concrete sufficient condition for differentiating the normalized
`L²` lift: scalar parameter derivatives exist at every source point and
vary uniformly in the source point near the parameter value. -/
theorem hasDerivAt_sourceIccContinuousMap_of_uniform_partial_derivative
    (F D : ℝ × Set.Icc (-1 : ℝ) 1 → ℝ)
    (hF : Continuous F) (hD : Continuous D) (y : ℝ)
    (hpartial : ∀ t x, HasDerivAt (fun s ↦ F (s, x)) (D (t, x)) t)
    (huniform : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ t, t ∈ Metric.ball y δ → ∀ x, ‖D (t, x) - D (y, x)‖ < ε) :
    HasDerivAt (sourceIccContinuousMap F hF) (sourceIccContinuousMap D hD y) y := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hDclose⟩ := huniform (ε / 2) (by positivity)
  have hball : ∀ᶠ z in 𝓝[≠] y, z ∈ Metric.ball y δ :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (Metric.ball_mem_nhds y hδ)
  filter_upwards [hball, self_mem_nhdsWithin] with z hz hne
  rw [dist_eq_norm]
  apply (ContinuousMap.norm_lt_iff _ hε).mpr
  intro x
  let G : ℝ → ℝ := fun t ↦ F (t, x) - t * D (y, x)
  have hGderiv (t : ℝ) : HasDerivAt G (D (t, x) - D (y, x)) t := by
    convert (hpartial t x).sub ((hasDerivAt_id t).mul_const (D (y, x))) using 1
    all_goals first | rfl | simp
  have hbound (t : ℝ) (ht : t ∈ Metric.ball y δ) :
      ‖deriv G t‖ ≤ ε / 2 := by
    rw [(hGderiv t).deriv]
    exact (hDclose t ht x).le
  have hmv : ‖G z - G y‖ ≤ (ε / 2) * ‖z - y‖ :=
    (convex_ball y δ).norm_image_sub_le_of_norm_deriv_le
      (fun t ht ↦ (hGderiv t).differentiableAt) hbound
      (Metric.mem_ball_self hδ) hz
  have hzy : z ≠ y := by simpa using hne
  have hslope : slope (fun t ↦ F (t, x)) y z - D (y, x) =
      (G z - G y) / (z - y) := by
    simp only [slope_def_module, smul_eq_mul, G]
    field_simp [sub_ne_zero.mpr hzy]
    ring
  have hnorm : ‖slope (fun t ↦ F (t, x)) y z - D (y, x)‖ ≤ ε / 2 := by
    rw [hslope, norm_div]
    exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hzy))).mpr (by
      simpa [mul_comm] using hmv)
  have hε2 : ε / 2 < ε := by linarith
  simpa only [slope_def_module, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
    sourceIccContinuousMap_apply, smul_eq_mul] using lt_of_le_of_lt hnorm hε2

/-- Joint continuity of the derivative field on parameter times compact
source automatically gives the uniform continuity needed above. -/
theorem hasDerivAt_sourceIccContinuousMap_of_joint_continuous_partial
    (F D : ℝ × Set.Icc (-1 : ℝ) 1 → ℝ)
    (hF : Continuous F) (hD : Continuous D) (y : ℝ)
    (hpartial : ∀ t x, HasDerivAt (fun s ↦ F (s, x)) (D (t, x)) t) :
    HasDerivAt (sourceIccContinuousMap F hF) (sourceIccContinuousMap D hD y) y := by
  apply hasDerivAt_sourceIccContinuousMap_of_uniform_partial_derivative
    F D hF hD y hpartial
  intro ε hε
  have hcont := (continuous_sourceIccContinuousMap D hD).continuousAt (x := y)
  obtain ⟨δ, hδ, hclose⟩ := (Metric.continuousAt_iff.mp hcont) ε hε
  refine ⟨δ, hδ, ?_⟩
  intro t ht x
  have hnorm : ‖(sourceIccContinuousMap D hD t - sourceIccContinuousMap D hD y) x‖ ≤
      ‖sourceIccContinuousMap D hD t - sourceIccContinuousMap D hD y‖ :=
    ContinuousMap.norm_coe_le_norm _ x
  have hdist : ‖sourceIccContinuousMap D hD t - sourceIccContinuousMap D hD y‖ < ε := by
    simpa only [dist_eq_norm] using hclose (by simpa only [Metric.mem_ball] using ht)
  simpa only [ContinuousMap.sub_apply, sourceIccContinuousMap_apply] using
    lt_of_le_of_lt hnorm hdist

/-- A jointly continuous scalar field with jointly continuous pointwise
parameter derivative differentiates after lifting into normalized source
`L²`. -/
theorem hasDerivAt_parametricL2Icc_of_joint_continuous_partial
    (F D : ℝ × Set.Icc (-1 : ℝ) 1 → ℝ)
    (hF : Continuous F) (hD : Continuous D) (y : ℝ)
    (hpartial : ∀ t x, HasDerivAt (fun s ↦ F (s, x)) (D (t, x)) t) :
    HasDerivAt (parametricL2Icc F hF) (parametricL2Icc D hD y) y :=
  hasDerivAt_parametricL2Icc_of_hasDerivAt_sourceIccContinuousMap F D hF hD y
    (hasDerivAt_sourceIccContinuousMap_of_joint_continuous_partial F D hF hD y hpartial)

/-- The lifted derivative agrees everywhere with the lift of the scalar
partial derivative. -/
theorem deriv_parametricL2Icc_of_joint_continuous_partial
    (F D : ℝ × Set.Icc (-1 : ℝ) 1 → ℝ)
    (hF : Continuous F) (hD : Continuous D)
    (hpartial : ∀ t x, HasDerivAt (fun s ↦ F (s, x)) (D (t, x)) t) :
    deriv (parametricL2Icc F hF) = parametricL2Icc D hD := by
  funext y
  exact (hasDerivAt_parametricL2Icc_of_joint_continuous_partial
    F D hF hD y hpartial).deriv

/-- In particular, a jointly continuous scalar field with jointly
continuous pointwise parameter derivative lifts to a `C¹` curve in source
`L²`. -/
theorem contDiff_parametricL2Icc_of_joint_continuous_partial
    (F D : ℝ × Set.Icc (-1 : ℝ) 1 → ℝ)
    (hF : Continuous F) (hD : Continuous D)
    (hpartial : ∀ t x, HasDerivAt (fun s ↦ F (s, x)) (D (t, x)) t) :
    ContDiff ℝ 1 (parametricL2Icc F hF) := by
  apply contDiff_one_iff_deriv.mpr
  constructor
  · intro y
    exact (hasDerivAt_parametricL2Icc_of_joint_continuous_partial
      F D hF hD y hpartial).differentiableAt
  · rw [deriv_parametricL2Icc_of_joint_continuous_partial F D hF hD hpartial]
    exact continuous_parametricL2Icc D hD

end

end MMNNTrain
