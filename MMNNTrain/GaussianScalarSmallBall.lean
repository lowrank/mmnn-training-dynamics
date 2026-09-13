import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Tactic

/-!
Explicit one-dimensional Gaussian small-ball estimates.

The result is deliberately scalar.  A later finite-dimensional argument can
apply it to independent orthogonal Gaussian coordinates after supplying its
separate covariance lower bound.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real

noncomputable section

/-- A Gaussian density whose variance is at least `s²` is bounded by the
reciprocal of `sqrt (2π) * s`, uniformly in its mean. -/
private theorem gaussianPDF_le_of_sq_le_variance
    (m x s : ℝ) (v : ℝ≥0) (hs : 0 < s) (hv : s ^ 2 ≤ (v : ℝ)) :
    gaussianPDF m v x ≤ ENNReal.ofReal ((√(2 * Real.pi) * s)⁻¹) := by
  apply ENNReal.ofReal_le_ofReal
  calc
    gaussianPDFReal m v x ≤ (√(2 * Real.pi * (v : ℝ)))⁻¹ := by
      unfold gaussianPDFReal
      have hden : 0 ≤ 2 * (v : ℝ) := mul_nonneg (by norm_num) v.coe_nonneg
      have hnon : -(x - m) ^ 2 / (2 * (v : ℝ)) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) hden
      calc
        (√(2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-(x - m) ^ 2 / (2 * (v : ℝ))) ≤
            (√(2 * Real.pi * (v : ℝ)))⁻¹ * 1 := by
          apply mul_le_mul_of_nonneg_left
          · exact Real.exp_le_one_iff.2 hnon
          · positivity
        _ = _ := mul_one _
    _ ≤ (√(2 * Real.pi) * s)⁻¹ := by
      have hvpos : 0 < (v : ℝ) := lt_of_lt_of_le (sq_pos_of_pos hs) hv
      refine (inv_le_inv₀ ?_ ?_).2 ?_
      · exact Real.sqrt_pos.2 (mul_pos (mul_pos (by norm_num) Real.pi_pos) hvpos)
      · exact mul_pos (Real.sqrt_pos.2 (mul_pos (by norm_num) Real.pi_pos)) hs
      apply (sq_le_sq₀ (by positivity) (by positivity)).mp
      calc
        (√(2 * Real.pi) * s) ^ 2 = (2 * Real.pi) * s ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
        _ ≤ (2 * Real.pi) * (v : ℝ) := mul_le_mul_of_nonneg_left hv (by positivity)
        _ = (√(2 * Real.pi * (v : ℝ))) ^ 2 := by
          rw [Real.sq_sqrt (by positivity)]

/-- A real Gaussian with variance at least `s²` assigns at most its uniform
density bound times the length of a radius-`u` interval. -/
theorem gaussianReal_closedBall_le_of_sq_le_variance
    (m s u : ℝ) (v : ℝ≥0) (hs : 0 < s) (hv : s ^ 2 ≤ (v : ℝ)) :
    gaussianReal m v (Metric.closedBall 0 u) ≤
      ENNReal.ofReal ((√(2 * Real.pi) * s)⁻¹) * ENNReal.ofReal (2 * u) := by
  have hvpos : 0 < (v : ℝ) := lt_of_lt_of_le (sq_pos_of_pos hs) hv
  have hv0 : v ≠ 0 := NNReal.coe_ne_zero.mp (ne_of_gt hvpos)
  rw [gaussianReal_apply m hv0]
  calc
    ∫⁻ x in Metric.closedBall 0 u, gaussianPDF m v x ≤
        ∫⁻ _ : ℝ in Metric.closedBall 0 u, ENNReal.ofReal ((√(2 * Real.pi) * s)⁻¹) := by
      apply setLIntegral_mono measurable_const
      intro x _
      exact gaussianPDF_le_of_sq_le_variance m x s v hs hv
    _ = ENNReal.ofReal ((√(2 * Real.pi) * s)⁻¹) * ENNReal.ofReal (2 * u) := by
      rw [setLIntegral_const, Real.volume_closedBall 0 u]

/-- The preceding scalar estimate in the customary absolute-value form. -/
theorem gaussianReal_abs_le_of_sq_le_variance
    (m s u : ℝ) (v : ℝ≥0) (hs : 0 < s) (hv : s ^ 2 ≤ (v : ℝ)) :
    gaussianReal m v {x | |x| ≤ u} ≤
      ENNReal.ofReal ((√(2 * Real.pi) * s)⁻¹) * ENNReal.ofReal (2 * u) := by
  have hset : {x : ℝ | |x| ≤ u} = Metric.closedBall 0 u := by
    ext x
    simp [Metric.mem_closedBall]
  rw [hset]
  exact gaussianReal_closedBall_le_of_sq_le_variance m s u v hs hv

/-- A scalar Gaussian random variable inherits the explicit absolute-value
small-ball estimate from its variance lower bound. -/
theorem measure_abs_le_of_hasGaussianLaw_of_sq_le_variance
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hGaussian : HasGaussianLaw X P) {s u : ℝ} (hs : 0 < s)
    (hvariance : s ^ 2 ≤ Var[X; P]) :
    P {ω | |X ω| ≤ u} ≤
      ENNReal.ofReal ((√(2 * Real.pi) * s)⁻¹) * ENNReal.ofReal (2 * u) := by
  have hset : MeasurableSet {x : ℝ | |x| ≤ u} :=
    measurableSet_le continuous_abs.measurable measurable_const
  have hvariance_nonneg : 0 ≤ Var[X; P] := variance_nonneg _ _
  have hvariance_toNNReal : s ^ 2 ≤ (Var[X; P].toNNReal : ℝ) := by
    rw [Real.coe_toNNReal (Var[X; P]) hvariance_nonneg]
    exact hvariance
  calc
    P {ω | |X ω| ≤ u} = P.map X {x | |x| ≤ u} := by
      symm
      exact Measure.map_apply_of_aemeasurable hGaussian.aemeasurable hset
    _ = gaussianReal P[X] Var[X; P].toNNReal {x | |x| ≤ u} := by
      rw [hGaussian.map_eq_gaussianReal]
    _ ≤ ENNReal.ofReal ((√(2 * Real.pi) * s)⁻¹) * ENNReal.ofReal (2 * u) :=
      gaussianReal_abs_le_of_sq_le_variance P[X] s u Var[X; P].toNNReal hs hvariance_toNNReal

end

end MMNNTrain
