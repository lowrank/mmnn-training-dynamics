import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianTangentProfile
import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianParametrixCandidate
import MMNNTrain.Initialization.Fields.Score.InitializationCompactifiedExactScoreUniformPostKickUpper
import MMNNTrain.Initialization.ProbabilityBounds.InitializationLossBounds

/-!
# Pointwise bounds for the population Gaussian parametrix candidate

The explicit reciprocal tangent-mass formula makes the large-scale
parametrix candidate uniformly bounded: its prefactor `scale` cancels the
reciprocal mass's `1 / scale` exactly.
-/

namespace MMNNTrain

open Set

noncomputable section

/-- Pointwise reciprocal-mass profile bound from a tangent norm cap and a
scalar profile cap. -/
theorem abs_postKickPopulationGaussianParametrixProfile_le
    {r : ℕ} (hr : r ≠ 0) {scale : ℝ} (hscale : 0 < scale)
    {tangent : ℝ → EuclideanSpace ℝ (Fin r)} {v : ℝ → ℝ}
    {y T V : ℝ} (htangent : tangent y ≠ 0)
    (hT : 0 ≤ T) (_hV : 0 ≤ V)
    (htangentNorm : ‖tangent y‖ ≤ T) (hv : |v y| ≤ V) :
    |postKickPopulationGaussianParametrixProfile scale tangent v y| ≤
      4 * T * V / (Real.sqrt (6 * Real.pi * (r : ℝ)) * scale) := by
  have hscale0 : scale ≠ 0 := ne_of_gt hscale
  have hrPos : 0 < (r : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hr
  have hden : 0 < Real.sqrt (6 * Real.pi * (r : ℝ)) * scale := by
    exact mul_pos (Real.sqrt_pos.2 (by positivity)) hscale
  unfold postKickPopulationGaussianParametrixProfile
  rw [postKickPopulationTangentGaussianLocalMass_inv_eq hr hscale0 htangent,
    abs_of_pos hscale, abs_mul,
    abs_of_nonneg (div_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) hden.le)]
  calc
    4 * ‖tangent y‖ / (Real.sqrt (6 * Real.pi * (r : ℝ)) * scale) * |v y| =
        (4 / (Real.sqrt (6 * Real.pi * (r : ℝ)) * scale)) *
          ‖tangent y‖ * |v y| := by ring
    _ ≤ (4 / (Real.sqrt (6 * Real.pi * (r : ℝ)) * scale)) * T * V := by
      gcongr
    _ = 4 * T * V / (Real.sqrt (6 * Real.pi * (r : ℝ)) * scale) := by ring

/-- The outer `scale` in the uncut parametrix candidate exactly cancels the
reciprocal tangent mass's scale denominator. -/
theorem abs_postKickPopulationGaussianParametrixCandidate_le
    {r : ℕ} (hr : r ≠ 0) {scale : ℝ} (hscale : 0 < scale)
    {tangent : ℝ → EuclideanSpace ℝ (Fin r)} {v : ℝ → ℝ}
    {y T V : ℝ} (htangent : tangent y ≠ 0)
    (hT : 0 ≤ T) (hV : 0 ≤ V)
    (htangentNorm : ‖tangent y‖ ≤ T) (hv : |v y| ≤ V) :
    |postKickPopulationGaussianParametrixCandidate scale tangent v y| ≤
      4 * T * V / Real.sqrt (6 * Real.pi * (r : ℝ)) := by
  have hprofile := abs_postKickPopulationGaussianParametrixProfile_le
    hr hscale htangent hT hV htangentNorm hv
  have hsqrt : Real.sqrt (6 * Real.pi * (r : ℝ)) ≠ 0 := by
    have hrPos : 0 < (r : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hr
    positivity
  unfold postKickPopulationGaussianParametrixCandidate
  rw [abs_mul, abs_of_pos hscale]
  calc
    scale * |postKickPopulationGaussianParametrixProfile scale tangent v y| ≤
        scale * (4 * T * V /
          (Real.sqrt (6 * Real.pi * (r : ℝ)) * scale)) :=
      mul_le_mul_of_nonneg_left hprofile hscale.le
    _ = 4 * T * V / Real.sqrt (6 * Real.pi * (r : ℝ)) := by
      field_simp [ne_of_gt hscale, hsqrt]

/-- The literal uniform upper chord event caps the diagonal tangent vector. -/
theorem norm_initializationPostFirstKickTangentVector_le_of_mem_uniformChordUpper
    {n r : ℕ} {target : RealTrigPolynomial} {expansion upper : ℝ}
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion upper)
    {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) :
    ‖initializationPostFirstKickTangentVector target expansion z y‖ ≤ upper := by
  let k : CompactifiedChordEndpoint := ⟨(y, y), hy, hy⟩
  simpa only [initializationPostFirstKickTangentVector, k] using hz k

/-- Actual lower/upper compactified-chord events give the pointwise bound for
an affine trigonometric parametrix profile. -/
theorem abs_initializationPostFirstKick_affineTargetParametrixProfile_le
    {n r : ℕ} (hr : r ≠ 0) (target : RealTrigPolynomial)
    (expansion : ℝ) {lower upper scale a b y : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper) (hscale : 0 < scale)
    {z : InitializationCoordinate n r → ℝ}
    (hzLower : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    (hzUpper : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion upper)
    (hy : y ∈ Icc (-1 : ℝ) 1) :
    |postKickPopulationGaussianParametrixProfile scale
        (initializationPostFirstKickTangentVector target expansion z)
        (fun x ↦ a + b * target.eval x) y| ≤
      4 * upper * (|a| + |b| * target.coefficientSum) /
        (Real.sqrt (6 * Real.pi * (r : ℝ)) * scale) := by
  have htangent :=
    initializationPostFirstKickTangentVector_ne_zero_of_mem_uniformChordLower
      hlower hzLower hy
  have htangentNorm :=
    norm_initializationPostFirstKickTangentVector_le_of_mem_uniformChordUpper hzUpper hy
  have hv : |a + b * target.eval y| ≤
      |a| + |b| * target.coefficientSum := by
    calc
      |a + b * target.eval y| ≤ |a| + |b * target.eval y| := abs_add_le _ _
      _ = |a| + |b| * |target.eval y| := by rw [abs_mul]
      _ ≤ |a| + |b| * target.coefficientSum := by
        gcongr
        simpa only [Real.norm_eq_abs, RealTrigPolynomial.coefficientSum] using
          target.norm_eval_le_coefficient_sum y
  exact abs_postKickPopulationGaussianParametrixProfile_le
    hr hscale htangent hupper
      (add_nonneg (abs_nonneg a)
        (mul_nonneg (abs_nonneg b) target.coefficientSum_nonneg))
      htangentNorm hv

/-- The corresponding literal affine-target candidate bound is independent
of the large post-kick scale. -/
theorem abs_initializationPostFirstKick_affineTargetParametrixCandidate_le
    {n r : ℕ} (hr : r ≠ 0) (target : RealTrigPolynomial)
    (expansion : ℝ) {lower upper scale a b y : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper) (hscale : 0 < scale)
    {z : InitializationCoordinate n r → ℝ}
    (hzLower : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    (hzUpper : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion upper)
    (hy : y ∈ Icc (-1 : ℝ) 1) :
    |postKickPopulationGaussianParametrixCandidate scale
        (initializationPostFirstKickTangentVector target expansion z)
        (fun x ↦ a + b * target.eval x) y| ≤
      4 * upper * (|a| + |b| * target.coefficientSum) /
        Real.sqrt (6 * Real.pi * (r : ℝ)) := by
  have htangent :=
    initializationPostFirstKickTangentVector_ne_zero_of_mem_uniformChordLower
      hlower hzLower hy
  have htangentNorm :=
    norm_initializationPostFirstKickTangentVector_le_of_mem_uniformChordUpper hzUpper hy
  have hv : |a + b * target.eval y| ≤
      |a| + |b| * target.coefficientSum := by
    calc
      |a + b * target.eval y| ≤ |a| + |b * target.eval y| := abs_add_le _ _
      _ = |a| + |b| * |target.eval y| := by rw [abs_mul]
      _ ≤ |a| + |b| * target.coefficientSum := by
        gcongr
        simpa only [Real.norm_eq_abs, RealTrigPolynomial.coefficientSum] using
          target.norm_eval_le_coefficient_sum y
  exact abs_postKickPopulationGaussianParametrixCandidate_le
    hr hscale htangent hupper
      (add_nonneg (abs_nonneg a)
        (mul_nonneg (abs_nonneg b) target.coefficientSum_nonneg))
      htangentNorm hv

end

end MMNNTrain
