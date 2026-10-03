import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianInitializedHardCutoffL2
import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianLocalizedSchur

/-!
# Boundary-layer L2 bound for the initialized hard-cutoff defect

On the doubled endpoint layer the affine target is bounded by `V`, while the
population action on the hard-cutoff candidate is bounded by `C / 2`.
Consequently the squared defect contributes at most
`(V + C / 2)² * (2d)` to normalized source `L²`.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- Localized row mass bounds the hard-cutoff action, retaining the inverse
chord-scale gain needed on the endpoint layer. -/
theorem abs_initializedHardCutoffAction_le_localizedSchur
    {n r : ℕ} (hr : r ≠ 0) (target : RealTrigPolynomial)
    (expansion : ℝ) {lower upper scale a b d : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper) (hscale : 0 < scale) (hd : 0 ≤ d)
    {z : InitializationCoordinate n r → ℝ}
    (hzLower : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    (hzUpper : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion upper) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    let C := 4 * upper * (|a| + |b| * target.coefficientSum) /
      Real.sqrt (6 * Real.pi * (r : ℝ))
    |postKickPopulationGaussianCovarianceAction r
        (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)
        (postKickPopulationGaussianHardCutoffCandidate d scale
          (initializationPostFirstKickTangentVector target expansion z)
          (fun y ↦ a + b * target.eval y)) x| ≤
      C * postKickPopulationGaussianLocalizedSchurBound r lower := by
  dsimp only
  let Theta := initializationPostFirstKickHiddenCurveContinuousMap
    (r := r) target expansion z
  let C := 4 * upper * (|a| + |b| * target.coefficientSum) /
    Real.sqrt (6 * Real.pi * (r : ℝ))
  let h := postKickPopulationGaussianHardCutoffCandidate d scale
    (initializationPostFirstKickTangentVector target expansion z)
    (fun y ↦ a + b * target.eval y)
  let k (y : ℝ) := postKickPopulationGaussianCovarianceKernel r Theta x y
  have hC : 0 ≤ C := by
    dsimp [C]
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hupper)
      (add_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) target.coefficientSum_nonneg)))
      (Real.sqrt_nonneg _)
  have hcand : ∀ y ∈ Icc (-1 : ℝ) 1,
      |postKickPopulationGaussianParametrixCandidate scale
        (initializationPostFirstKickTangentVector target expansion z)
        (fun y ↦ a + b * target.eval y) y| ≤ C := by
    intro y hy
    exact abs_initializationPostFirstKick_affineTargetParametrixCandidate_le
      hr target expansion hlower hupper hscale hzLower hzUpper hy
  have hmeas := measurable_initializationPostFirstKick_affineTargetParametrixCandidate
    target expansion scale a b z
  have hh : Integrable h normalizedIntervalMeasure :=
    (postKickPopulationGaussianHardCutoffCandidate_memLpTwo hd hC hmeas hcand).integrable
      (by norm_num)
  have hkmeas : AEStronglyMeasurable k normalizedIntervalMeasure :=
    (show Continuous k by
      dsimp [k, postKickPopulationGaussianCovarianceKernel, postKickHiddenCurveChordSq]
      fun_prop).aestronglyMeasurable
  have hkbound : ∀ y, ‖k y‖ ≤ (1 / 2 : ℝ) := by
    intro y
    rw [Real.norm_eq_abs, abs_of_nonneg
      (postKickPopulationGaussianCovarianceKernel_nonneg r Theta x y)]
    exact postKickPopulationGaussianCovarianceKernel_le_half hr Theta x y
  have hk : Integrable k normalizedIntervalMeasure :=
    Integrable.of_bound hkmeas (1 / 2) (ae_of_all _ hkbound)
  have hkh : Integrable (fun y ↦ k y * h y) normalizedIntervalMeasure :=
    hh.bdd_mul hkmeas (ae_of_all _ hkbound)
  have habs : Integrable (fun y ↦ |k y * h y|) normalizedIntervalMeasure := by
    simpa only [Real.norm_eq_abs] using hkh.norm
  calc
    _ ≤ ∫ y, |k y * h y| ∂normalizedIntervalMeasure := abs_integral_le_integral_abs
    _ ≤ ∫ y, C * k y ∂normalizedIntervalMeasure := by
      apply integral_mono habs (hk.const_mul C)
      intro y
      change |k y * h y| ≤ C * k y
      rw [abs_mul, abs_of_nonneg
        (postKickPopulationGaussianCovarianceKernel_nonneg r Theta x y)]
      have hhbound : |h y| ≤ C :=
        abs_postKickPopulationGaussianHardCutoffCandidate_le_of_source hd hC hcand y
      nlinarith [postKickPopulationGaussianCovarianceKernel_nonneg r Theta x y]
    _ = C * ∫ y, k y ∂normalizedIntervalMeasure := integral_const_mul _ _
    _ ≤ C * postKickPopulationGaussianLocalizedSchurBound r lower :=
      mul_le_mul_of_nonneg_left
        (integral_postKickPopulationGaussianCovarianceKernel_le_localizedSchur
          hr hlower hzLower hx) hC

#print axioms abs_initializedHardCutoffAction_le_localizedSchur

/-- The endpoint layer uses localized Gaussian row mass rather than the
global half-kernel bound. This removes the spurious kick-scale loss. -/
theorem integral_sq_initializedHardCutoffBoundaryDefect_le_localizedSchur
    {n r : ℕ} (hr : r ≠ 0) (target : RealTrigPolynomial)
    (expansion : ℝ) {lower upper scale a b d : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper) (hscale : 0 < scale)
    (hd : 0 ≤ d) (h2d : 2 * d ≤ 2)
    {z : InitializationCoordinate n r → ℝ}
    (hzLower : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    (hzUpper : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion upper) :
    let V := |a| + |b| * target.coefficientSum
    let C := 4 * upper * V / Real.sqrt (6 * Real.pi * (r : ℝ))
    ∫ x, (postKickPopulationParametrixDefect r
        (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)
        (fun y ↦ a + b * target.eval y)
        (postKickPopulationGaussianHardCutoffCandidate d scale
          (initializationPostFirstKickTangentVector target expansion z)
          (fun y ↦ a + b * target.eval y)) x) ^ 2
        ∂(normalizedIntervalMeasure.restrict
          (postKickPopulationBoundaryLayer (2 * d))) ≤
      (V + C * postKickPopulationGaussianLocalizedSchurBound r lower) ^ 2 * (2 * d) := by
  dsimp only
  let V := |a| + |b| * target.coefficientSum
  let C := 4 * upper * V / Real.sqrt (6 * Real.pi * (r : ℝ))
  have hV : 0 ≤ V := add_nonneg (abs_nonneg a)
    (mul_nonneg (abs_nonneg b) target.coefficientSum_nonneg)
  have hC : 0 ≤ C := div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hupper) hV)
    (Real.sqrt_nonneg _)
  have hsource : ∀ᵐ x ∂(normalizedIntervalMeasure.restrict
      (postKickPopulationBoundaryLayer (2 * d))), x ∈ Icc (-1 : ℝ) 1 := by
    apply ae_mono Measure.restrict_le_self
    rw [normalizedIntervalMeasure]
    exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) (1 / 2 : ENNReal)
  apply integral_sq_restrict_boundaryLayer_le (by positivity) h2d
    (add_nonneg hV (mul_nonneg hC
      (postKickPopulationGaussianLocalizedSchurBound_nonneg r lower)))
  · exact (initializationPostFirstKick_affineTargetHardCutoffDefect_memLpTwo
      (a := a) (b := b) hr target expansion hlower hupper hscale hd
      hzLower hzUpper).aestronglyMeasurable.restrict
  · filter_upwards [hsource] with x hx
    have hvx : |a + b * target.eval x| ≤ V := by
      calc
        _ ≤ |a| + |b| * |target.eval x| := by
          simpa only [abs_mul] using abs_add_le a (b * target.eval x)
        _ ≤ V := by
          dsimp [V]
          gcongr
          simpa only [Real.norm_eq_abs, RealTrigPolynomial.coefficientSum] using
            target.norm_eval_le_coefficient_sum x
    have haction := abs_initializedHardCutoffAction_le_localizedSchur
      (a := a) (b := b) hr target expansion hlower hupper hscale hd hzLower hzUpper hx
    exact (abs_sub _ _).trans (add_le_add hvx haction)

#print axioms integral_sq_initializedHardCutoffBoundaryDefect_le_localizedSchur

/-- Explicit endpoint-layer contribution of the literal initialized
affine-target hard-cutoff parametrix defect. -/
theorem integral_sq_restrict_boundaryLayer_two_mul_d_initializedHardCutoffDefect_le
    {n r : ℕ} (hr : r ≠ 0) (target : RealTrigPolynomial)
    (expansion : ℝ) {lower upper scale a b d : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper) (hscale : 0 < scale)
    (hd : 0 ≤ d) (h2d : 2 * d ≤ 2)
    {z : InitializationCoordinate n r → ℝ}
    (hzLower : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    (hzUpper : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion upper) :
    let V := |a| + |b| * target.coefficientSum
    let C := 4 * upper * V / Real.sqrt (6 * Real.pi * (r : ℝ))
    ∫ x, (postKickPopulationParametrixDefect r
        (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)
        (fun y ↦ a + b * target.eval y)
        (postKickPopulationGaussianHardCutoffCandidate d scale
          (initializationPostFirstKickTangentVector target expansion z)
          (fun y ↦ a + b * target.eval y)) x) ^ 2
        ∂(normalizedIntervalMeasure.restrict
          (postKickPopulationBoundaryLayer (2 * d))) ≤
      (V + C / 2) ^ 2 * (2 * d) := by
  dsimp only
  let V := |a| + |b| * target.coefficientSum
  let C := 4 * upper * V / Real.sqrt (6 * Real.pi * (r : ℝ))
  let Theta := initializationPostFirstKickHiddenCurveContinuousMap
    (r := r) target expansion z
  let v : ℝ → ℝ := fun y ↦ a + b * target.eval y
  let h := postKickPopulationGaussianHardCutoffCandidate d scale
    (initializationPostFirstKickTangentVector target expansion z) v
  have hV : 0 ≤ V := by
    dsimp only [V]
    exact add_nonneg (abs_nonneg a)
      (mul_nonneg (abs_nonneg b) target.coefficientSum_nonneg)
  have hC : 0 ≤ C := by
    dsimp only [C]
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hupper) hV)
      (Real.sqrt_nonneg _)
  have hcandidate : ∀ y ∈ Icc (-1 : ℝ) 1,
      |postKickPopulationGaussianParametrixCandidate scale
        (initializationPostFirstKickTangentVector target expansion z) v y| ≤ C := by
    intro y hy
    exact abs_initializationPostFirstKick_affineTargetParametrixCandidate_le
      hr target expansion hlower hupper hscale hzLower hzUpper hy
  have hmeas : Measurable
      (postKickPopulationGaussianParametrixCandidate scale
        (initializationPostFirstKickTangentVector target expansion z) v) := by
    exact measurable_initializationPostFirstKick_affineTargetParametrixCandidate
      target expansion scale a b z
  have hdefectMem : MemLp
      (postKickPopulationParametrixDefect r Theta v h) 2
      normalizedIntervalMeasure := by
    exact initializationPostFirstKick_affineTargetHardCutoffDefect_memLpTwo
      hr target expansion hlower hupper hscale hd hzLower hzUpper
  apply integral_sq_restrict_boundaryLayer_le
    (mul_nonneg (by norm_num) hd) h2d
    (add_nonneg hV (div_nonneg hC (by norm_num)))
  · exact hdefectMem.aestronglyMeasurable.restrict
  · filter_upwards with x
    have hvx : |v x| ≤ V := by
      dsimp only [v, V]
      calc
        |a + b * target.eval x| ≤ |a| + |b * target.eval x| := abs_add_le _ _
        _ = |a| + |b| * |target.eval x| := by rw [abs_mul]
        _ ≤ |a| + |b| * target.coefficientSum := by
          gcongr
          simpa only [Real.norm_eq_abs, RealTrigPolynomial.coefficientSum] using
            target.norm_eval_le_coefficient_sum x
    have haction :
        |postKickPopulationGaussianCovarianceAction r Theta h x| ≤ C / 2 := by
      have hraw := abs_postKickPopulationGaussianHardCutoffAction_le
        hr Theta hd hC hmeas hcandidate x
      calc
        |postKickPopulationGaussianCovarianceAction r Theta h x| ≤
            (1 / 2 : ℝ) * C := hraw
        _ = C / 2 := by ring
    unfold postKickPopulationParametrixDefect
    exact (abs_sub (v x) (postKickPopulationGaussianCovarianceAction r Theta h x)).trans
      (add_le_add hvx haction)

end

end MMNNTrain
