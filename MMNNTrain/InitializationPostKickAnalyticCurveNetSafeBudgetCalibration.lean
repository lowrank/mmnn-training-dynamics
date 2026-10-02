import MMNNTrain.InitializationPostKickAnalyticCurveNetSafeParametrixRidge
import MMNNTrain.InitializationPostKickPopulationGaussianConcreteTargetParametrixCalibration

/-!
# Explicit calibration of the safe analytic-net parametrix budget

The exact rank-two parametrix norm used by the ridge theorem depends on the
proofs witnessing the lower and upper chord events.  This file bounds it by a
closed scalar expression.  Together with the explicit hard-cutoff defect
radius, this reduces the safe budget to a deterministic numerical inequality.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- A closed upper bound for the two basis candidates defining the target
parametrix.  The post-kick scale cancels from this quantity. -/
def initializationPostFirstKickTargetHardCutoffParametrixNormRadius
    (r : ℕ) (target : RealTrigPolynomial) (upper : ℝ) : ℝ :=
  4 * upper / Real.sqrt (6 * Real.pi * (r : ℝ)) +
    Real.sqrt target.centeredTargetL2Energy⁻¹ *
      (4 * upper * (|target.cosine 0| + target.coefficientSum) /
        Real.sqrt (6 * Real.pi * (r : ℝ)))

private theorem norm_toLp_le_of_ae_bound_normalizedInterval
    {f : ℝ → ℝ} (hf : MemLp f 2 normalizedIntervalMeasure)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ᵐ x ∂normalizedIntervalMeasure, |f x| ≤ C) :
    ‖hf.toLp f‖ ≤ C := by
  rw [Lp.norm_toLp]
  have he : eLpNorm f 2 normalizedIntervalMeasure ≤ ENNReal.ofReal C := by
    have hraw := eLpNorm_le_of_ae_bound (p := (2 : ENNReal))
      (f := f) (C := C) (hbound.mono fun x hx ↦ by simpa [Real.norm_eq_abs] using hx)
    simpa [normalizedIntervalMeasure_univ] using hraw
  exact (ENNReal.toReal_mono (by simp) he).trans_eq (ENNReal.toReal_ofReal hC)

/-- Each literal affine hard-cutoff candidate has an `L²` norm bounded by
the same explicit pointwise radius. -/
theorem norm_initializationPostFirstKickAffineTargetHardCutoffCandidateL2_le_explicit
    {n r : ℕ} (hr : r ≠ 0) (target : RealTrigPolynomial)
    (expansion : ℝ) {lower upper scale a b cutoff : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper) (hscale : 0 < scale)
    (hcutoff : 0 ≤ cutoff) {z : InitializationCoordinate n r → ℝ}
    (hzLower : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    (hzUpper : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion upper) :
    ‖initializationPostFirstKickAffineTargetHardCutoffCandidateL2
        (a := a) (b := b)
        hr target expansion hlower hupper hscale hcutoff hzLower hzUpper‖ ≤
      4 * upper * (|a| + |b| * target.coefficientSum) /
        Real.sqrt (6 * Real.pi * (r : ℝ)) := by
  let C := 4 * upper * (|a| + |b| * target.coefficientSum) /
    Real.sqrt (6 * Real.pi * (r : ℝ))
  have hC : 0 ≤ C := by
    dsimp only [C]
    exact div_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) hupper)
        (add_nonneg (abs_nonneg a)
          (mul_nonneg (abs_nonneg b) target.coefficientSum_nonneg)))
      (Real.sqrt_nonneg _)
  unfold initializationPostFirstKickAffineTargetHardCutoffCandidateL2
  apply norm_toLp_le_of_ae_bound_normalizedInterval _ hC
  filter_upwards with y
  exact abs_postKickPopulationGaussianHardCutoffCandidate_le_of_source
    hcutoff hC (fun x hx ↦
      abs_initializationPostFirstKick_affineTargetParametrixCandidate_le
        hr target expansion hlower hupper hscale hzLower hzUpper hx) y

/-- The exact, witness-dependent rank-two norm calibration is bounded by the
closed scalar radius above. -/
theorem initializationPostFirstKickTargetHardCutoffParametrixNormConstant_le_radius
    {n r : ℕ} (hr : r ≠ 0) (target : RealTrigPolynomial)
    (expansion : ℝ) {lower upper scale cutoff : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper) (hscale : 0 < scale)
    (hcutoff : 0 ≤ cutoff) {z : InitializationCoordinate n r → ℝ}
    (hzLower : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    (hzUpper : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion upper) :
    initializationPostFirstKickTargetHardCutoffParametrixNormConstant
        hr target expansion hlower hupper hscale hcutoff hzLower hzUpper ≤
      initializationPostFirstKickTargetHardCutoffParametrixNormRadius r target upper := by
  unfold initializationPostFirstKickTargetHardCutoffParametrixNormConstant
    initializationPostFirstKickTargetHardCutoffParametrixNormRadius
  apply add_le_add
  · simpa using
      norm_initializationPostFirstKickAffineTargetHardCutoffCandidateL2_le_explicit
        hr target expansion hlower hupper hscale hcutoff hzLower hzUpper
          (a := 1) (b := 0)
  · apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    simpa using
      norm_initializationPostFirstKickAffineTargetHardCutoffCandidateL2_le_explicit
        hr target expansion hlower hupper hscale hcutoff hzLower hzUpper
          (a := -target.cosine 0) (b := 1)

/-- A convenient split of the explicit numerical budget: reserve half for
the population approximation and half for empirical/net interpolation. -/
theorem initializationPostFirstKick_explicitSafeBudget_lt_one_of_half_budgets
    {n r : ℕ} (B A W H : ℝ) (target : RealTrigPolynomial)
    (expansion lower upper scale U cutoff operatorError : ℝ)
    (hdefect :
      initializationPostFirstKickAffineHardCutoffDefectRadius n r B A W H target
          expansion lower upper scale U cutoff 1 0 +
        Real.sqrt target.centeredTargetL2Energy⁻¹ *
          initializationPostFirstKickAffineHardCutoffDefectRadius n r B A W H target
            expansion lower upper scale U cutoff (-target.cosine 0) 1 ≤ 1 / 2)
    (hoperator :
      operatorError *
        (1 + initializationPostFirstKickTargetHardCutoffParametrixNormRadius
          r target upper) < 1 / 2) :
    (initializationPostFirstKickAffineHardCutoffDefectRadius n r B A W H target
        expansion lower upper scale U cutoff 1 0 +
      Real.sqrt target.centeredTargetL2Energy⁻¹ *
        initializationPostFirstKickAffineHardCutoffDefectRadius n r B A W H target
          expansion lower upper scale U cutoff (-target.cosine 0) 1) +
      operatorError *
        (1 + initializationPostFirstKickTargetHardCutoffParametrixNormRadius
          r target upper) < 1 := by
  linarith

/-- A fully explicit scalar inequality implies the samplewise safe budget.
This is the numerical closure consumed by the analytic-net ridge theorem. -/
theorem initializationPostFirstKick_safeParametrixBudget_of_explicit
    {n r : ℕ} (hr : r ≠ 0)
    (B A W H : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H)
    (target : RealTrigPolynomial) (expansion : ℝ)
    {lower upper scale U cutoff operatorError : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper) (hscale : 0 < scale)
    (hU : 0 ≤ U) (hcutoff : 0 ≤ cutoff) (h2cutoff : 2 * cutoff ≤ 2)
    (hwindow : U / scale ≤ cutoff)
    (hzLower : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    (hzUpper : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion upper)
    (hcalibration :
      let M := 2 * Real.sqrt (r : ℝ) * ((n : ℝ) *
        postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion)
      M * (2 * (U / scale) * upper + M * (U / scale) ^ 2) ≤
        (Real.sqrt lower) ^ 2 / 2)
    (hoperatorError : 0 ≤ operatorError)
    (hexplicit :
      (initializationPostFirstKickAffineHardCutoffDefectRadius n r B A W H target
          expansion lower upper scale U cutoff 1 0 +
        Real.sqrt target.centeredTargetL2Energy⁻¹ *
          initializationPostFirstKickAffineHardCutoffDefectRadius n r B A W H target
            expansion lower upper scale U cutoff (-target.cosine 0) 1) +
        operatorError *
          (1 + initializationPostFirstKickTargetHardCutoffParametrixNormRadius
            r target upper) < 1) :
    initializationPostFirstKickTargetHardCutoffDefectConstant
          hr target expansion hlower hupper hscale hcutoff hzLower hzUpper +
        operatorError *
          initializationPostFirstKickTargetHardCutoffSafeParametrixNormConstant
            hr target expansion hlower hupper hscale hcutoff hzLower hzUpper < 1 := by
  have hdefect := target.initializationPostFirstKickTargetHardCutoffDefectConstant_le_explicit
    hr B A W H hB hA hW hH z hz expansion hlower hupper hscale hU hcutoff
      h2cutoff hwindow hzLower hzUpper hcalibration
  have hnorm := target.initializationPostFirstKickTargetHardCutoffParametrixNormConstant_le_radius
    hr expansion hlower hupper hscale hcutoff hzLower hzUpper
  unfold initializationPostFirstKickTargetHardCutoffSafeParametrixNormConstant
  nlinarith

end RealTrigPolynomial

end

end MMNNTrain
