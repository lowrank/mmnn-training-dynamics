import MMNNTrain.Initialization.EntryKick.Covariance.InitializationPostKickAnalyticCurveNetSafeParametrixRidge
import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianConcreteTargetParametrixCalibration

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

/-- The deterministic half-budget radius ridge covers every target,
including the constant-mode degeneration. -/
theorem quadratic_lower_on_targetL2Subspace_of_analyticCurveNet_halfBudget_radius_allTargets
    {n r d L N : ℕ} (hn : n ≠ 0) (hr : r ≠ 0) (hN : 0 < N)
    (target : RealTrigPolynomial) (expansion : ℝ)
    {B A W H step epsilon lower upper scale cutoff : ℝ}
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hstep : 0 < step) (hepsilon : 0 ≤ epsilon)
    (hlower : 0 < lower) (hupper : 0 ≤ upper) (hscale : 0 < scale)
    (hcutoff : 0 ≤ cutoff)
    (hreach : 2 * initializationPostFirstKickAnalyticTaylorCoefficientRadius
      n r B A W H target expansion ≤ step * L)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostKickAnalyticCurveNetGoodEvent
      n r d L N B A W H
        (initializationPostFirstKickAnalyticTaylorCoefficientRadius
          n r B A W H target expansion) step epsilon)
    (hzLower : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    (hzUpper : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion upper)
    (hbudget : initializationPostFirstKickTargetHardCutoffDefectConstant
        hr target expansion hlower hupper hscale hcutoff hzLower hzUpper +
      initializationPostKickAnalyticCurveNetOperatorError
          n r d L N B A W H step epsilon target expansion *
        initializationPostFirstKickTargetHardCutoffSafeParametrixNormConstant
          hr target expansion hlower hupper hscale hcutoff hzLower hzUpper ≤ 1 / 2)
    (f : Lp ℝ 2 normalizedIntervalMeasure) (hf : f ∈ target.targetL2Subspace) :
    (1 / (4 * (1 + initializationPostFirstKickTargetHardCutoffParametrixNormRadius
      r target upper) ^ 2)) * ‖f‖ ^ 2 ≤
      inner ℝ
        (normalizedOutputFeatureCovariance (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1
              (decodeInitialization z).2 target.eval)
            (etaKick n r expansion)) f) f := by
  let safeB := initializationPostFirstKickTargetHardCutoffSafeParametrixNormConstant
    hr target expansion hlower hupper hscale hcutoff hzLower hzUpper
  let radius := initializationPostFirstKickTargetHardCutoffParametrixNormRadius r target upper
  let budget := initializationPostFirstKickTargetHardCutoffDefectConstant
      hr target expansion hlower hupper hscale hcutoff hzLower hzUpper +
    initializationPostKickAnalyticCurveNetOperatorError
      n r d L N B A W H step epsilon target expansion * safeB
  have hsafe : 0 < safeB := target.initializationPostFirstKickTargetHardCutoffSafeParametrixNormConstant_pos
    hr expansion hlower hupper hscale hcutoff hzLower hzUpper
  have hnorm : safeB ≤ 1 + radius := by
    have h := target.initializationPostFirstKickTargetHardCutoffParametrixNormConstant_le_radius
      hr expansion hlower hupper hscale hcutoff hzLower hzUpper
    dsimp only [safeB, initializationPostFirstKickTargetHardCutoffSafeParametrixNormConstant,
      radius]
    linarith
  have hnum : (1 / 4 : ℝ) ≤ (1 - budget) ^ 2 := by
    change budget ≤ 1 / 2 at hbudget
    nlinarith
  have hden : safeB ^ 2 ≤ (1 + radius) ^ 2 := pow_le_pow_left₀ hsafe.le hnorm 2
  have hcoefficient : 1 / (4 * (1 + radius) ^ 2) ≤ (1 - budget) ^ 2 / safeB ^ 2 := by
    calc
      _ = (1 / 4 : ℝ) / (1 + radius) ^ 2 := by rw [div_mul_eq_div_div]
      _ ≤ (1 / 4 : ℝ) / safeB ^ 2 :=
        div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hsafe) hden
      _ ≤ (1 - budget) ^ 2 / safeB ^ 2 :=
        div_le_div_of_nonneg_right hnum (sq_nonneg _)
  have hraw := target.quadratic_lower_on_targetL2Subspace_of_analyticCurveNet_safeParametrix_allTargets
    hn hr hN expansion hB hA hW hH hstep hepsilon hlower hupper hscale hcutoff hreach
    hz hzLower hzUpper (lt_of_le_of_lt hbudget (by norm_num)) f hf
  exact (mul_le_mul_of_nonneg_right hcoefficient (sq_nonneg ‖f‖)).trans hraw

/-- A fixed half-margin makes the empirical target ridge quantitative with
a deterministic denominator, rather than a sample-dependent positive rate. -/
theorem quadratic_lower_on_targetL2Subspace_of_analyticCurveNet_halfBudget_radius
    {n r d L N : ℕ} (hn : n ≠ 0) (hr : r ≠ 0) (hN : 0 < N)
    (target : RealTrigPolynomial) (expansion : ℝ)
    {B A W H step epsilon lower upper scale cutoff : ℝ}
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hstep : 0 < step) (hepsilon : 0 ≤ epsilon)
    (hlower : 0 < lower) (hupper : 0 ≤ upper) (hscale : 0 < scale)
    (hcutoff : 0 ≤ cutoff)
    (hreach : 2 * initializationPostFirstKickAnalyticTaylorCoefficientRadius
      n r B A W H target expansion ≤ step * L)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostKickAnalyticCurveNetGoodEvent
      n r d L N B A W H
        (initializationPostFirstKickAnalyticTaylorCoefficientRadius
          n r B A W H target expansion) step epsilon)
    (hzLower : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    (hzUpper : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion upper)
    (hcenteredEnergy : 0 < target.centeredTargetL2Energy)
    (hbudget : initializationPostFirstKickTargetHardCutoffDefectConstant
        hr target expansion hlower hupper hscale hcutoff hzLower hzUpper +
      initializationPostKickAnalyticCurveNetOperatorError
          n r d L N B A W H step epsilon target expansion *
        initializationPostFirstKickTargetHardCutoffSafeParametrixNormConstant
          hr target expansion hlower hupper hscale hcutoff hzLower hzUpper ≤ 1 / 2)
    (f : Lp ℝ 2 normalizedIntervalMeasure) (hf : f ∈ target.targetL2Subspace) :
    (1 / (4 * (1 + initializationPostFirstKickTargetHardCutoffParametrixNormRadius
      r target upper) ^ 2)) * ‖f‖ ^ 2 ≤
      inner ℝ
        (normalizedOutputFeatureCovariance (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1
              (decodeInitialization z).2 target.eval) (etaKick n r expansion)) f) f := by
  clear hcenteredEnergy
  exact target.quadratic_lower_on_targetL2Subspace_of_analyticCurveNet_halfBudget_radius_allTargets
    hn hr hN expansion hB hA hW hH hstep hepsilon hlower hupper hscale hcutoff hreach
    hz hzLower hzUpper hbudget f hf

#print axioms quadratic_lower_on_targetL2Subspace_of_analyticCurveNet_halfBudget_radius_allTargets
#print axioms quadratic_lower_on_targetL2Subspace_of_analyticCurveNet_halfBudget_radius

end RealTrigPolynomial

end

end MMNNTrain
