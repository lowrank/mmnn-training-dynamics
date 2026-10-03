import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianInitializedHardCutoffL2

/-!
# L2 norm conversion for the initialized hard-cutoff parametrix defect

This module converts a normalized integral-of-square estimate into the
concrete `Lp ℝ 2 normalizedIntervalMeasure` norm bound used by the population
parametrix argument.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- For a real `L²` function, a bound on its integral of squares gives the
corresponding norm bound on its canonical `Lp` representative. -/
theorem norm_toLp_le_of_integral_sq_le
    {μ : Measure ℝ} {f : ℝ → ℝ} (hf : MemLp f 2 μ)
    {ε : ℝ} (hε : 0 ≤ ε) (hsq : (∫ x, f x ^ 2 ∂μ) ≤ ε ^ 2) :
    ‖hf.toLp f‖ ≤ ε := by
  have hnormSq : ‖hf.toLp f‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx, Real.inner_apply]
    ring
  apply (sq_le_sq₀ (norm_nonneg _) hε).mp
  rw [hnormSq]
  exact hsq

/-- The concrete initialized affine hard-cutoff parametrix defect as an
element of normalized source `L²`. -/
def initializationPostFirstKickAffineTargetHardCutoffDefectL2
    {n r : ℕ} (hr : r ≠ 0) (target : RealTrigPolynomial)
    (expansion : ℝ) {lower upper scale a b d : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper) (hscale : 0 < scale)
    (hd : 0 ≤ d) {z : InitializationCoordinate n r → ℝ}
    (hzLower : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    (hzUpper : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion upper) :
    Lp ℝ 2 normalizedIntervalMeasure :=
  (initializationPostFirstKick_affineTargetHardCutoffDefect_memLpTwo
    hr target expansion hlower hupper hscale hd hzLower hzUpper).toLp
      (postKickPopulationParametrixDefect r
        (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)
        (fun x ↦ a + b * target.eval x)
        (postKickPopulationGaussianHardCutoffCandidate d scale
          (initializationPostFirstKickTangentVector target expansion z)
          (fun x ↦ a + b * target.eval x)))

/-- The concrete defect `L²` element has the literal pointwise defect as an
almost-everywhere representative. -/
theorem initializationPostFirstKickAffineTargetHardCutoffDefectL2_coeFn_ae
    {n r : ℕ} (hr : r ≠ 0) (target : RealTrigPolynomial)
    (expansion : ℝ) {lower upper scale a b d : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper) (hscale : 0 < scale)
    (hd : 0 ≤ d) {z : InitializationCoordinate n r → ℝ}
    (hzLower : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    (hzUpper : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion upper) :
    initializationPostFirstKickAffineTargetHardCutoffDefectL2
        (a := a) (b := b)
        hr target expansion hlower hupper hscale hd hzLower hzUpper
      =ᵐ[normalizedIntervalMeasure]
        postKickPopulationParametrixDefect r
          (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)
          (fun x ↦ a + b * target.eval x)
          (postKickPopulationGaussianHardCutoffCandidate d scale
            (initializationPostFirstKickTangentVector target expansion z)
            (fun x ↦ a + b * target.eval x)) := by
  unfold initializationPostFirstKickAffineTargetHardCutoffDefectL2
  exact (initializationPostFirstKick_affineTargetHardCutoffDefect_memLpTwo
    hr target expansion hlower hupper hscale hd hzLower hzUpper).coeFn_toLp

/-- A normalized integral-of-square estimate for the literal initialized
hard-cutoff defect is exactly an `Lp ℝ 2` norm estimate. -/
theorem norm_initializationPostFirstKickAffineTargetHardCutoffDefectL2_le_of_integral_sq_le
    {n r : ℕ} (hr : r ≠ 0) (target : RealTrigPolynomial)
    (expansion : ℝ) {lower upper scale a b d ε : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper) (hscale : 0 < scale)
    (hd : 0 ≤ d) {z : InitializationCoordinate n r → ℝ}
    (hzLower : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    (hzUpper : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion upper)
    (hε : 0 ≤ ε)
    (hsq :
      (∫ x, (postKickPopulationParametrixDefect r
        (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)
        (fun y ↦ a + b * target.eval y)
        (postKickPopulationGaussianHardCutoffCandidate d scale
          (initializationPostFirstKickTangentVector target expansion z)
          (fun y ↦ a + b * target.eval y)) x) ^ 2
          ∂normalizedIntervalMeasure) ≤ ε ^ 2) :
    ‖initializationPostFirstKickAffineTargetHardCutoffDefectL2
      (a := a) (b := b)
      hr target expansion hlower hupper hscale hd hzLower hzUpper‖ ≤ ε := by
  unfold initializationPostFirstKickAffineTargetHardCutoffDefectL2
  exact norm_toLp_le_of_integral_sq_le
    (initializationPostFirstKick_affineTargetHardCutoffDefect_memLpTwo
      hr target expansion hlower hupper hscale hd hzLower hzUpper)
    hε hsq

end

end MMNNTrain
