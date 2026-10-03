import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianInteriorDecomposition
import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianParametrixCandidateBounds
import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianParametrixCandidateMeasurability

/-!
# Interval integrability of the initialized hard-cutoff parametrix

The local-plus-tails identity asks for interval integrability on three finite
intervals.  For the initialized affine-target profile all three obligations
follow from one global measurability and boundedness statement.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped Interval

noncomputable section

/-- The literal post-first-kick hidden curve, bundled with its continuity. -/
def initializationPostFirstKickHiddenCurveContinuousMap
    {n r : ℕ} (target : RealTrigPolynomial) (expansion : ℝ)
    (z : InitializationCoordinate n r → ℝ) : C(ℝ, Fin r → ℝ) where
  toFun := hiddenCurve (decodeInitialization z).1
    (simultaneousStep (decodeInitialization z).2
      (populationGradient (decodeInitialization z).1
        (decodeInitialization z).2 target.eval)
      (etaKick n r expansion))
  continuous_toFun := by
    apply continuous_pi
    intro i
    exact continuous_hiddenCurve_apply _ _ i

@[simp] theorem initializationPostFirstKickHiddenCurveContinuousMap_apply
    {n r : ℕ} (target : RealTrigPolynomial) (expansion : ℝ)
    (z : InitializationCoordinate n r → ℝ) (x : ℝ) :
    initializationPostFirstKickHiddenCurveContinuousMap target expansion z x =
      hiddenCurve (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1
            (decodeInitialization z).2 target.eval)
          (etaKick n r expansion)) x := rfl

/-- The doubled-kernel rescaled integrand with the initialized affine-target
hard-cutoff reciprocal-mass profile. -/
def initializationPostFirstKickAffineHardCutoffRescaledIntegrand
    {n r : ℕ} (target : RealTrigPolynomial) (expansion : ℝ)
    (z : InitializationCoordinate n r → ℝ) (d scale a b x u : ℝ) : ℝ :=
  (2 * postKickPopulationGaussianCovarianceKernel r
      (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)
      x (x + u / scale)) *
    postKickPopulationGaussianHardCutoffProfile d scale
      (initializationPostFirstKickTangentVector target expansion z)
      (fun y ↦ a + b * target.eval y) (x + u / scale)

theorem measurable_initializationPostFirstKick_affineTargetHardCutoffProfile
    {n r : ℕ} (target : RealTrigPolynomial) (expansion d scale a b : ℝ)
    (z : InitializationCoordinate n r → ℝ) :
    Measurable (postKickPopulationGaussianHardCutoffProfile d scale
      (initializationPostFirstKickTangentVector target expansion z)
      (fun y ↦ a + b * target.eval y)) := by
  unfold postKickPopulationGaussianHardCutoffProfile
  exact (measurable_postKickPopulationGaussianHardCutoff d).mul
    (measurable_initializationPostFirstKick_affineTargetParametrixProfile
      target expansion scale a b z)

/-- Under the chord events, the initialized cutoff profile obeys the same
global bound as the uncut profile obeys on the physical source interval. -/
theorem abs_initializationPostFirstKick_affineTargetHardCutoffProfile_le
    {n r : ℕ} (hr : r ≠ 0) (target : RealTrigPolynomial)
    (expansion : ℝ) {lower upper scale a b d : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper) (hscale : 0 < scale)
    (hd : 0 ≤ d) {z : InitializationCoordinate n r → ℝ}
    (hzLower : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    (hzUpper : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion upper) (y : ℝ) :
    |postKickPopulationGaussianHardCutoffProfile d scale
        (initializationPostFirstKickTangentVector target expansion z)
        (fun t ↦ a + b * target.eval t) y| ≤
      4 * upper * (|a| + |b| * target.coefficientSum) /
        (Real.sqrt (6 * Real.pi * (r : ℝ)) * scale) := by
  by_cases hy : y ∈ Icc (-1 + d) (1 - d)
  · unfold postKickPopulationGaussianHardCutoffProfile
    rw [postKickPopulationGaussianHardCutoff_eq_one hy, one_mul]
    apply abs_initializationPostFirstKick_affineTargetParametrixProfile_le
      hr target expansion hlower hupper hscale hzLower hzUpper
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  · unfold postKickPopulationGaussianHardCutoffProfile
    rw [postKickPopulationGaussianHardCutoff_eq_zero hy, zero_mul, abs_zero]
    exact div_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) hupper)
        (add_nonneg (abs_nonneg a)
          (mul_nonneg (abs_nonneg b) target.coefficientSum_nonneg)))
      (mul_nonneg (Real.sqrt_nonneg _) hscale.le)

/-- The initialized rescaled doubled-kernel integrand is globally measurable. -/
theorem measurable_initializationPostFirstKickAffineHardCutoffRescaledIntegrand
    {n r : ℕ} (target : RealTrigPolynomial) (expansion : ℝ)
    (z : InitializationCoordinate n r → ℝ) (d scale a b x : ℝ) :
    Measurable (initializationPostFirstKickAffineHardCutoffRescaledIntegrand
      target expansion z d scale a b x) := by
  unfold initializationPostFirstKickAffineHardCutoffRescaledIntegrand
    postKickPopulationGaussianCovarianceKernel postKickHiddenCurveChordSq
  apply Measurable.mul
  · fun_prop
  · exact (measurable_initializationPostFirstKick_affineTargetHardCutoffProfile
      target expansion d scale a b z).comp (by fun_prop)

/-- The initialized rescaled doubled-kernel integrand has the reciprocal-mass
profile bound globally. -/
theorem abs_initializationPostFirstKickAffineHardCutoffRescaledIntegrand_le
    {n r : ℕ} (hr : r ≠ 0) (target : RealTrigPolynomial)
    (expansion : ℝ) {lower upper scale a b d x : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper) (hscale : 0 < scale)
    (hd : 0 ≤ d) {z : InitializationCoordinate n r → ℝ}
    (hzLower : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    (hzUpper : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion upper) (u : ℝ) :
    |initializationPostFirstKickAffineHardCutoffRescaledIntegrand
        target expansion z d scale a b x u| ≤
      4 * upper * (|a| + |b| * target.coefficientSum) /
        (Real.sqrt (6 * Real.pi * (r : ℝ)) * scale) := by
  let Theta := initializationPostFirstKickHiddenCurveContinuousMap
    (r := r) target expansion z
  let p := postKickPopulationGaussianHardCutoffProfile d scale
    (initializationPostFirstKickTangentVector target expansion z)
    (fun y ↦ a + b * target.eval y) (x + u / scale)
  have hp : |p| ≤ 4 * upper * (|a| + |b| * target.coefficientSum) /
      (Real.sqrt (6 * Real.pi * (r : ℝ)) * scale) :=
    abs_initializationPostFirstKick_affineTargetHardCutoffProfile_le
      hr target expansion hlower hupper hscale hd hzLower hzUpper _
  have hkernel0 : 0 ≤ postKickPopulationGaussianCovarianceKernel r Theta x
      (x + u / scale) :=
    postKickPopulationGaussianCovarianceKernel_nonneg r Theta x _
  have hkernel : 2 * postKickPopulationGaussianCovarianceKernel r Theta x
      (x + u / scale) ≤ 1 := by
    have := postKickPopulationGaussianCovarianceKernel_le_half hr Theta x
      (x + u / scale)
    linarith
  change |(2 * postKickPopulationGaussianCovarianceKernel r Theta x
      (x + u / scale)) * p| ≤ _
  rw [abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) hkernel0)]
  exact (mul_le_mul hkernel hp (abs_nonneg p) (by norm_num)).trans_eq (one_mul _)

/-- One theorem discharges interval integrability for arbitrary endpoints;
the three intervals in the local-plus-tails identity are instances. -/
theorem intervalIntegrable_initializationPostFirstKickAffineHardCutoffRescaledIntegrand
    {n r : ℕ} (hr : r ≠ 0) (target : RealTrigPolynomial)
    (expansion : ℝ) {lower upper scale a b d x s t : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper) (hscale : 0 < scale)
    (hd : 0 ≤ d) {z : InitializationCoordinate n r → ℝ}
    (hzLower : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    (hzUpper : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion upper) :
    IntervalIntegrable
      (initializationPostFirstKickAffineHardCutoffRescaledIntegrand
        target expansion z d scale a b x) volume s t := by
  rw [intervalIntegrable_iff]
  apply IntegrableOn.of_bound
    ((measure_mono uIoc_subset_uIcc).trans_lt isCompact_uIcc.measure_lt_top)
    ((measurable_initializationPostFirstKickAffineHardCutoffRescaledIntegrand
      target expansion z d scale a b x).aestronglyMeasurable.restrict)
    (4 * upper * (|a| + |b| * target.coefficientSum) /
      (Real.sqrt (6 * Real.pi * (r : ℝ)) * scale))
  filter_upwards with u
  rw [Real.norm_eq_abs]
  exact abs_initializationPostFirstKickAffineHardCutoffRescaledIntegrand_le
    hr target expansion hlower hupper hscale hd hzLower hzUpper u

/-- The three exact hypotheses needed by
`postKickPopulationGaussianCovarianceAction_hardCutoff_eq_local_add_tails`. -/
theorem initializationPostFirstKickAffineHardCutoffRescaledIntegrand_threeIntervals
    {n r : ℕ} (hr : r ≠ 0) (target : RealTrigPolynomial)
    (expansion : ℝ) {lower upper scale a b d x U : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper) (hscale : 0 < scale)
    (hd : 0 ≤ d) {z : InitializationCoordinate n r → ℝ}
    (hzLower : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    (hzUpper : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion upper) :
    IntervalIntegrable
        (initializationPostFirstKickAffineHardCutoffRescaledIntegrand
          target expansion z d scale a b x)
        volume (scale * (-1 - x)) (-U) ∧
      IntervalIntegrable
        (initializationPostFirstKickAffineHardCutoffRescaledIntegrand
          target expansion z d scale a b x) volume (-U) U ∧
      IntervalIntegrable
        (initializationPostFirstKickAffineHardCutoffRescaledIntegrand
          target expansion z d scale a b x)
        volume U (scale * (1 - x)) := by
  exact ⟨
    intervalIntegrable_initializationPostFirstKickAffineHardCutoffRescaledIntegrand
      hr target expansion hlower hupper hscale hd hzLower hzUpper,
    intervalIntegrable_initializationPostFirstKickAffineHardCutoffRescaledIntegrand
      hr target expansion hlower hupper hscale hd hzLower hzUpper,
    intervalIntegrable_initializationPostFirstKickAffineHardCutoffRescaledIntegrand
      hr target expansion hlower hupper hscale hd hzLower hzUpper⟩

end

end MMNNTrain
