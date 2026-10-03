import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianHardCutoffAction
import MMNNTrain.Initialization.Fields.Uniform.InitializationHiddenCoordinateTaylor

/-!
# Measurability of the literal population Gaussian parametrix candidate

The post-first-kick tangent is a continuous finite-dimensional derivative
curve.  Consequently its reciprocal tangent-mass profile is measurable even
at a possible zero tangent (real inversion is Borel measurable), and the
closed-interval hard cutoff preserves measurability.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The literal post-first-kick tangent is continuous as a Euclidean-valued
function of the source point. -/
theorem continuous_initializationPostFirstKickTangentVector
    {n r : ℕ} (target : RealTrigPolynomial) (expansion : ℝ)
    (z : InitializationCoordinate n r → ℝ) :
    Continuous (initializationPostFirstKickTangentVector target expansion z) := by
  let fixed := (decodeInitialization z).1
  let post := simultaneousStep (decodeInitialization z).2
    (populationGradient (decodeInitialization z).1
      (decodeInitialization z).2 target.eval)
    (etaKick n r expansion)
  have hcoordinate (i : Fin r) :
      Continuous (fun x ↦ deriv (hiddenCoordinate fixed post i) x) := by
    have hsmooth : ContDiff ℝ 2 (hiddenCoordinate fixed post i) := by
      unfold hiddenCoordinate innerFeature
      fun_prop
    exact hsmooth.continuous_deriv (by norm_num)
  unfold initializationPostFirstKickTangentVector
    hiddenCurveCompactifiedDividedDifferenceEuclideanVector
    hiddenCurveCompactifiedDividedDifference
    hiddenCoordinateCompactifiedDividedDifference
  convert (PiLp.continuous_toLp 2 (fun _ : Fin r ↦ ℝ)).comp
      (continuous_pi hcoordinate) using 1
  funext x
  congr 1
  funext i
  simp [fixed, post]

/-- Measurability of the literal post-first-kick tangent. -/
theorem measurable_initializationPostFirstKickTangentVector
    {n r : ℕ} (target : RealTrigPolynomial) (expansion : ℝ)
    (z : InitializationCoordinate n r → ℝ) :
    Measurable (initializationPostFirstKickTangentVector target expansion z) :=
  (continuous_initializationPostFirstKickTangentVector target expansion z).measurable

/-- A measurable tangent and scalar profile produce a measurable reciprocal
tangent-mass profile.  No nonvanishing premise is needed for measurability. -/
theorem measurable_postKickPopulationGaussianParametrixProfile
    {r : ℕ} (scale : ℝ) {tangent : ℝ → EuclideanSpace ℝ (Fin r)}
    {v : ℝ → ℝ} (htangent : Measurable tangent) (hv : Measurable v) :
    Measurable (postKickPopulationGaussianParametrixProfile scale tangent v) := by
  unfold postKickPopulationGaussianParametrixProfile
    postKickPopulationTangentGaussianLocalMass
  fun_prop

/-- The concrete affine trigonometric reciprocal-mass profile is measurable. -/
theorem measurable_initializationPostFirstKick_affineTargetParametrixProfile
    {n r : ℕ} (target : RealTrigPolynomial) (expansion scale a b : ℝ)
    (z : InitializationCoordinate n r → ℝ) :
    Measurable (postKickPopulationGaussianParametrixProfile scale
      (initializationPostFirstKickTangentVector target expansion z)
      (fun x ↦ a + b * target.eval x)) := by
  apply measurable_postKickPopulationGaussianParametrixProfile
  · exact measurable_initializationPostFirstKickTangentVector target expansion z
  · exact (continuous_const.add (continuous_const.mul target.continuous_eval)).measurable

/-- The concrete affine trigonometric reciprocal-mass profile is almost
everywhere strongly measurable for any source measure. -/
theorem aestronglyMeasurable_initializationPostFirstKick_affineTargetParametrixProfile
    {n r : ℕ} (target : RealTrigPolynomial) (expansion scale a b : ℝ)
    (z : InitializationCoordinate n r → ℝ) (μ : Measure ℝ) :
    AEStronglyMeasurable (postKickPopulationGaussianParametrixProfile scale
      (initializationPostFirstKickTangentVector target expansion z)
      (fun x ↦ a + b * target.eval x)) μ :=
  (measurable_initializationPostFirstKick_affineTargetParametrixProfile
    target expansion scale a b z).aestronglyMeasurable

/-- The uncut concrete affine-target parametrix candidate is measurable. -/
theorem measurable_initializationPostFirstKick_affineTargetParametrixCandidate
    {n r : ℕ} (target : RealTrigPolynomial) (expansion scale a b : ℝ)
    (z : InitializationCoordinate n r → ℝ) :
    Measurable (postKickPopulationGaussianParametrixCandidate scale
      (initializationPostFirstKickTangentVector target expansion z)
      (fun x ↦ a + b * target.eval x)) := by
  unfold postKickPopulationGaussianParametrixCandidate
  exact measurable_const.mul
    (measurable_initializationPostFirstKick_affineTargetParametrixProfile
      target expansion scale a b z)

/-- The literal hard-cutoff affine-target candidate is measurable. -/
theorem measurable_initializationPostFirstKick_affineTargetHardCutoffCandidate
    {n r : ℕ} (target : RealTrigPolynomial) (expansion d scale a b : ℝ)
    (z : InitializationCoordinate n r → ℝ) :
    Measurable (postKickPopulationGaussianHardCutoffCandidate d scale
      (initializationPostFirstKickTangentVector target expansion z)
      (fun x ↦ a + b * target.eval x)) := by
  exact measurable_postKickPopulationGaussianHardCutoffCandidate d scale _ _
    (measurable_initializationPostFirstKick_affineTargetParametrixCandidate
      target expansion scale a b z)

/-- The literal hard-cutoff affine-target candidate is almost everywhere
strongly measurable for any source measure. -/
theorem aestronglyMeasurable_initializationPostFirstKick_affineTargetHardCutoffCandidate
    {n r : ℕ} (target : RealTrigPolynomial) (expansion d scale a b : ℝ)
    (z : InitializationCoordinate n r → ℝ) (μ : Measure ℝ) :
    AEStronglyMeasurable (postKickPopulationGaussianHardCutoffCandidate d scale
      (initializationPostFirstKickTangentVector target expansion z)
      (fun x ↦ a + b * target.eval x)) μ :=
  (measurable_initializationPostFirstKick_affineTargetHardCutoffCandidate
    target expansion d scale a b z).aestronglyMeasurable

end

end MMNNTrain
