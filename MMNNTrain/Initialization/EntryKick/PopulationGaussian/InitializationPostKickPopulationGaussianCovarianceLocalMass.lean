import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianCovarianceShellLocalization
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Exact local mass of the post-kick tangent Gaussian

The population-parametrix proof linearizes the post-kick hidden curve at a source point.
The resulting Gaussian has an explicit one-dimensional mass.  This file records that
mass, its reciprocal normalization, and the concrete nonvanishing supplied by the
uniform compactified-chord lower event.

This is the exact local term in the manuscript parametrix.  Comparing the nonlinear
kernel with this tangent Gaussian is deliberately left to the subsequent Taylor-error
module.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The tangent Gaussian appearing after the manuscript substitution
`y = x + u / Lambda`. -/
def postKickPopulationTangentGaussianKernel
    {r : ℕ} (scale : ℝ) (tangent : EuclideanSpace ℝ (Fin r)) (u : ℝ) : ℝ :=
  Real.exp (-(‖tangent‖ ^ 2 / (6 * (r : ℝ) * scale ^ 2)) * u ^ 2)

/-- One quarter of the full tangent-Gaussian mass.  The factor `1/4` is the
product of the phase average `1/2` and normalized interval density `dx/2`. -/
def postKickPopulationTangentGaussianLocalMass
    {r : ℕ} (scale : ℝ) (tangent : EuclideanSpace ℝ (Fin r)) : ℝ :=
  (1 / 4 : ℝ) *
    Real.sqrt (Real.pi / (‖tangent‖ ^ 2 / (6 * (r : ℝ) * scale ^ 2)))

/-- The exact Gaussian integral underlying the local mass. -/
theorem integral_postKickPopulationTangentGaussianKernel
    {r : ℕ} (scale : ℝ) (tangent : EuclideanSpace ℝ (Fin r)) :
    (∫ u : ℝ, postKickPopulationTangentGaussianKernel scale tangent u) =
      Real.sqrt (Real.pi / (‖tangent‖ ^ 2 / (6 * (r : ℝ) * scale ^ 2))) := by
  unfold postKickPopulationTangentGaussianKernel
  exact integral_gaussian (‖tangent‖ ^ 2 / (6 * (r : ℝ) * scale ^ 2))

/-- The manuscript's factor `1/4` turns the full Gaussian integral into the
defined local mass. -/
theorem one_fourth_mul_integral_postKickPopulationTangentGaussianKernel
    {r : ℕ} (scale : ℝ) (tangent : EuclideanSpace ℝ (Fin r)) :
    (1 / 4 : ℝ) *
        (∫ u : ℝ, postKickPopulationTangentGaussianKernel scale tangent u) =
      postKickPopulationTangentGaussianLocalMass scale tangent := by
  rw [integral_postKickPopulationTangentGaussianKernel]
  rfl

theorem postKickPopulationTangentGaussianLocalMass_pos
    {r : ℕ} (hr : r ≠ 0) {scale : ℝ} (hscale : scale ≠ 0)
    {tangent : EuclideanSpace ℝ (Fin r)}
    (htangent : tangent ≠ 0) :
    0 < postKickPopulationTangentGaussianLocalMass scale tangent := by
  unfold postKickPopulationTangentGaussianLocalMass
  have hrPos : 0 < (r : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hr
  have htangentNorm : 0 < ‖tangent‖ := norm_pos_iff.mpr htangent
  positivity

/-- Multiplication by the reciprocal local mass exactly inverts the linearized
population covariance. -/
theorem postKickPopulationTangentGaussianLocalMass_inv_normalizes
    {r : ℕ} (hr : r ≠ 0) {scale : ℝ} (hscale : scale ≠ 0)
    {tangent : EuclideanSpace ℝ (Fin r)}
    (htangent : tangent ≠ 0) :
    (postKickPopulationTangentGaussianLocalMass scale tangent)⁻¹ *
        ((1 / 4 : ℝ) *
          (∫ u : ℝ, postKickPopulationTangentGaussianKernel scale tangent u)) = 1 := by
  rw [one_fourth_mul_integral_postKickPopulationTangentGaussianKernel]
  exact inv_mul_cancel₀
    (ne_of_gt (postKickPopulationTangentGaussianLocalMass_pos hr hscale htangent))

/-- The literal tangent of the post-first-kick hidden curve, represented by
the diagonal chart of its compactified divided difference. -/
def initializationPostFirstKickTangentVector
    {n r : ℕ} (target : RealTrigPolynomial) (expansion : ℝ)
    (z : InitializationCoordinate n r → ℝ) (x : ℝ) :
    EuclideanSpace ℝ (Fin r) :=
  hiddenCurveCompactifiedDividedDifferenceEuclideanVector
    (decodeInitialization z).1
    (simultaneousStep (decodeInitialization z).2
      (populationGradient (decodeInitialization z).1
        (decodeInitialization z).2 target.eval)
      (etaKick n r expansion)) x x

/-- The compactified-chord lower event controls the literal tangent at every
point of the physical source interval. -/
theorem norm_initializationPostFirstKickTangentVector_ge_of_mem_uniformChordLower
    {n r : ℕ} {target : RealTrigPolynomial} {expansion lower : ℝ}
    (hlower : 0 ≤ lower) {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    Real.sqrt lower ≤
      ‖initializationPostFirstKickTangentVector target expansion z x‖ := by
  let k : CompactifiedChordEndpoint := ⟨(x, x), hx, hx⟩
  simpa only [initializationPostFirstKickTangentVector, k] using
    norm_hiddenCurveCompactifiedDividedDifference_ge_of_mem_postKickUniform
      hlower hz k

/-- A strictly positive shell lower bound makes every literal post-kick
tangent nonzero. -/
theorem initializationPostFirstKickTangentVector_ne_zero_of_mem_uniformChordLower
    {n r : ℕ} {target : RealTrigPolynomial} {expansion lower : ℝ}
    (hlower : 0 < lower) {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    initializationPostFirstKickTangentVector target expansion z x ≠ 0 := by
  intro hzero
  have hnorm :=
    norm_initializationPostFirstKickTangentVector_ge_of_mem_uniformChordLower
      hlower.le hz hx
  rw [hzero, norm_zero] at hnorm
  exact (not_le_of_gt (Real.sqrt_pos.2 hlower)) hnorm

/-- Concrete local-mass normalization for the literal post-kick tangent. -/
theorem initializationPostFirstKickTangentLocalMass_inv_normalizes
    {n r : ℕ} (hr : r ≠ 0) {target : RealTrigPolynomial}
    {expansion lower scale : ℝ} (hlower : 0 < lower) (hscale : scale ≠ 0)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    (postKickPopulationTangentGaussianLocalMass scale
      (initializationPostFirstKickTangentVector target expansion z x))⁻¹ *
        ((1 / 4 : ℝ) * (∫ u : ℝ,
          postKickPopulationTangentGaussianKernel scale
            (initializationPostFirstKickTangentVector target expansion z x) u)) = 1 := by
  exact postKickPopulationTangentGaussianLocalMass_inv_normalizes hr hscale
    (initializationPostFirstKickTangentVector_ne_zero_of_mem_uniformChordLower
      hlower hz hx)

end

end MMNNTrain
