import MMNNTrain.InitializationCompactifiedFiveUniformSmallBallNet
import MMNNTrain.GaussianHilbertCovarianceFiveSmallBallEigenfamily

/-!
# Gaussian five-direction small balls on the compactified chart

This joins the manuscript-scale two-dimensional chart net to the existing
five-dimensional Hilbert Gaussian small-ball theorem. The field may be shifted
by a deterministic chart-dependent center. The covariance eigenfamily and a
pathwise Lipschitz event are the remaining analytic data to instantiate.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real

noncomputable section

/-- Five Gaussian covariance directions at every chart point and a pathwise
Lipschitz bound imply the cubic uniform small-ball estimate. -/
theorem measure_compactifiedFiveGaussian_uniformSmallBall_le
    {Ω F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (μ : Measure Ω) (c : CompactifiedChordEndpoint → F)
    (Y : Ω → CompactifiedChordEndpoint → F)
    (K : CompactifiedChordEndpoint → F →ₗ[ℝ] F)
    (a : CompactifiedChordEndpoint → Fin 5 → F)
    (lambda : CompactifiedChordEndpoint → Fin 5 → ℝ)
    (G : Set Ω) {u L sigma : ℝ} (hu : 0 < u) (huL : u ≤ L) (hsigma : 0 < sigma)
    (hGaussian : ∀ k, HasGaussianLaw (fun z ↦ Y z k) μ)
    (hcovariance : ∀ k x y,
      cov[fun z ↦ inner ℝ x (Y z k), fun z ↦ inner ℝ y (Y z k); μ] =
        inner ℝ x (K k y))
    (ha : ∀ k, Orthonormal ℝ (a k))
    (ha_eigen : ∀ k i, K k (a k i) = lambda k i • a k i)
    (hlower : ∀ k i, sigma ^ 2 ≤ lambda k i)
    (hLip : ∀ z ∈ G, ∀ k l : CompactifiedChordEndpoint,
      ‖(c k + Y z k) - (c l + Y z l)‖ ≤
        L * (|k.1.1 - l.1.1| + |k.1.2 - l.1.2|)) :
    μ {z | ∃ k : CompactifiedChordEndpoint, ‖c k + Y z k‖ ≤ u} ≤
      μ Gᶜ + ENNReal.ofReal
        (256 * (3 * (√(2 * Real.pi) * sigma)⁻¹) ^ 5 * L ^ 2 * u ^ 3) := by
  let alpha : ℝ := (√(2 * Real.pi) * sigma)⁻¹
  have halpha : 0 ≤ alpha := by
    dsimp [alpha]
    positivity
  have hcharge :
      (ENNReal.ofReal alpha * ENNReal.ofReal (2 * (3 * u / 2))) ^ 5 =
        ENNReal.ofReal ((3 * alpha) ^ 5 * u ^ 5) := by
    have hpositive : 0 ≤ alpha * (3 * u) := by positivity
    convert (ENNReal.ofReal_pow hpositive 5).symm using 1
    · rw [← ENNReal.ofReal_mul halpha]
      congr 1
      ring_nf
    · congr 1
      ring
  have hnode (i : {p : ℝ × ℝ //
      p ∈ compactifiedChordEndpointGrid (Nat.ceil (8 * L / u))}) :
      μ {z | ‖c (compactifiedChordEndpointGridPoint
          (compactifiedFiveSmallBallCanonicalNet_calibration hu huL).1 i) +
        Y z (compactifiedChordEndpointGridPoint
          (compactifiedFiveSmallBallCanonicalNet_calibration hu huL).1 i)‖ ≤
            3 * u / 2} ≤ ENNReal.ofReal ((3 * alpha) ^ 5 * u ^ 5) := by
    let k := compactifiedChordEndpointGridPoint
      (compactifiedFiveSmallBallCanonicalNet_calibration hu huL).1 i
    have hsmall := measure_norm_const_add_le_of_hilbertGaussian_eigenfamily
      (c k) (hGaussian k) (K k) (hcovariance k) (a k) (ha k) (lambda k)
      (ha_eigen k) hsigma (hlower k) (u := 3 * u / 2)
    simpa only [alpha, k, hcharge] using hsmall
  have hbound := measure_compactifiedChordEndpointSmallBall_le_cubic_canonical
    μ (fun z k ↦ c k + Y z k) G hu huL
      (by positivity : 0 ≤ (3 * alpha) ^ 5) hLip hnode
  simpa only [alpha] using hbound

end

end MMNNTrain
