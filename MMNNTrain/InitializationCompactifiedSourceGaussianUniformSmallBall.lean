import MMNNTrain.InitializationCompactifiedFiveUniformSmallBallNet
import MMNNTrain.InitializationCompactifiedChordResponseMesh

/-!
# Uniform small ball for the frozen-environment source-linear chord score

The source-linear term in the exact compactified score decomposition is a
Gaussian field when the non-amplitude environment is frozen. Its established
section mesh bound supplies pathwise Lipschitz control; the established fifth
singular-value theorem supplies the one-node Gaussian bound. This module
combines those results at the manuscript's `u / L` mesh scale.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real

noncomputable section

/-- A fixed-environment source-linear compactified chord field has a cubic
uniform small-ball tail on a component-norm event. No assertion about the
quadratic remainder or the random environment is made here. -/
theorem measure_sourceLinearCompactifiedChord_uniformSmallBall_le
    {n r : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (target : ℝ → ℝ) (htarget : Continuous target)
    (fixed : FixedParameters n r) (G : Set (InitializationCoordinate n r → ℝ))
    {u C R sigma : ℝ} (hu : 0 < u) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hsigma : 0 < sigma) (huL : u ≤ Real.sqrt (r : ℝ) * C * R)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (hresidual : ∀ x, |initialResidualOffset e target x| ≤ R)
    (hresponse : ∀ z ∈ G, ∀ i : Fin r,
      ‖(sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z)) (some i)‖ ≤ C)
    (hsingular : ∀ k : CompactifiedChordEndpoint,
      sigma ≤ LinearMap.singularValues
        ((Real.sqrt (1 / 3 : ℝ) •
          (sourceAmplitudeHiddenResponseSectionEuclideanPostcompose
            (initialHiddenKickResidualWeightedCompactifiedChordSectionL2
              e target fixed k.1.1 k.1.2 htarget)).comp
            (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e)).toLinearMap) 4) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ∃ k : CompactifiedChordEndpoint,
        ‖sourceAmplitudeHiddenResponseSectionEuclideanPostcompose
          (initialHiddenKickResidualWeightedCompactifiedChordSectionL2
            e target fixed k.1.1 k.1.2 htarget)
          (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z))‖ ≤ u} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) Gᶜ +
        ENNReal.ofReal (256 * (3 * (√(2 * Real.pi) * sigma)⁻¹) ^ 5 *
          (Real.sqrt (r : ℝ) * C * R) ^ 2 * u ^ 3) := by
  let P : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let f (z : InitializationCoordinate n r → ℝ) : InitialAmplitudeL2HilbertField r :=
    sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z)
  let v (k : CompactifiedChordEndpoint) : Lp ℝ 2 normalizedIntervalMeasure :=
    initialHiddenKickResidualWeightedCompactifiedChordSectionL2
      e target fixed k.1.1 k.1.2 htarget
  let Y (z : InitializationCoordinate n r → ℝ) (k : CompactifiedChordEndpoint) :
      EuclideanSpace ℝ (Fin r) := sourceAmplitudeHiddenResponseSectionEuclideanPostcompose
        (v k) (f z)
  let L : ℝ := Real.sqrt (r : ℝ) * C * R
  let alpha : ℝ := (√(2 * Real.pi) * sigma)⁻¹
  have halpha : 0 ≤ alpha := by dsimp [alpha]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hLip : ∀ z ∈ G, ∀ k l : CompactifiedChordEndpoint,
      ‖Y z k - Y z l‖ ≤
        L * (|k.1.1 - l.1.1| + |k.1.2 - l.1.2|) := by
    intro z hz k l
    have hmesh := norm_sub_sourceAmplitudeResidualWeightedCompactifiedChordResponse_le_full_mesh
      e target fixed k.1.1 k.1.2 l.1.1 l.1.2 htarget (f z)
      hC (hresponse z hz) (Nat.pos_of_ne_zero hn) hfrequency hR hresidual
    simpa only [Y, v, f, L, mul_assoc] using hmesh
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
      P {z | ‖Y z (compactifiedChordEndpointGridPoint
        (compactifiedFiveSmallBallCanonicalNet_calibration hu (by simpa only [L] using huL)).1
          i)‖ ≤ 3 * u / 2} ≤ ENNReal.ofReal ((3 * alpha) ^ 5 * u ^ 5) := by
    let k := compactifiedChordEndpointGridPoint
      (compactifiedFiveSmallBallCanonicalNet_calibration hu
        (by simpa only [L] using huL)).1 i
    obtain ⟨a, ha, hsmall⟩ :=
      exists_orthonormal_finFive_projection_smallBall_of_sourceAmplitudeHiddenResponseSection
        hn e (v k) hsigma (hsingular k) (u := 3 * u / 2)
    have hnorm : P {z | ‖Y z k‖ ≤ 3 * u / 2} ≤
        P {z | ∀ j : Fin 5, |inner ℝ (a j) (Y z k)| ≤ 3 * u / 2} := by
      apply measure_mono
      intro z hz j
      calc
        |inner ℝ (a j) (Y z k)| = ‖inner ℝ (a j) (Y z k)‖ := by
          rw [Real.norm_eq_abs]
        _ ≤ ‖a j‖ * ‖Y z k‖ := norm_inner_le_norm _ _
        _ = ‖Y z k‖ := by rw [ha.norm_eq_one, one_mul]
        _ ≤ 3 * u / 2 := hz
    change _ ≤ (ENNReal.ofReal alpha * ENNReal.ofReal (2 * (3 * u / 2))) ^ 5 at hsmall
    rw [hcharge] at hsmall
    rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at hsmall
    exact hnorm.trans (by simpa only [Y, f, v, P] using hsmall)
  have hbound := measure_compactifiedChordEndpointSmallBall_le_cubic_canonical
    P Y G hu (by simpa only [L] using huL)
      (by positivity : 0 ≤ (3 * alpha) ^ 5) hLip hnode
  simpa only [P, Y, v, f, L, alpha] using hbound

end

end MMNNTrain
