import MMNNTrain.Initialization.Fields.FrozenResidual.InitializationFrozenReferenceCosineCompactifiedField
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorConditionalCosineKernelAdaptedDomination
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorConditionalCosineKernelAdaptedGram
import MMNNTrain.Initialization.Reference.InitializationCompactifiedFiveUniformSmallBallNet
import MMNNTrain.Initialization.Fields.FrozenResidual.InitializationFrozenResidualNormLogarithmicTail

/-!
# Uniform small ball for the reference-cosine-weighted residual

This is the manuscript's finite-rank replacement for the field
`Kc^(1/2) M_v residual`. The reference-cosine analysis vector has exactly
the same energy, and its chart Lipschitz bound uses the sharp residual norm
tail. The uniform kernel-adapted fifth margin remains an explicit input.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real

noncomputable section

/-- A kernel-adapted fifth margin gives the fixed-node small ball for the
finite reference-cosine analysis vector. -/
theorem measure_frozenReferenceCosineCompactifiedField_norm_le
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (target : RealTrigPolynomial) (k : CompactifiedChordEndpoint)
    {sigma u : ℝ} (hsigma : 0 < sigma)
    (hsingular : sigma ≤ LinearMap.singularValues
      (frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMap
        (n := n) (r := r) (M := M) e
        (nonAmplitudeEnvironmentCompactifiedChordSection n r k.1.1 k.1.2 e)
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r k.1.1 k.1.2 e)
        trigonometricFiveTests) 4) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ‖frozenReferenceCosineCompactifiedField n r M e target
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z) k‖ ≤ u} ≤
      (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5 := by
  let v := nonAmplitudeEnvironmentCompactifiedChordSection n r k.1.1 k.1.2 e
  let hv := continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r k.1.1 k.1.2 e
  let tests := frozenHiddenTaylorConditionalReferenceCosineRowCombinationTests
    (n := n) (r := r) (M := M) e
    (frozenHiddenTaylorConditionalCosineKernelAdaptedRowMatrix
      (n := n) (r := r) (M := M) e trigonometricFiveTests)
  have hmargin : sigma ≤ LinearMap.singularValues
      ((Real.sqrt (1 / 3 : ℝ) •
        (RealTrigPolynomial.sourceInitialAmplitudeOutputFiniteTestPostcompose tests).comp
          (frozenHiddenTaylorConditionalResidualSectionAmplitudeLinearMap
            n r M e v hv)).toLinearMap) 4 := by
    rw [← frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMap_eq_exact]
    exact hsingular
  have htest := measure_frozenHiddenTaylorConditionalResidualSectionFiniteTestField_norm_le
    hn e target.eval v target.continuous_eval hv tests hsigma hmargin (u := u)
  have hsubset :
      {z | ‖frozenReferenceCosineCompactifiedField n r M e target
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z) k‖ ≤ u} ⊆
      {z | ‖frozenHiddenTaylorConditionalResidualSectionFiniteTestField (M := M)
        e target.eval v target.continuous_eval hv tests
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ ≤ u} := by
    intro z hz
    let f := frozenHiddenTaylorConditionalResidualSectionL2 n r M e
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z)
      target.eval v target.continuous_eval hv
    have hdom := frozenHiddenTaylorConditionalCosineKernelAdaptedFiveTests_domination
      (M := M) hn e f
    have hnormSq := norm_sq_frozenReferenceCosineCompactifiedField (M := M) hn e target
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z) k
    have htestSq :
        ‖frozenHiddenTaylorConditionalResidualSectionFiniteTestField (M := M)
          e target.eval v target.continuous_eval hv tests
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ ^ 2 ≤
        ‖frozenReferenceCosineCompactifiedField n r M e target
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z) k‖ ^ 2 := by
      change ‖RealTrigPolynomial.sourceInitialAmplitudeOutputFiniteTestPostcompose tests f‖ ^ 2
        ≤ ‖frozenReferenceCosineCompactifiedField n r M e target
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z) k‖ ^ 2
      rw [hnormSq]
      exact hdom
    exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp htestSq).trans hz
  exact (measure_mono hsubset).trans htest

/-- On the sharp residual norm event, the weighted field has a cubic
uniform small-ball estimate over the two-dimensional endpoint chart. -/
theorem measure_frozenReferenceCosineCompactifiedField_uniformSmallBall_le_of_normEvent
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (he : e ∈ nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r)
    (target : RealTrigPolynomial) {u R sigma : ℝ}
    (hu : 0 < u) (huR : u ≤ R) (hsigma : 0 < sigma)
    (hsingular : ∀ k : CompactifiedChordEndpoint,
      sigma ≤ LinearMap.singularValues
        (frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMap
          (n := n) (r := r) (M := M) e
          (nonAmplitudeEnvironmentCompactifiedChordSection n r k.1.1 k.1.2 e)
          (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r k.1.1 k.1.2 e)
          trigonometricFiveTests) 4) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ∃ k : CompactifiedChordEndpoint,
        ‖frozenReferenceCosineCompactifiedField n r M e target
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z) k‖ ≤ u} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (frozenResidualUnmultipliedNormEvent n r M e target R)ᶜ +
        ENNReal.ofReal
          (256 * (3 * (√(2 * Real.pi) * sigma)⁻¹) ^ 5 * R ^ 2 * u ^ 3) := by
  let P : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let Y (z : InitializationCoordinate n r → ℝ) (k : CompactifiedChordEndpoint) :=
    frozenReferenceCosineCompactifiedField n r M e target
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z) k
  let alpha : ℝ := (√(2 * Real.pi) * sigma)⁻¹
  have halpha : 0 ≤ alpha := by dsimp [alpha]; positivity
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
      p ∈ compactifiedChordEndpointGrid (Nat.ceil (8 * R / u))}) :
      P {z | ‖Y z (compactifiedChordEndpointGridPoint
        (compactifiedFiveSmallBallCanonicalNet_calibration hu huR).1 i)‖ ≤ 3 * u / 2} ≤
        ENNReal.ofReal ((3 * alpha) ^ 5 * u ^ 5) := by
    let k := compactifiedChordEndpointGridPoint
      (compactifiedFiveSmallBallCanonicalNet_calibration hu huR).1 i
    have hpoint := measure_frozenReferenceCosineCompactifiedField_norm_le
      hn e target k hsigma (hsingular k) (u := 3 * u / 2)
    change _ ≤ (ENNReal.ofReal alpha * ENNReal.ofReal (2 * (3 * u / 2))) ^ 5 at hpoint
    rw [hcharge] at hpoint
    simpa only [Y, P, k] using hpoint
  have hLip : ∀ z ∈ frozenResidualUnmultipliedNormEvent n r M e target R,
      ∀ k l : CompactifiedChordEndpoint,
      ‖Y z k - Y z l‖ ≤ R * (|k.1.1 - l.1.1| + |k.1.2 - l.1.2|) := by
    intro z hz k l
    have hmesh := norm_sub_frozenReferenceCosineCompactifiedField_le (M := M)
      hn e he target (initializationStandardizedOutputAmplitudeEuclideanVector n r z) k l
    have hnorm : ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z) target.eval
        (fun _ ↦ 1) target.continuous_eval continuous_const‖ ≤ R := hz
    calc
      ‖Y z k - Y z l‖ ≤
          (|k.1.1 - l.1.1| + |k.1.2 - l.1.2|) *
            ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z) target.eval
              (fun _ ↦ 1) target.continuous_eval continuous_const‖ := hmesh
      _ ≤ (|k.1.1 - l.1.1| + |k.1.2 - l.1.2|) * R :=
        mul_le_mul_of_nonneg_left hnorm (add_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = R * (|k.1.1 - l.1.1| + |k.1.2 - l.1.2|) := by ring
  have hbound := measure_compactifiedChordEndpointSmallBall_le_cubic_canonical
    P Y (frozenResidualUnmultipliedNormEvent n r M e target R) hu huR
    (by positivity : 0 ≤ (3 * alpha) ^ 5) hLip hnode
  simpa only [P, Y, alpha] using hbound

/-- The manuscript-aligned weighted compactified field has a cubic uniform
small-ball bound with an exact inverse-log norm-event charge. The remaining
analytic premise is the uniform fifth singular margin of the adapted map. -/
theorem measure_frozenReferenceCosineCompactifiedField_uniformSmallBall_le_logarithmic
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (he : e ∈ nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r)
    (target : RealTrigPolynomial) {offsetCap D u sigma : ℝ}
    (hD : 0 ≤ D) (hlog : 1 < Real.log (n : ℝ))
    (hoffset : ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e 0
      target.eval (fun _ ↦ 1) target.continuous_eval continuous_const‖ ≤ offsetCap)
    (hu : 0 < u) (huR : u ≤ offsetCap + frozenResidualNormLogarithmicRadius n D)
    (hsigma : 0 < sigma)
    (hsingular : ∀ k : CompactifiedChordEndpoint,
      sigma ≤ LinearMap.singularValues
        (frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMap
          (n := n) (r := r) (M := M) e
          (nonAmplitudeEnvironmentCompactifiedChordSection n r k.1.1 k.1.2 e)
          (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r k.1.1 k.1.2 e)
          trigonometricFiveTests) 4) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ∃ k : CompactifiedChordEndpoint,
        ‖frozenReferenceCosineCompactifiedField n r M e target
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z) k‖ ≤ u} ≤
      ENNReal.ofReal (logarithmicTailTolerance n D) +
        ENNReal.ofReal
          (256 * (3 * (√(2 * Real.pi) * sigma)⁻¹) ^ 5 *
            (offsetCap + frozenResidualNormLogarithmicRadius n D) ^ 2 * u ^ 3) := by
  have hsmall := measure_frozenReferenceCosineCompactifiedField_uniformSmallBall_le_of_normEvent
    hn e he target hu huR hsigma hsingular
  exact hsmall.trans (add_le_add_left
    (measure_frozenResidualUnmultipliedNormEvent_compl_le_logarithmic
      hn e target hD hlog hoffset) _)

end

end MMNNTrain
