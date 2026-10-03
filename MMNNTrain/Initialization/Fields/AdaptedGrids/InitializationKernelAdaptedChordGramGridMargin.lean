import MMNNTrain.Initialization.Fields.AdaptedGrids.InitializationKernelAdaptedChordGramEndpointModulus
import MMNNTrain.Model.MathematicalAdapters.CompactifiedChordFiniteGrid
import MMNNTrain.Initialization.Fields.FrozenResidual.InitializationFrozenReferenceCosineUniformSmallBall

/-!
# Grid-to-continuum adapted fifth margin

The actual adapted Gram determinant is `400`-Lipschitz on the endpoint
square. A finite grid determinant floor therefore yields a uniform floor,
and the existing determinant-to-singular-value theorem supplies the exact
margin required by the weighted uniform small-ball theorem.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal NNReal Real

noncomputable section

/-- A positive adapted determinant floor at every endpoint-grid node
persists on the whole closed endpoint square, with the explicit mesh loss. -/
theorem frozenHiddenTaylorConditionalCosineKernelAdaptedChordGram_det_lower_of_grid
    {n r M N : ℕ} (hn : n ≠ 0) (hN : 0 < N)
    (e : NonAmplitudeEnvironment n r)
    (he : e ∈ nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r)
    {delta : ℝ}
    (hgrid : ∀ q ∈ compactifiedChordEndpointGrid N,
      delta ≤ (frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
        (n := n) (r := r) (M := M) e
        (nonAmplitudeEnvironmentCompactifiedChordSection n r q.1 q.2 e)
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r q.1 q.2 e)
        trigonometricFiveTests).det)
    {x y : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1) :
    delta - 1600 / (N : ℝ) ≤
      (frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
        (n := n) (r := r) (M := M) e
        (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
        trigonometricFiveTests).det := by
  obtain ⟨q, hq, _hqx, _hqy, hdist⟩ := compactifiedChordEndpointGrid_covers hN x hx y hy
  have hqdet := hgrid q hq
  have hdiff := abs_frozenHiddenTaylorConditionalCosineKernelAdaptedChordGram_det_sub_le
    (M := M) hn e he x y q.1 q.2
  rw [abs_le] at hdiff
  have hNpos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hscale : 400 * (|x - q.1| + |y - q.2|) ≤ 1600 / (N : ℝ) := by
    calc
      400 * (|x - q.1| + |y - q.2|) ≤ 400 * (4 / (N : ℝ)) := by gcongr
      _ = 1600 / (N : ℝ) := by ring
  linarith

/-- A grid floor of `delta` gives a fifth singular margin over the entire
compactified chart whenever the mesh loss consumes at most half the floor. -/
theorem frozenHiddenTaylorConditionalCosineKernelAdaptedChord_singularMargin_of_grid
    {n r M N : ℕ} (hn : n ≠ 0) (hN : 0 < N)
    (e : NonAmplitudeEnvironment n r)
    (he : e ∈ nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r)
    {delta sigma : ℝ} (hdelta : 0 < delta)
    (hmesh : 1600 / (N : ℝ) ≤ delta / 2)
    (hgrid : ∀ q ∈ compactifiedChordEndpointGrid N,
      delta ≤ (frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
        (n := n) (r := r) (M := M) e
        (nonAmplitudeEnvironmentCompactifiedChordSection n r q.1 q.2 e)
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r q.1 q.2 e)
        trigonometricFiveTests).det)
    (hsigma : 0 < sigma) (hsigmaSq : sigma ^ 2 ≤ (delta / 2) / 5 ^ 4) :
    ∀ k : CompactifiedChordEndpoint,
      sigma ≤ LinearMap.singularValues
        (frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMap
          (n := n) (r := r) (M := M) e
          (nonAmplitudeEnvironmentCompactifiedChordSection n r k.1.1 k.1.2 e)
          (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r k.1.1 k.1.2 e)
          trigonometricFiveTests) 4 := by
  intro k
  have hdet : delta / 2 ≤
      (frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
        (n := n) (r := r) (M := M) e
        (nonAmplitudeEnvironmentCompactifiedChordSection n r k.1.1 k.1.2 e)
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r k.1.1 k.1.2 e)
        trigonometricFiveTests).det := by
    have h := frozenHiddenTaylorConditionalCosineKernelAdaptedChordGram_det_lower_of_grid
      (M := M) hn hN e he hgrid k.2.1 k.2.2
    linarith
  have hsection : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      |nonAmplitudeEnvironmentCompactifiedChordSection n r k.1.1 k.1.2 e s| ≤ 1 := by
    intro s _
    exact abs_nonAmplitudeEnvironmentCompactifiedChordSection_le_one_of_mem
      hn e he k.1.1 k.1.2 s
  exact
    frozenHiddenTaylorConditionalCosineKernelAdaptedFiveAnalysisMap_singularValue_four_lower_of_det
      hn e _ _ hsection (half_pos hdelta) hdet hsigma hsigmaSq

end

end MMNNTrain
