import MMNNTrain.Initialization.Fields.AdaptedGrids.InitializationKernelAdaptedChordGramGridMargin
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorCosineKernelAdaptedCompactifiedGramMeasurability

/-!
# Finite-grid adapted determinant event

The actual determinant floor needed for the compactified fifth margin is a
finite intersection of measurable fixed-node events. Its failure is charged
by the sum of the fixed-node determinant tails, with no independence premise.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The literal adapted Gram determinant exceeds one common floor at every
endpoint-grid node. -/
def frozenHiddenTaylorConditionalCosineKernelAdaptedChordGridDetEvent
    (n r M N : ℕ) (delta : ℝ) : Set (NonAmplitudeEnvironment n r) :=
  ⋂ q ∈ compactifiedChordEndpointGrid N,
    frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGramCompactifiedDetEvent
      (n := n) (r := r) (M := M) q.1 q.2 delta trigonometricFiveTests

theorem measurableSet_frozenHiddenTaylorConditionalCosineKernelAdaptedChordGridDetEvent
    (n r M N : ℕ) (delta : ℝ) :
    MeasurableSet
      (frozenHiddenTaylorConditionalCosineKernelAdaptedChordGridDetEvent
        n r M N delta) := by
  unfold frozenHiddenTaylorConditionalCosineKernelAdaptedChordGridDetEvent
  exact (compactifiedChordEndpointGrid N).measurableSet_biInter fun q _ ↦
    measurableSet_frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGramCompactifiedDetEvent
      q.1 q.2 delta trigonometricFiveTests

/-- A finite sum of fixed-node failure bounds controls the entire grid. -/
theorem measure_map_frozenHiddenTaylorConditionalCosineKernelAdaptedChordGridDetEvent_compl_le
    (n r M N : ℕ) (delta : ℝ)
    (charge : ℝ × ℝ → ℝ≥0∞)
    (hnode : ∀ q ∈ compactifiedChordEndpointGrid N,
      ((initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r))
        (frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGramCompactifiedDetEvent
          (n := n) (r := r) (M := M) q.1 q.2 delta trigonometricFiveTests)ᶜ ≤
        charge q) :
    ((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
      (nonAmplitudeEnvironmentTuple n r))
      (frozenHiddenTaylorConditionalCosineKernelAdaptedChordGridDetEvent
        n r M N delta)ᶜ ≤
      ∑ q ∈ compactifiedChordEndpointGrid N, charge q := by
  let μ : Measure (NonAmplitudeEnvironment n r) :=
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r)
  let D : ℝ × ℝ → Set (NonAmplitudeEnvironment n r) := fun q ↦
    frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGramCompactifiedDetEvent
      (n := n) (r := r) (M := M) q.1 q.2 delta trigonometricFiveTests
  have hcompl :
      (frozenHiddenTaylorConditionalCosineKernelAdaptedChordGridDetEvent
        n r M N delta)ᶜ = ⋃ q ∈ compactifiedChordEndpointGrid N, (D q)ᶜ := by
    ext e
    simp only [frozenHiddenTaylorConditionalCosineKernelAdaptedChordGridDetEvent,
      D, mem_compl_iff, mem_iInter, mem_iUnion, not_forall]
  rw [hcompl]
  calc
    μ (⋃ q ∈ compactifiedChordEndpointGrid N, (D q)ᶜ) ≤
        ∑ q ∈ compactifiedChordEndpointGrid N, μ (D q)ᶜ :=
      measure_biUnion_finset_le _ _
    _ ≤ ∑ q ∈ compactifiedChordEndpointGrid N, charge q := by
      apply Finset.sum_le_sum
      intro q hq
      exact hnode q hq

/-- Grid-event membership, together with frequency support, supplies the
uniform fifth margin used by the reference-cosine weighted small ball. -/
theorem frozenHiddenTaylorConditionalCosineKernelAdaptedChordGridDetEvent_singularMargin
    {n r M N : ℕ} (hn : n ≠ 0) (hN : 0 < N)
    (e : NonAmplitudeEnvironment n r)
    (he : e ∈ nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r)
    {delta sigma : ℝ} (hdelta : 0 < delta)
    (hmesh : 1600 / (N : ℝ) ≤ delta / 2)
    (hgrid : e ∈ frozenHiddenTaylorConditionalCosineKernelAdaptedChordGridDetEvent
      n r M N delta)
    (hsigma : 0 < sigma) (hsigmaSq : sigma ^ 2 ≤ (delta / 2) / 5 ^ 4) :
    ∀ k : CompactifiedChordEndpoint,
      sigma ≤ LinearMap.singularValues
        (frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMap
          (n := n) (r := r) (M := M) e
          (nonAmplitudeEnvironmentCompactifiedChordSection n r k.1.1 k.1.2 e)
          (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r k.1.1 k.1.2 e)
          trigonometricFiveTests) 4 := by
  apply frozenHiddenTaylorConditionalCosineKernelAdaptedChord_singularMargin_of_grid
    hn hN e he hdelta hmesh _ hsigma hsigmaSq
  intro q hq
  change e ∈ ⋂ q ∈ compactifiedChordEndpointGrid N,
    frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGramCompactifiedDetEvent
      q.1 q.2 delta trigonometricFiveTests at hgrid
  simp only [mem_iInter] at hgrid
  exact hgrid q hq

end

end MMNNTrain
