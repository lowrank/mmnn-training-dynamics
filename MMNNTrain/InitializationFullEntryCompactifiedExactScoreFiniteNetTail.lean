import MMNNTrain.InitializationFullEntryCompactifiedExactScoreEndpointModulus

/-!
Finite-union probability closure for the exact compactified score.

The quantitative endpoint modulus reduces an arbitrary compactified endpoint
to the explicit finite grid. This file performs only the resulting union
bound, keeping the fixed-node tail as an input for the analytic score theorem.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

universe u v

/-- Generic finite-union closure with one ambient good event. -/
theorem measure_le_compl_add_sum_of_inter_subset_iUnion
    {Ω : Type u} {ι : Type v} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) (E bad : Set Ω) (node : ι → Set Ω) (failure : ι → ℝ≥0∞)
    (hgrid : E ∩ bad ⊆ ⋃ i, node i)
    (hnode : ∀ i, μ (node i) ≤ failure i) :
    μ bad ≤ μ Eᶜ + ∑ i, failure i := by
  have hsplit : bad ⊆ Eᶜ ∪ (E ∩ bad) := by
    intro z hz
    by_cases hE : z ∈ E
    · exact Or.inr ⟨hE, hz⟩
    · exact Or.inl hE
  have hsum : (∑ i, μ (node i)) ≤ ∑ i, failure i := by
    exact Finset.sum_le_sum fun i _ ↦ hnode i
  calc
    μ bad ≤ μ (Eᶜ ∪ (E ∩ bad)) := measure_mono hsplit
    _ ≤ μ Eᶜ + μ (E ∩ bad) := measure_union_le _ _
    _ ≤ μ Eᶜ + μ (⋃ i, node i) := add_le_add_right (measure_mono hgrid) _
    _ ≤ μ Eᶜ + ∑ i, μ (node i) :=
      add_le_add_right (measure_iUnion_fintype_le μ node) _
    _ ≤ μ Eᶜ + ∑ i, failure i := add_le_add_right hsum _

/-- The event that the exact score is small at some compactified endpoint. -/
def compactifiedExactScoreEndpointSmallEvent {n r : ℕ}
    (target : RealTrigPolynomial) (u : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  {z | ∃ k : CompactifiedChordEndpoint,
    ‖initialHiddenKickCompactifiedChordScoreEuclideanVector
      (nonAmplitudeEnvironmentTuple n r z) target.eval
      (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1
        k.1.1 k.1.2‖ ≤ u}

/-- The inflated small-score event at one endpoint-grid node. -/
def compactifiedExactScoreGridNodeSmallEvent {n r N : ℕ}
    (B A W : ℝ) (target : RealTrigPolynomial) (u : ℝ)
    (p : {q : ℝ × ℝ // q ∈ compactifiedChordEndpointGrid N}) :
    Set (InitializationCoordinate n r → ℝ) :=
  {z | ‖initialHiddenKickCompactifiedChordScoreEuclideanVector
    (nonAmplitudeEnvironmentTuple n r z) target.eval
    (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1
      p.1.1 p.1.2‖ ≤
    u + Real.sqrt (r : ℝ) *
      ((B + (n : ℝ) * A + target.coefficientSum) * ((n : ℝ) * A * W)) * (4 / N)}

/-- A supplied tail at every endpoint-grid node yields a uniform exact-score
tail, paying the full-entry complement and the literal sum of node charges. -/
theorem measure_compactifiedExactScoreEndpointSmallEvent_le_of_grid
    {n r N : ℕ} (B A W H : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (target : RealTrigPolynomial) (hn : 0 < n) (hN : 0 < N) (u : ℝ)
    (failure : {q : ℝ × ℝ // q ∈ compactifiedChordEndpointGrid N} → ℝ≥0∞)
    (hnode : ∀ p,
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (compactifiedExactScoreGridNodeSmallEvent B A W target u p) ≤ failure p) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (compactifiedExactScoreEndpointSmallEvent target u) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (fullEntryEvent n r B A W H)ᶜ + ∑ p, failure p := by
  apply measure_le_compl_add_sum_of_inter_subset_iUnion
    (initializationProbabilitySpace n r)
    (fullEntryEvent n r B A W H)
    (compactifiedExactScoreEndpointSmallEvent target u)
    (compactifiedExactScoreGridNodeSmallEvent B A W target u) failure
  · simpa only [compactifiedExactScoreEndpointSmallEvent,
      compactifiedExactScoreGridNodeSmallEvent] using
      fullEntryEvent_inter_exists_compactifiedChordEndpoint_exactScore_small_subset_iUnion_grid
        B A W H hB hA hW target hn hN u
  · exact hnode

/-- A common node bound costs exactly the endpoint-grid cardinality. -/
theorem measure_compactifiedExactScoreEndpointSmallEvent_le_of_grid_uniform
    {n r N : ℕ} (B A W H : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (target : RealTrigPolynomial) (hn : 0 < n) (hN : 0 < N) (u : ℝ)
    (failure : ℝ≥0∞)
    (hnode : ∀ p : {q : ℝ × ℝ // q ∈ compactifiedChordEndpointGrid N},
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (compactifiedExactScoreGridNodeSmallEvent B A W target u p) ≤ failure) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (compactifiedExactScoreEndpointSmallEvent target u) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (fullEntryEvent n r B A W H)ᶜ + ((N + 1) ^ 2 : ℝ≥0∞) * failure := by
  calc
    _ ≤ (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (fullEntryEvent n r B A W H)ᶜ + ∑ _p :
            {q : ℝ × ℝ // q ∈ compactifiedChordEndpointGrid N}, failure :=
      measure_compactifiedExactScoreEndpointSmallEvent_le_of_grid
        B A W H hB hA hW target hn hN u (fun _ ↦ failure) hnode
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        card_compactifiedChordEndpointFiniteNet hN]
      norm_cast

end

end MMNNTrain
