import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryCompactifiedExactScoreFiniteNetTail
import MMNNTrain.Initialization.Fields.Score.InitializationEnvironmentDependentActualCommonSectionVolumeAtlasSmallBall

/-!
# Shared-event finite net for the literal compactified score

An endpoint-uniform energy band and the Taylor-good event can be charged
outside the grid union. Only the fifth-power atlas charge remains per node.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- A shared event contained in every node's energy band, together with
restricted atlas estimates, controls the literal continuum small-score event
without multiplying the shared failure by the endpoint-grid cardinality. -/
theorem measure_compactifiedExactScoreEndpointSmallEvent_le_of_shared_atlas_grid
    {n r M N : ℕ} (B A W H : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (target : RealTrigPolynomial) (hn : 0 < n) (hN : 0 < N) (u : ℝ)
    (shared good : Set (InitializationCoordinate n r → ℝ))
    (G : {q : ℝ × ℝ // q ∈ compactifiedChordEndpointGrid N} →
      Set (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)))
    (c : ℝ≥0∞)
    (ht : 0 ≤ u + Real.sqrt (r : ℝ) *
      ((B + (n : ℝ) * A + target.coefficientSum) * ((n : ℝ) * A * W)) * (4 / N))
    (hshared : ∀ p, shared ∩ fullEntryEvent n r B A W H ⊆
      (fun z ↦
        (outerWeightMatrixEnvironmentTuple n r z,
          (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
            n r M z).fst)) ⁻¹' G p ∩ good)
    (hbox : ∀ p,
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationEnvironmentDependentActualCommonSectionVolumeAtlasSmallBoxEvent
          n r M target.eval
          (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily
            n r 5 p.1.1 p.1.2) (G p)
          (u + Real.sqrt (r : ℝ) *
            ((B + (n : ℝ) * A + target.coefficientSum) * ((n : ℝ) * A * W)) *
              (4 / N)) ∩ good) ≤ c) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (compactifiedExactScoreEndpointSmallEvent target u) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (shared ∩ fullEntryEvent n r B A W H)ᶜ +
        ((N + 1) ^ 2 : ℝ≥0∞) * c := by
  let t : ℝ := u + Real.sqrt (r : ℝ) *
    ((B + (n : ℝ) * A + target.coefficientSum) * ((n : ℝ) * A * W)) * (4 / N)
  apply measure_compactifiedExactScoreEndpointSmallEvent_le_of_grid_uniform_on_shared_event
    B A W H hB hA hW target hn hN u shared c
  intro p
  have hdetector :=
    measure_initialHiddenKickCompactifiedChordScore_sum_sq_inter_energyEvent_inter_good_le
      target.eval p.1.1 p.1.2 (G p) good (t := t) ht (hbox p)
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (shared ∩ fullEntryEvent n r B A W H ∩
          compactifiedExactScoreGridNodeSmallEvent B A W target u p) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        ({z | ∑ i, (initialHiddenKickCompactifiedChordScore
          (nonAmplitudeEnvironmentTuple n r z) target.eval
          (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1
            p.1.1 p.1.2 i) ^ 2 ≤ t ^ 2} ∩
          (fun z ↦
            (outerWeightMatrixEnvironmentTuple n r z,
              (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
                n r M z).fst)) ⁻¹' G p ∩ good) := by
      apply measure_mono
      intro z hz
      have hband := hshared p hz.1
      refine ⟨⟨?_, hband.1⟩, hband.2⟩
      have hnorm : ‖initialHiddenKickCompactifiedChordScoreEuclideanVector
          (nonAmplitudeEnvironmentTuple n r z) target.eval
          (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1
            p.1.1 p.1.2‖ ≤ t := hz.2
      have hsquare := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      simpa only [Set.mem_ofPred_eq, norm_initialHiddenKickCompactifiedChordScoreEuclideanVector,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] using hsquare
    _ ≤ c := hdetector

#print axioms measure_compactifiedExactScoreEndpointSmallEvent_le_of_shared_atlas_grid

end

end MMNNTrain
