import MMNNTrain.InitializationFiniteSourceGridUnion
import MMNNTrain.InitializationUniformFixedBlockGaussianChordProfile
import MMNNTrain.CompactifiedChordFiniteGrid

/-!
Finite source-grid union for the conditional Gaussian-chord profile tail.

The module only unions the already proved one-pair reference tail.  It makes
no continuum, fixed-environment Gaussian-chord, reference-positivity, or
first-hitting assertion.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- The bad event that the conditional Gaussian-chord profile exceeds its
reference-tail radius at some ordered pair of prescribed source sites. -/
def initializationUniformFixedBlockGaussianChordProfileSourceGridTailEvent
    (n r : ℕ) (sites : Finset ℝ) (epsilon : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  finiteSourceGridBadEvent sites (fun x (y : sites) ↦
    {z | initializationUniformFixedBlockGaussianChordProfileReferenceTailRadius n r x y epsilon <
      |initializationUniformFixedBlockGaussianChordProfile n r x y z -
        initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y|})

/-- The literal source-grid event has the double finite sum of the fixed-pair
profile Hoeffding charges. -/
theorem initialization_uniformFixedBlockGaussianChordProfile_sourceGridTail_measureReal_le_sum
    (n r : ℕ) (k : Fin n) (sites : Finset ℝ) (epsilon : ℝ) (hepsilon : 0 ≤ epsilon) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (initializationUniformFixedBlockGaussianChordProfileSourceGridTailEvent n r sites epsilon) ≤
      ∑ _x ∈ sites, ∑ _y : sites,
        2 * Real.exp (-epsilon ^ 2 / (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
          boundedIntervalSubgaussianVariance 0 4)) := by
  apply measureReal_finiteSourceGridBadEvent_le_of_site_bounds
    (μ := initializationProbabilitySpace n r) sites
    (fun x (y : sites) ↦
      {z | initializationUniformFixedBlockGaussianChordProfileReferenceTailRadius n r x y epsilon <
        |initializationUniformFixedBlockGaussianChordProfile n r x y z -
          initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y|})
    (fun _ _ ↦ 2 * Real.exp (-epsilon ^ 2 / (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
      boundedIntervalSubgaussianVariance 0 4)))
  intro x hx y
  exact initializationUniformFixedBlockGaussianChordProfile_reference_absTail_measureReal_lt_le
    k x y epsilon hepsilon

/-- Collapsing the literal source-grid sum gives the square of its cardinality
times the common fixed-pair Hoeffding charge. -/
theorem initialization_uniformFixedBlockGaussianChordProfile_sourceGridTail_measureReal_le
    (n r : ℕ) (k : Fin n) (sites : Finset ℝ) (epsilon : ℝ) (hepsilon : 0 ≤ epsilon) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (initializationUniformFixedBlockGaussianChordProfileSourceGridTailEvent n r sites epsilon) ≤
      (sites.card : ℝ) ^ 2 *
        (2 * Real.exp (-epsilon ^ 2 / (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
          boundedIntervalSubgaussianVariance 0 4))) := by
  calc
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
        (initializationUniformFixedBlockGaussianChordProfileSourceGridTailEvent n r sites epsilon) ≤
        ∑ _x ∈ sites, ∑ _y : sites,
          2 * Real.exp (-epsilon ^ 2 / (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
            boundedIntervalSubgaussianVariance 0 4)) :=
      initialization_uniformFixedBlockGaussianChordProfile_sourceGridTail_measureReal_le_sum
        n r k sites epsilon hepsilon
    _ = (sites.card : ℝ) ^ 2 *
        (2 * Real.exp (-epsilon ^ 2 / (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
          boundedIntervalSubgaussianVariance 0 4))) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      ring

/-- On the compactified source mesh, the fixed-pair profile tail costs exactly
`(N + 1)^2` common Hoeffding charges. -/
theorem initialization_uniformFixedBlockGaussianChordProfile_compactifiedMeshTail_measureReal_le
    {n r N : ℕ} (k : Fin n) (epsilon : ℝ) (hepsilon : 0 ≤ epsilon) (hN : 0 < N) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (initializationUniformFixedBlockGaussianChordProfileSourceGridTailEvent n r
        (compactifiedChordSourceGrid N) epsilon) ≤
      ((N + 1 : ℕ) : ℝ) ^ 2 *
        (2 * Real.exp (-epsilon ^ 2 / (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
          boundedIntervalSubgaussianVariance 0 4))) := by
  calc
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
        (initializationUniformFixedBlockGaussianChordProfileSourceGridTailEvent n r
          (compactifiedChordSourceGrid N) epsilon) ≤
        ((compactifiedChordSourceGrid N).card : ℝ) ^ 2 *
          (2 * Real.exp (-epsilon ^ 2 / (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
            boundedIntervalSubgaussianVariance 0 4))) :=
      initialization_uniformFixedBlockGaussianChordProfile_sourceGridTail_measureReal_le
        n r k (compactifiedChordSourceGrid N) epsilon hepsilon
    _ = ((N + 1 : ℕ) : ℝ) ^ 2 *
        (2 * Real.exp (-epsilon ^ 2 / (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
          boundedIntervalSubgaussianVariance 0 4))) := by
      rw [card_compactifiedChordSourceGrid hN]

end

end MMNNTrain
