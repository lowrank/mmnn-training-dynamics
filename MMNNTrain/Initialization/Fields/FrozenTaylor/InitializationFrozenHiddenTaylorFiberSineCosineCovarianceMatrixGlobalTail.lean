import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorFiberCovarianceMatrixGlobalTail
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorFiberSineCovarianceMatrixGlobalTail

/-!
Simultaneous finite-test concentration for the frozen sine and cosine matrices.

The two empirical covariance factors needed by the fifth-margin argument are
placed on one initialization event.  The proof is the ordinary union bound
between the already integrated sine and cosine finite-matrix tails.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- The simultaneous finite-test good event for the literal frozen sine and
cosine covariance matrices. -/
def initializationFrozenHiddenTaylorSineCosineCenteredCovarianceMatrixGoodEvent
    {n r : ℕ} {ι : Type*} [Fintype ι]
    (M : ℕ) (tests : ι → Lp ℝ 2 normalizedIntervalMeasure) (epsilon : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  {z |
    outerFeatureMatrixFiberFrozenHiddenTaylorCosineCenteredCovarianceMatrix M
        (outerFeatureMatrixEnvironmentTuple n r z) tests
        (initializationOuterFeatureMatrix n r z) ∉
      frozenHiddenTaylorCosineCenteredCovarianceMatrixTwoSidedBadSet epsilon ∧
    outerFeatureMatrixFiberFrozenHiddenTaylorSineCenteredCovarianceMatrix M
        (outerFeatureMatrixEnvironmentTuple n r z) tests
        (initializationOuterFeatureMatrix n r z) ∉
      frozenHiddenTaylorSineCenteredCovarianceMatrixTwoSidedBadSet epsilon}

/-- The complement of the simultaneous finite-test event costs at most the
sum of the already integrated sine and cosine Hoeffding charges. -/
theorem
    measure_initializationFrozenHiddenTaylorSineCosineCenteredCovarianceMatrixGoodEvent_compl_le
    {n r : ℕ} {ι : Type*} [Fintype ι]
    (M : ℕ) (tests : ι → Lp ℝ 2 normalizedIntervalMeasure)
    {B epsilon : ℝ} (hB : 0 ≤ B) (htests : ∀ i, ‖tests i‖ ≤ B)
    (hepsilon : 0 ≤ epsilon) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationFrozenHiddenTaylorSineCosineCenteredCovarianceMatrixGoodEvent
        M tests epsilon)ᶜ ≤
      ENNReal.ofReal (∑ ij : ι × ι, 4 * Real.exp (-(2 * epsilon) ^ 2 /
        (2 * ∑ _k : Fin n,
          boundedIntervalSubgaussianVariance 0 ((n : ℝ)⁻¹ * (2 * B) ^ 2)))) +
      ENNReal.ofReal (∑ ij : ι × ι, 4 * Real.exp (-(2 * epsilon) ^ 2 /
        (2 * ∑ _k : Fin n,
          boundedIntervalSubgaussianVariance 0 ((n : ℝ)⁻¹ * (2 * B) ^ 2)))) := by
  let C : Set (InitializationCoordinate n r → ℝ) := {z |
    outerFeatureMatrixFiberFrozenHiddenTaylorCosineCenteredCovarianceMatrix M
        (outerFeatureMatrixEnvironmentTuple n r z) tests
        (initializationOuterFeatureMatrix n r z) ∈
      frozenHiddenTaylorCosineCenteredCovarianceMatrixTwoSidedBadSet epsilon}
  let S : Set (InitializationCoordinate n r → ℝ) := {z |
    outerFeatureMatrixFiberFrozenHiddenTaylorSineCenteredCovarianceMatrix M
        (outerFeatureMatrixEnvironmentTuple n r z) tests
        (initializationOuterFeatureMatrix n r z) ∈
      frozenHiddenTaylorSineCenteredCovarianceMatrixTwoSidedBadSet epsilon}
  have hcover :
      (initializationFrozenHiddenTaylorSineCosineCenteredCovarianceMatrixGoodEvent
        M tests epsilon)ᶜ ⊆ C ∪ S := by
    intro z hz
    simp only [initializationFrozenHiddenTaylorSineCosineCenteredCovarianceMatrixGoodEvent,
      Set.mem_compl_iff, Set.mem_setOf_eq, not_and_or, not_not] at hz
    exact hz
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationFrozenHiddenTaylorSineCosineCenteredCovarianceMatrixGoodEvent
          M tests epsilon)ᶜ ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (C ∪ S) := measure_mono hcover
    _ ≤ (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) C +
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) S :=
      measure_union_le _ _
    _ ≤ ENNReal.ofReal (∑ ij : ι × ι, 4 * Real.exp (-(2 * epsilon) ^ 2 /
          (2 * ∑ _k : Fin n,
            boundedIntervalSubgaussianVariance 0 ((n : ℝ)⁻¹ * (2 * B) ^ 2)))) +
        ENNReal.ofReal (∑ ij : ι × ι, 4 * Real.exp (-(2 * epsilon) ^ 2 /
          (2 * ∑ _k : Fin n,
            boundedIntervalSubgaussianVariance 0 ((n : ℝ)⁻¹ * (2 * B) ^ 2)))) := by
      apply add_le_add
      · exact
          measure_initialization_frozenHiddenTaylorCosineCenteredCovarianceMatrixBadSet_le
            M tests hB htests hepsilon
      · exact
          measure_initialization_frozenHiddenTaylorSineCenteredCovarianceMatrixBadSet_le
            M tests hB htests hepsilon

end

end MMNNTrain
