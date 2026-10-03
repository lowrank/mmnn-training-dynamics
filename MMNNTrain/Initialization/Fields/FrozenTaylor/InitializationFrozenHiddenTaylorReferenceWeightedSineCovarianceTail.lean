import MMNNTrain.Initialization.Fields.Score.InitializationGaussianChordReferenceKernelOperatorTripleIdentification
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorFiberSineCovarianceMatrixGlobalTail

/-!
# Sine-covariance concentration on finite reference weighted tests

The reference-weighted five-test family is deterministic for a fixed width
and compact section and lies in the `L²` unit ball.  The existing generic
finite-test sine Hoeffding theorem therefore applies without a new
concentration argument.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- Initialization event where at least one middle sine-covariance entry on
the finite reference weighted tests differs from its fibre mean by at least
`epsilon`. -/
def initializationFrozenHiddenTaylorReferenceWeightedSineCovarianceBadEvent
    (n r M t : ℕ) (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) (epsilon : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  {z | outerFeatureMatrixFiberFrozenHiddenTaylorSineCenteredCovarianceMatrix M
      (outerFeatureMatrixEnvironmentTuple n r z)
      (initializationGaussianChordReferenceKernelWeightedFiveTestL2 t v)
      (initializationOuterFeatureMatrix n r z) ∈
        frozenHiddenTaylorSineCenteredCovarianceMatrixTwoSidedBadSet epsilon}

/-- The generic finite-family Hoeffding estimate specialized to the five
unit-ball reference weighted tests. -/
theorem measure_initializationFrozenHiddenTaylorReferenceWeightedSineCovarianceBadEvent_le
    {n r : ℕ} (M t : ℕ) (v : C(Set.Icc (-1 : ℝ) 1, ℝ))
    (hv : ‖v‖ ≤ 1) {epsilon : ℝ} (hepsilon : 0 ≤ epsilon) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationFrozenHiddenTaylorReferenceWeightedSineCovarianceBadEvent
        n r M t v epsilon) ≤
      ENNReal.ofReal (∑ _ij : Fin 5 × Fin 5,
        4 * Real.exp (-(2 * epsilon) ^ 2 /
          (2 * ∑ _k : Fin n,
            boundedIntervalSubgaussianVariance 0 ((n : ℝ)⁻¹ * (2 * 1) ^ 2)))) := by
  exact
    measure_initialization_frozenHiddenTaylorSineCenteredCovarianceMatrixBadSet_le
      M (initializationGaussianChordReferenceKernelWeightedFiveTestL2 t v)
      (B := 1) (by norm_num)
      (norm_initializationGaussianChordReferenceKernelWeightedFiveTestL2_le_one t v hv)
      hepsilon

/-- Outside the specialized event, every literal middle sine-covariance
entry is within `epsilon` of its exact complete-row fibre mean. -/
theorem abs_inner_frozenHiddenTaylorConditionalSineCovariance_referenceWeighted_sub_fibreMean_lt_of_not_mem
    {n r : ℕ} (M t : ℕ) (v : C(Set.Icc (-1 : ℝ) 1, ℝ))
    (epsilon : ℝ) {z : InitializationCoordinate n r → ℝ}
    (hgood : z ∉ initializationFrozenHiddenTaylorReferenceWeightedSineCovarianceBadEvent
      n r M t v epsilon)
    (i j : Fin 5) :
    |inner ℝ
        (frozenHiddenTaylorConditionalSineCovariance n r M
          (nonAmplitudeEnvironmentTuple n r z)
          (initializationGaussianChordReferenceKernelWeightedFiveTestL2 t v i))
        (initializationGaussianChordReferenceKernelWeightedFiveTestL2 t v j) -
      outerFeatureMatrixFiberFrozenHiddenTaylorSineBilinearMean M
        (outerFeatureMatrixEnvironmentTuple n r z)
        (initializationGaussianChordReferenceKernelWeightedFiveTestL2 t v i)
        (initializationGaussianChordReferenceKernelWeightedFiveTestL2 t v j)| < epsilon := by
  have hrows : initializationOuterFeatureMatrix n r z ∉
      outerFeatureMatrixFiberFrozenHiddenTaylorSineCenteredCovarianceMatrixBadEvent M
        (outerFeatureMatrixEnvironmentTuple n r z)
        (initializationGaussianChordReferenceKernelWeightedFiveTestL2 t v) epsilon := by
    rw [← preimage_frozenHiddenTaylorSineCenteredCovarianceMatrixTwoSidedBadSet]
    exact hgood
  have h :=
    abs_inner_frozenHiddenTaylorConditionalSineCovariance_apply_sub_bilinearMean_lt
      M (outerFeatureMatrixEnvironmentTuple n r z)
      (initializationGaussianChordReferenceKernelWeightedFiveTestL2 t v)
      epsilon (initializationOuterFeatureMatrix n r z) hrows i j
  simpa only [outerFeatureMatrixReassembly_environment_rows_eq] using h

end

end MMNNTrain
