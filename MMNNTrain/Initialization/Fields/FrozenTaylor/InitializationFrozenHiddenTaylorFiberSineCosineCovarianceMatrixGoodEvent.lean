import MMNNTrain.Scaffold.LinearAlgebra.FiniteFiveGramEntrywisePerturbation
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorFiberSineCosineCovarianceMatrixGlobalTail
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorFiberGaussianChordFiveMean

/-!
Entrywise consequences of the simultaneous literal sine--cosine covariance
good event.

The existing tail bounds an initialization event in matrix space.  This module
decodes that event back into the literal covariance entries and their
complete-row product-fibre means.  A later analytic argument must compare
those fibre means to a population covariance and transfer a finite chart net.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

set_option maxHeartbeats 800000 in
/-- The initialized centered frozen cosine covariance matrix is measurable. -/
theorem measurable_initializationFrozenHiddenTaylorCosineCenteredCovarianceMatrix
    {n r M : ℕ} {ι : Type*} [Fintype ι]
    (tests : ι → Lp ℝ 2 normalizedIntervalMeasure) :
    Measurable (fun z : InitializationCoordinate n r → ℝ ↦
      outerFeatureMatrixFiberFrozenHiddenTaylorCosineCenteredCovarianceMatrix M
        (outerFeatureMatrixEnvironmentTuple n r z) tests
        (initializationOuterFeatureMatrix n r z)) := by
  have henv : Measurable (outerFeatureMatrixEnvironmentTuple n r) := by
    unfold outerFeatureMatrixEnvironmentTuple
    exact measurable_pi_lambda _ fun q ↦
      measurable_pi_apply (q : InitializationCoordinate n r)
  change Measurable ((fun er :
      ((Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) ×
        (Fin n → ℝ × (Fin r → ℝ)) ↦
      outerFeatureMatrixFiberFrozenHiddenTaylorCosineCenteredCovarianceMatrix
        M er.1 tests er.2) ∘
      (fun z ↦ (outerFeatureMatrixEnvironmentTuple n r z,
        initializationOuterFeatureMatrix n r z)))
  apply Measurable.comp
  · exact measurable_uncurry_outerFeatureMatrixFiberFrozenHiddenTaylorCosineCenteredCovarianceMatrix
      (n := n) (r := r) (M := M) tests
  · exact henv.prodMk (measurable_initializationOuterFeatureMatrix n r)

set_option maxHeartbeats 800000 in
/-- The initialized centered frozen sine covariance matrix is measurable. -/
theorem measurable_initializationFrozenHiddenTaylorSineCenteredCovarianceMatrix
    {n r M : ℕ} {ι : Type*} [Fintype ι]
    (tests : ι → Lp ℝ 2 normalizedIntervalMeasure) :
    Measurable (fun z : InitializationCoordinate n r → ℝ ↦
      outerFeatureMatrixFiberFrozenHiddenTaylorSineCenteredCovarianceMatrix M
        (outerFeatureMatrixEnvironmentTuple n r z) tests
        (initializationOuterFeatureMatrix n r z)) := by
  have henv : Measurable (outerFeatureMatrixEnvironmentTuple n r) := by
    unfold outerFeatureMatrixEnvironmentTuple
    exact measurable_pi_lambda _ fun q ↦
      measurable_pi_apply (q : InitializationCoordinate n r)
  change Measurable ((fun er :
      ((Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) ×
        (Fin n → ℝ × (Fin r → ℝ)) ↦
      outerFeatureMatrixFiberFrozenHiddenTaylorSineCenteredCovarianceMatrix
        M er.1 tests er.2) ∘
      (fun z ↦ (outerFeatureMatrixEnvironmentTuple n r z,
        initializationOuterFeatureMatrix n r z)))
  apply Measurable.comp
  · exact measurable_uncurry_outerFeatureMatrixFiberFrozenHiddenTaylorSineCenteredCovarianceMatrix
      (n := n) (r := r) (M := M) tests
  · exact henv.prodMk (measurable_initializationOuterFeatureMatrix n r)

/-- The simultaneous literal sine--cosine covariance event is measurable. -/
theorem measurableSet_initializationFrozenHiddenTaylorSineCosineCenteredCovarianceMatrixGoodEvent
    {n r : ℕ} {ι : Type*} [Fintype ι]
    (M : ℕ) (tests : ι → Lp ℝ 2 normalizedIntervalMeasure) (epsilon : ℝ) :
    MeasurableSet (initializationFrozenHiddenTaylorSineCosineCenteredCovarianceMatrixGoodEvent
      (n := n) (r := r) M tests epsilon) := by
  unfold initializationFrozenHiddenTaylorSineCosineCenteredCovarianceMatrixGoodEvent
  exact
    ((measurableSet_frozenHiddenTaylorCosineCenteredCovarianceMatrixTwoSidedBadSet epsilon).preimage
      (measurable_initializationFrozenHiddenTaylorCosineCenteredCovarianceMatrix tests)).compl.inter
      ((measurableSet_frozenHiddenTaylorSineCenteredCovarianceMatrixTwoSidedBadSet epsilon).preimage
        (measurable_initializationFrozenHiddenTaylorSineCenteredCovarianceMatrix tests)).compl

/-- Intersecting any future population-margin event with the simultaneous
finite covariance event costs only the former complement and the existing
sine--cosine Hoeffding charge. -/
theorem measure_inter_frozenHiddenTaylorSineCosineCovarianceGoodEvent_compl_le
    {n r : ℕ} {ι : Type*} [Fintype ι]
    (E : Set (InitializationCoordinate n r → ℝ))
    (M : ℕ) (tests : ι → Lp ℝ 2 normalizedIntervalMeasure)
    {B epsilon : ℝ} (hB : 0 ≤ B) (htests : ∀ i, ‖tests i‖ ≤ B)
    (hepsilon : 0 ≤ epsilon) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (E ∩ initializationFrozenHiddenTaylorSineCosineCenteredCovarianceMatrixGoodEvent
        M tests epsilon)ᶜ ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) Eᶜ +
        (ENNReal.ofReal (∑ ij : ι × ι, 4 * Real.exp (-(2 * epsilon) ^ 2 /
          (2 * ∑ _k : Fin n,
            boundedIntervalSubgaussianVariance 0 ((n : ℝ)⁻¹ * (2 * B) ^ 2)))) +
        ENNReal.ofReal (∑ ij : ι × ι, 4 * Real.exp (-(2 * epsilon) ^ 2 /
          (2 * ∑ _k : Fin n,
            boundedIntervalSubgaussianVariance 0 ((n : ℝ)⁻¹ * (2 * B) ^ 2))))) := by
  let G := initializationFrozenHiddenTaylorSineCosineCenteredCovarianceMatrixGoodEvent
    (n := n) (r := r) M tests epsilon
  have hcover : (E ∩ G)ᶜ ⊆ Eᶜ ∪ Gᶜ := by
    intro z hz
    simp only [Set.mem_compl_iff, Set.mem_inter_iff, not_and_or] at hz
    exact hz
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (E ∩ G)ᶜ ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (Eᶜ ∪ Gᶜ) := measure_mono hcover
    _ ≤ (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) Eᶜ +
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) Gᶜ :=
      measure_union_le _ _
    _ ≤ (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) Eᶜ +
        (ENNReal.ofReal (∑ ij : ι × ι, 4 * Real.exp (-(2 * epsilon) ^ 2 /
          (2 * ∑ _k : Fin n,
            boundedIntervalSubgaussianVariance 0 ((n : ℝ)⁻¹ * (2 * B) ^ 2)))) +
        ENNReal.ofReal (∑ ij : ι × ι, 4 * Real.exp (-(2 * epsilon) ^ 2 /
          (2 * ∑ _k : Fin n,
            boundedIntervalSubgaussianVariance 0 ((n : ℝ)⁻¹ * (2 * B) ^ 2))))) := by
      exact add_le_add_right
        (by
          simpa only [G] using
            measure_initializationFrozenHiddenTaylorSineCosineCenteredCovarianceMatrixGoodEvent_compl_le
              M tests hB htests hepsilon) _

/-- On the simultaneous covariance good event, every literal frozen cosine
covariance entry is strictly within the selected tolerance of its exact
complete-row product-fibre mean. -/
theorem abs_inner_frozenHiddenTaylorConditionalCosineCovariance_apply_sub_bilinearMean_lt_of_mem
    {n r : ℕ} {ι : Type*} [Fintype ι]
    (M : ℕ) (tests : ι → Lp ℝ 2 normalizedIntervalMeasure) (epsilon : ℝ)
    {z : InitializationCoordinate n r → ℝ}
    (hgood : z ∈ initializationFrozenHiddenTaylorSineCosineCenteredCovarianceMatrixGoodEvent
      M tests epsilon) (i j : ι) :
    |inner ℝ
        (frozenHiddenTaylorConditionalCosineCovariance n r M
          (nonAmplitudeEnvironmentTuple n r z) (tests i))
        (tests j) -
        outerFeatureMatrixFiberFrozenHiddenTaylorCosineBilinearMean M
          (outerFeatureMatrixEnvironmentTuple n r z) (tests i) (tests j)| < epsilon := by
  have hnot := hgood.1
  simp only [frozenHiddenTaylorCosineCenteredCovarianceMatrixTwoSidedBadSet,
    Set.mem_iUnion, Set.mem_union, Set.mem_setOf_eq, not_exists, not_or] at hnot
  have hcentered :
      |outerFeatureMatrixFiberFrozenHiddenTaylorCosineCenteredCovarianceMatrix M
        (outerFeatureMatrixEnvironmentTuple n r z) tests
        (initializationOuterFeatureMatrix n r z) i j| < epsilon := by
    exact abs_lt.mpr ⟨lt_of_not_ge (hnot i j).2, lt_of_not_ge (hnot i j).1⟩
  simpa only [outerFeatureMatrixFiberFrozenHiddenTaylorCosineCenteredCovarianceMatrix_apply_eq,
    outerFeatureMatrixReassembly_environment_rows_eq]
    using hcentered

/-- On the simultaneous covariance good event, every literal frozen sine
covariance entry is strictly within the selected tolerance of its exact
complete-row product-fibre mean. -/
theorem abs_inner_frozenHiddenTaylorConditionalSineCovariance_apply_sub_bilinearMean_lt_of_mem
    {n r : ℕ} {ι : Type*} [Fintype ι]
    (M : ℕ) (tests : ι → Lp ℝ 2 normalizedIntervalMeasure) (epsilon : ℝ)
    {z : InitializationCoordinate n r → ℝ}
    (hgood : z ∈ initializationFrozenHiddenTaylorSineCosineCenteredCovarianceMatrixGoodEvent
      M tests epsilon) (i j : ι) :
    |inner ℝ
        (frozenHiddenTaylorConditionalSineCovariance n r M
          (nonAmplitudeEnvironmentTuple n r z) (tests i))
        (tests j) -
        outerFeatureMatrixFiberFrozenHiddenTaylorSineBilinearMean M
          (outerFeatureMatrixEnvironmentTuple n r z) (tests i) (tests j)| < epsilon := by
  have hnot := hgood.2
  simp only [frozenHiddenTaylorSineCenteredCovarianceMatrixTwoSidedBadSet,
    frozenHiddenTaylorCosineCenteredCovarianceMatrixTwoSidedBadSet,
    Set.mem_iUnion, Set.mem_union, Set.mem_setOf_eq, not_exists, not_or] at hnot
  have hcentered :
      |outerFeatureMatrixFiberFrozenHiddenTaylorSineCenteredCovarianceMatrix M
        (outerFeatureMatrixEnvironmentTuple n r z) tests
        (initializationOuterFeatureMatrix n r z) i j| < epsilon := by
    exact abs_lt.mpr ⟨lt_of_not_ge (hnot i j).2, lt_of_not_ge (hnot i j).1⟩
  simpa only [outerFeatureMatrixFiberFrozenHiddenTaylorSineCenteredCovarianceMatrix_apply_eq,
    outerFeatureMatrixReassembly_environment_rows_eq]
    using hcentered

/-- On the finite covariance event, each literal frozen sine covariance entry
on the fixed small-ball tests is close to its explicit Gaussian-chord mean. -/
theorem
    abs_frozenHiddenTaylorSineCovariance_trigFive_sub_kernel_lt_of_mem
    {n r : ℕ} (hn : n ≠ 0)
    (M : ℕ) (epsilon : ℝ) {z : InitializationCoordinate n r → ℝ}
    (hgood : z ∈ initializationFrozenHiddenTaylorSineCosineCenteredCovarianceMatrixGoodEvent
      M trigonometricFiveTests epsilon) (i j : Fin 5) :
    |inner ℝ
        (frozenHiddenTaylorConditionalSineCovariance n r M
          (nonAmplitudeEnvironmentTuple n r z) (trigonometricFiveTestL2 i))
        (trigonometricFiveTestL2 j) -
        ∫ x, ∫ y, outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M
          (outerFeatureMatrixEnvironmentTuple n r z) x y *
          trigonometricFiveTest i x * trigonometricFiveTest j y ∂normalizedIntervalMeasure
        ∂normalizedIntervalMeasure| < epsilon := by
  rw [← outerFeatureMatrixFiberFrozenHiddenTaylorSineBilinearMean_eq_kernel hn M
    (outerFeatureMatrixEnvironmentTuple n r z) i j]
  exact abs_inner_frozenHiddenTaylorConditionalSineCovariance_apply_sub_bilinearMean_lt_of_mem
    M trigonometricFiveTests epsilon hgood i j

/-- On the finite covariance event, each literal frozen cosine covariance
entry on the fixed small-ball tests is close to the same Gaussian-chord mean. -/
theorem
    abs_frozenHiddenTaylorCosineCovariance_trigFive_sub_kernel_lt_of_mem
    {n r : ℕ} (hn : n ≠ 0)
    (M : ℕ) (epsilon : ℝ) {z : InitializationCoordinate n r → ℝ}
    (hgood : z ∈ initializationFrozenHiddenTaylorSineCosineCenteredCovarianceMatrixGoodEvent
      M trigonometricFiveTests epsilon) (i j : Fin 5) :
    |inner ℝ
        (frozenHiddenTaylorConditionalCosineCovariance n r M
          (nonAmplitudeEnvironmentTuple n r z) (trigonometricFiveTestL2 i))
        (trigonometricFiveTestL2 j) -
        ∫ x, ∫ y, outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M
          (outerFeatureMatrixEnvironmentTuple n r z) x y *
          trigonometricFiveTest i x * trigonometricFiveTest j y ∂normalizedIntervalMeasure
        ∂normalizedIntervalMeasure| < epsilon := by
  rw [← outerFeatureMatrixFiberFrozenHiddenTaylorCosineBilinearMean_eq_kernel hn M
    (outerFeatureMatrixEnvironmentTuple n r z) i j]
  exact abs_inner_frozenHiddenTaylorConditionalCosineCovariance_apply_sub_bilinearMean_lt_of_mem
    M trigonometricFiveTests epsilon hgood i j

/-- The literal frozen cosine covariance restricted to five deterministic
test directions. -/
def initializationFrozenHiddenTaylorCosineCovarianceFiveTestMatrix
    (n r M : ℕ) (tests : Fin 5 → Lp ℝ 2 normalizedIntervalMeasure)
    (z : InitializationCoordinate n r → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j ↦ inner ℝ
    (frozenHiddenTaylorConditionalCosineCovariance n r M
      (nonAmplitudeEnvironmentTuple n r z) (tests i)) (tests j)

/-- The exact complete-row product-fibre mean matrix for the five frozen
cosine covariance tests. -/
def initializationFrozenHiddenTaylorCosineFibreMeanFiveTestMatrix
    (n r M : ℕ) (tests : Fin 5 → Lp ℝ 2 normalizedIntervalMeasure)
    (z : InitializationCoordinate n r → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j ↦ outerFeatureMatrixFiberFrozenHiddenTaylorCosineBilinearMean M
    (outerFeatureMatrixEnvironmentTuple n r z) (tests i) (tests j)

/-- The simultaneous good event transfers any five-dimensional frozen cosine
fibre-mean quadratic margin to the literal covariance, losing `5 * epsilon`.
The supplied fibre-mean margin is the remaining population analytic input. -/
theorem initializationFrozenHiddenTaylorCosineCovarianceFiveTestMatrix_quadratic_lower_of_mem
    {n r M : ℕ} (tests : Fin 5 → Lp ℝ 2 normalizedIntervalMeasure)
    {z : InitializationCoordinate n r → ℝ} {gamma epsilon : ℝ}
    (hlower : ∀ x,
      gamma * dotProduct x x ≤ dotProduct x
        (Matrix.mulVec
          (initializationFrozenHiddenTaylorCosineFibreMeanFiveTestMatrix n r M tests z) x))
    (hepsilon : 0 ≤ epsilon)
    (hgood : z ∈ initializationFrozenHiddenTaylorSineCosineCenteredCovarianceMatrixGoodEvent
      M tests epsilon) (x : Fin 5 → ℝ) :
    (gamma - 5 * epsilon) * dotProduct x x ≤ dotProduct x
      (Matrix.mulVec
        (initializationFrozenHiddenTaylorCosineCovarianceFiveTestMatrix n r M tests z) x) := by
  apply Matrix.quadratic_lower_finFive_of_entrywise_abs_sub_le
    (initializationFrozenHiddenTaylorCosineFibreMeanFiveTestMatrix n r M tests z)
    (initializationFrozenHiddenTaylorCosineCovarianceFiveTestMatrix n r M tests z)
    hlower hepsilon
  intro i j
  simpa only [initializationFrozenHiddenTaylorCosineCovarianceFiveTestMatrix,
    initializationFrozenHiddenTaylorCosineFibreMeanFiveTestMatrix] using
    (abs_inner_frozenHiddenTaylorConditionalCosineCovariance_apply_sub_bilinearMean_lt_of_mem
      M tests epsilon hgood i j).le

/-- The literal frozen sine covariance restricted to five deterministic test
directions. -/
def initializationFrozenHiddenTaylorSineCovarianceFiveTestMatrix
    (n r M : ℕ) (tests : Fin 5 → Lp ℝ 2 normalizedIntervalMeasure)
    (z : InitializationCoordinate n r → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j ↦ inner ℝ
    (frozenHiddenTaylorConditionalSineCovariance n r M
      (nonAmplitudeEnvironmentTuple n r z) (tests i)) (tests j)

/-- The exact complete-row product-fibre mean matrix for the five frozen
sine covariance tests. -/
def initializationFrozenHiddenTaylorSineFibreMeanFiveTestMatrix
    (n r M : ℕ) (tests : Fin 5 → Lp ℝ 2 normalizedIntervalMeasure)
    (z : InitializationCoordinate n r → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j ↦ outerFeatureMatrixFiberFrozenHiddenTaylorSineBilinearMean M
    (outerFeatureMatrixEnvironmentTuple n r z) (tests i) (tests j)

/-- The simultaneous good event transfers any five-dimensional frozen sine
fibre-mean quadratic margin to the literal covariance, losing `5 * epsilon`.
The supplied fibre-mean margin is the remaining population analytic input. -/
theorem initializationFrozenHiddenTaylorSineCovarianceFiveTestMatrix_quadratic_lower_of_mem
    {n r M : ℕ} (tests : Fin 5 → Lp ℝ 2 normalizedIntervalMeasure)
    {z : InitializationCoordinate n r → ℝ} {gamma epsilon : ℝ}
    (hlower : ∀ x,
      gamma * dotProduct x x ≤ dotProduct x
        (Matrix.mulVec
          (initializationFrozenHiddenTaylorSineFibreMeanFiveTestMatrix n r M tests z) x))
    (hepsilon : 0 ≤ epsilon)
    (hgood : z ∈ initializationFrozenHiddenTaylorSineCosineCenteredCovarianceMatrixGoodEvent
      M tests epsilon) (x : Fin 5 → ℝ) :
    (gamma - 5 * epsilon) * dotProduct x x ≤ dotProduct x
      (Matrix.mulVec
        (initializationFrozenHiddenTaylorSineCovarianceFiveTestMatrix n r M tests z) x) := by
  apply Matrix.quadratic_lower_finFive_of_entrywise_abs_sub_le
    (initializationFrozenHiddenTaylorSineFibreMeanFiveTestMatrix n r M tests z)
    (initializationFrozenHiddenTaylorSineCovarianceFiveTestMatrix n r M tests z)
    hlower hepsilon
  intro i j
  simpa only [initializationFrozenHiddenTaylorSineCovarianceFiveTestMatrix,
    initializationFrozenHiddenTaylorSineFibreMeanFiveTestMatrix] using
    (abs_inner_frozenHiddenTaylorConditionalSineCovariance_apply_sub_bilinearMean_lt_of_mem
      M tests epsilon hgood i j).le

/-- The simultaneous finite-test covariance event gives both literal
entrywise deviations from their respective complete-row product-fibre means. -/
theorem frozenHiddenTaylorSineCosineCovariance_entrywise_close_to_fibreMeans_of_mem
    {n r : ℕ} {ι : Type*} [Fintype ι]
    (M : ℕ) (tests : ι → Lp ℝ 2 normalizedIntervalMeasure) (epsilon : ℝ)
    {z : InitializationCoordinate n r → ℝ}
    (hgood : z ∈ initializationFrozenHiddenTaylorSineCosineCenteredCovarianceMatrixGoodEvent
      M tests epsilon) :
    (∀ i j,
      |inner ℝ
          (frozenHiddenTaylorConditionalCosineCovariance n r M
            (nonAmplitudeEnvironmentTuple n r z) (tests i))
          (tests j) -
          outerFeatureMatrixFiberFrozenHiddenTaylorCosineBilinearMean M
            (outerFeatureMatrixEnvironmentTuple n r z) (tests i) (tests j)| < epsilon) ∧
    (∀ i j,
      |inner ℝ
          (frozenHiddenTaylorConditionalSineCovariance n r M
            (nonAmplitudeEnvironmentTuple n r z) (tests i))
          (tests j) -
          outerFeatureMatrixFiberFrozenHiddenTaylorSineBilinearMean M
            (outerFeatureMatrixEnvironmentTuple n r z) (tests i) (tests j)| < epsilon) := by
  constructor
  · intro i j
    exact abs_inner_frozenHiddenTaylorConditionalCosineCovariance_apply_sub_bilinearMean_lt_of_mem
      M tests epsilon hgood i j
  · intro i j
    exact abs_inner_frozenHiddenTaylorConditionalSineCovariance_apply_sub_bilinearMean_lt_of_mem
      M tests epsilon hgood i j

end

end MMNNTrain
