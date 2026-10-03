import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorFiberCovarianceBilinearFiniteTest

/-!
Finite-matrix concentration for literal frozen cosine covariance tests.

The matrix layer is only a reindexing of the polarized bilinear Hoeffding
event.  It exposes the entrywise empirical-minus-fibre-mean covariance error
for a finite test family, leaving chart nets and population comparison to the
analytic tail argument.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The finite matrix of centered literal frozen cosine covariance entries on
one complete outer-row fibre. -/
def outerFeatureMatrixFiberFrozenHiddenTaylorCosineCenteredCovarianceMatrix
    {n r : ℕ} {ι : Type*} [Fintype ι]
    (M : ℕ)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (tests : ι → Lp ℝ 2 normalizedIntervalMeasure)
    (rows : Fin n → ℝ × (Fin r → ℝ)) : Matrix ι ι ℝ :=
  fun i j ↦ outerFeatureMatrixFiberFrozenHiddenTaylorCosineBilinearCenteredDeviation
    M e (tests i) (tests j) rows

/-- The finite matrix bad event is the simultaneous two-sided polarized
deviation event over every ordered pair of test directions. -/
def outerFeatureMatrixFiberFrozenHiddenTaylorCosineCenteredCovarianceMatrixBadEvent
    {n r : ℕ} {ι : Type*} [Fintype ι]
    (M : ℕ)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (tests : ι → Lp ℝ 2 normalizedIntervalMeasure) (epsilon : ℝ) :
    Set (Fin n → ℝ × (Fin r → ℝ)) :=
  outerFeatureMatrixFiberFrozenHiddenTaylorCosineBilinearFiniteTwoSidedBadEvent M e
    (fun ij : ι × ι ↦ tests ij.1) (fun ij : ι × ι ↦ tests ij.2) epsilon

/-- Each centered matrix entry is exactly the literal conditional covariance
entry minus its complete-row fibre mean. -/
theorem outerFeatureMatrixFiberFrozenHiddenTaylorCosineCenteredCovarianceMatrix_apply_eq
    {n r M : ℕ} {ι : Type*} [Fintype ι]
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (tests : ι → Lp ℝ 2 normalizedIntervalMeasure)
    (rows : Fin n → ℝ × (Fin r → ℝ)) (i j : ι) :
    outerFeatureMatrixFiberFrozenHiddenTaylorCosineCenteredCovarianceMatrix M e tests rows i j =
      inner ℝ
        (frozenHiddenTaylorConditionalCosineCovariance n r M
          (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e rows))
          (tests i))
        (tests j) -
        outerFeatureMatrixFiberFrozenHiddenTaylorCosineBilinearMean M e (tests i) (tests j) := by
  unfold outerFeatureMatrixFiberFrozenHiddenTaylorCosineCenteredCovarianceMatrix
  symm
  exact
    inner_frozenHiddenTaylorConditionalCosineCovariance_apply_bilinear_sub_bilinearMean_eq
      e rows (tests i) (tests j)

/-- Outside the finite matrix bad event, every centered covariance entry has
absolute value strictly below the selected threshold. -/
theorem abs_outerFeatureMatrixFiberFrozenHiddenTaylorCosineCenteredCovarianceMatrix_apply_lt
    {n r : ℕ} {ι : Type*} [Fintype ι]
    (M : ℕ)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (tests : ι → Lp ℝ 2 normalizedIntervalMeasure) (epsilon : ℝ)
    (rows : Fin n → ℝ × (Fin r → ℝ))
    (hrows : rows ∉
      outerFeatureMatrixFiberFrozenHiddenTaylorCosineCenteredCovarianceMatrixBadEvent
        M e tests epsilon)
    (i j : ι) :
    |outerFeatureMatrixFiberFrozenHiddenTaylorCosineCenteredCovarianceMatrix
      M e tests rows i j| < epsilon := by
  have hentries : ∀ ij : ι × ι, -epsilon <
      outerFeatureMatrixFiberFrozenHiddenTaylorCosineBilinearCenteredDeviation M e
        (tests ij.1) (tests ij.2) rows ∧
      outerFeatureMatrixFiberFrozenHiddenTaylorCosineBilinearCenteredDeviation M e
        (tests ij.1) (tests ij.2) rows < epsilon := by
    exact
      (not_mem_outerFeatureMatrixFiberFrozenHiddenTaylorCosineBilinearFiniteTwoSidedBadEvent_iff
        M e (fun ij : ι × ι ↦ tests ij.1) (fun ij : ι × ι ↦ tests ij.2) epsilon rows).mp hrows
  unfold outerFeatureMatrixFiberFrozenHiddenTaylorCosineCenteredCovarianceMatrix
  exact abs_lt.mpr (hentries (i, j))

/-- Outside the finite matrix bad event, each reassembled literal conditional
covariance entry is within the threshold of its complete-row fibre mean. -/
theorem abs_inner_frozenHiddenTaylorConditionalCosineCovariance_apply_sub_bilinearMean_lt
    {n r : ℕ} {ι : Type*} [Fintype ι]
    (M : ℕ)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (tests : ι → Lp ℝ 2 normalizedIntervalMeasure) (epsilon : ℝ)
    (rows : Fin n → ℝ × (Fin r → ℝ))
    (hrows : rows ∉
      outerFeatureMatrixFiberFrozenHiddenTaylorCosineCenteredCovarianceMatrixBadEvent
        M e tests epsilon)
    (i j : ι) :
    |inner ℝ
        (frozenHiddenTaylorConditionalCosineCovariance n r M
          (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e rows))
          (tests i))
        (tests j) -
        outerFeatureMatrixFiberFrozenHiddenTaylorCosineBilinearMean M e (tests i) (tests j)| <
      epsilon := by
  simpa only [outerFeatureMatrixFiberFrozenHiddenTaylorCosineCenteredCovarianceMatrix_apply_eq]
    using
      abs_outerFeatureMatrixFiberFrozenHiddenTaylorCosineCenteredCovarianceMatrix_apply_lt
        M e tests epsilon rows hrows i j

/-- A uniform norm bound for the tests gives the polarized norm bound required
by the existing bilinear finite-family concentration theorem. -/
theorem outerFeatureMatrixFiberFrozenHiddenTaylorCosine_pairPolarization_norm_le
    {ι : Type*} (tests : ι → Lp ℝ 2 normalizedIntervalMeasure)
    {B : ℝ} (hB : ∀ i, ‖tests i‖ ≤ B) :
    ∀ q : Sum (ι × ι) (ι × ι),
      ‖outerFeatureMatrixFiberFrozenHiddenTaylorCosinePolarizationDirections
        (fun ij : ι × ι ↦ tests ij.1) (fun ij : ι × ι ↦ tests ij.2) q‖ ≤ 2 * B := by
  intro q
  rcases q with ij | ij
  · rcases ij with ⟨i, j⟩
    calc
      ‖tests i + tests j‖ ≤ ‖tests i‖ + ‖tests j‖ := norm_add_le _ _
      _ ≤ B + B := add_le_add (hB i) (hB j)
      _ = 2 * B := by ring
  · rcases ij with ⟨i, j⟩
    calc
      ‖tests i - tests j‖ ≤ ‖tests i‖ + ‖tests j‖ := norm_sub_le _ _
      _ ≤ B + B := add_le_add (hB i) (hB j)
      _ = 2 * B := by ring

/-- The finite covariance-matrix bad event has the existing polarized
Hoeffding charge, with no separate matrix concentration proof. -/
theorem
    measureReal_outerFeatureMatrixFiberFrozenHiddenTaylorCosineCenteredCovarianceMatrixBadEvent_le
    {n r : ℕ} {ι : Type*} [Fintype ι]
    (M : ℕ)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (tests : ι → Lp ℝ 2 normalizedIntervalMeasure) {B epsilon : ℝ}
    (hB : 0 ≤ B) (htests : ∀ i, ‖tests i‖ ≤ B) (hepsilon : 0 ≤ epsilon) :
    (outerFeatureMatrixFiberRowMeasure n r).real
      (outerFeatureMatrixFiberFrozenHiddenTaylorCosineCenteredCovarianceMatrixBadEvent
        M e tests epsilon) ≤
      ∑ ij : ι × ι, 4 * Real.exp (-(2 * epsilon) ^ 2 /
        (2 * ∑ _k : Fin n,
          boundedIntervalSubgaussianVariance 0 ((n : ℝ)⁻¹ * (2 * B) ^ 2))) := by
  exact
    measureReal_outerFeatureMatrixFiberFrozenHiddenTaylorCosineBilinearFiniteTwoSidedBadEvent_le
      M e (fun ij : ι × ι ↦ tests ij.1) (fun ij : ι × ι ↦ tests ij.2)
      (mul_nonneg (by norm_num) hB)
      (outerFeatureMatrixFiberFrozenHiddenTaylorCosine_pairPolarization_norm_le tests htests)
      hepsilon

end

end MMNNTrain
