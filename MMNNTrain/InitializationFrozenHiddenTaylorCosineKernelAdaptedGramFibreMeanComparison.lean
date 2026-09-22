import MMNNTrain.InitializationFrozenHiddenTaylorConditionalCosineKernelAdaptedGram
import MMNNTrain.InitializationFrozenHiddenTaylorFiberSineCosineCovarianceMatrixGoodEvent

/-!
# Exact fibre-mean comparison for the cosine-kernel-adapted Gram

The existing sine--cosine covariance event controls any fixed finite `L²`
test family.  This module records the exact entrywise adapter needed by the
kernel-adapted Gram, while keeping explicit the identification of its random
cosine images with that fixed test family.  In particular, it does not apply
a fixed-test Hoeffding theorem to tests depending on the same sampled rows.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The deterministic complete-row fibre mean corresponding to a five-test
realization of the section-weighted cosine-kernel images.  The factor `1/3`
is the initialized amplitude covariance appearing in the adapted analysis
matrix. -/
def frozenHiddenTaylorCosineKernelAdaptedFibreMeanMatrix
    {n r : ℕ} (M : ℕ)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (tests : Fin 5 → Lp ℝ 2 normalizedIntervalMeasure) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j ↦ (1 / 3 : ℝ) *
    outerFeatureMatrixFiberFrozenHiddenTaylorSineBilinearMean M e (tests i) (tests j)

/-- On the existing simultaneous covariance event, an adapted Gram whose
entries are represented by one fixed sine-covariance test family is close
entrywise to its exact conditional fibre mean. -/
theorem
    abs_frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram_sub_fibreMean_lt_of_mem
    {n r M : ℕ} (v : ℝ → ℝ) (hv : Continuous v)
    (phi tests : Fin 5 → Lp ℝ 2 normalizedIntervalMeasure)
    (epsilon : ℝ) {z : InitializationCoordinate n r → ℝ}
    (hidentify : ∀ i j,
      frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
          (n := n) (r := r) (M := M) (nonAmplitudeEnvironmentTuple n r z)
          v hv phi i j =
        (1 / 3 : ℝ) * inner ℝ
          (frozenHiddenTaylorConditionalSineCovariance n r M
            (nonAmplitudeEnvironmentTuple n r z) (tests i)) (tests j))
    (hgood : z ∈
      initializationFrozenHiddenTaylorSineCosineCenteredCovarianceMatrixGoodEvent
        M tests epsilon) (i j : Fin 5) :
    |frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
          (n := n) (r := r) (M := M) (nonAmplitudeEnvironmentTuple n r z)
          v hv phi i j -
        frozenHiddenTaylorCosineKernelAdaptedFibreMeanMatrix M
          (outerFeatureMatrixEnvironmentTuple n r z) tests i j| <
      (1 / 3 : ℝ) * epsilon := by
  rw [hidentify i j]
  unfold frozenHiddenTaylorCosineKernelAdaptedFibreMeanMatrix
  rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)]
  exact mul_lt_mul_of_pos_left
    (abs_inner_frozenHiddenTaylorConditionalSineCovariance_apply_sub_bilinearMean_lt_of_mem
      M tests epsilon hgood i j) (by norm_num)

/-- Matrix form of the preceding comparison.  It is directly consumable by
the standard five-by-five determinant perturbation lemmas. -/
theorem
    abs_frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram_sub_fibreMean_le_of_mem
    {n r M : ℕ} (v : ℝ → ℝ) (hv : Continuous v)
    (phi tests : Fin 5 → Lp ℝ 2 normalizedIntervalMeasure)
    {epsilon : ℝ} (_hepsilon : 0 ≤ epsilon)
    {z : InitializationCoordinate n r → ℝ}
    (hidentify : ∀ i j,
      frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
          (n := n) (r := r) (M := M) (nonAmplitudeEnvironmentTuple n r z)
          v hv phi i j =
        (1 / 3 : ℝ) * inner ℝ
          (frozenHiddenTaylorConditionalSineCovariance n r M
            (nonAmplitudeEnvironmentTuple n r z) (tests i)) (tests j))
    (hgood : z ∈
      initializationFrozenHiddenTaylorSineCosineCenteredCovarianceMatrixGoodEvent
        M tests epsilon) :
    ∀ i j,
      |frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
          (n := n) (r := r) (M := M) (nonAmplitudeEnvironmentTuple n r z)
          v hv phi i j -
        frozenHiddenTaylorCosineKernelAdaptedFibreMeanMatrix M
          (outerFeatureMatrixEnvironmentTuple n r z) tests i j| ≤
        epsilon / 3 := by
  intro i j
  have hlt :=
    abs_frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram_sub_fibreMean_lt_of_mem
      v hv phi tests epsilon hidentify hgood i j
  have hscale : (1 / 3 : ℝ) * epsilon = epsilon / 3 := by ring
  rw [hscale] at hlt
  exact hlt.le

/-- The adapted Gram inherits any quadratic margin of its deterministic
fibre-mean matrix, losing at most `5 * (epsilon / 3)`. -/
theorem
    frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram_quadratic_lower_of_mem
    {n r M : ℕ} (v : ℝ → ℝ) (hv : Continuous v)
    (phi tests : Fin 5 → Lp ℝ 2 normalizedIntervalMeasure)
    {gamma epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    {z : InitializationCoordinate n r → ℝ}
    (hidentify : ∀ i j,
      frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
          (n := n) (r := r) (M := M) (nonAmplitudeEnvironmentTuple n r z)
          v hv phi i j =
        (1 / 3 : ℝ) * inner ℝ
          (frozenHiddenTaylorConditionalSineCovariance n r M
            (nonAmplitudeEnvironmentTuple n r z) (tests i)) (tests j))
    (hgood : z ∈
      initializationFrozenHiddenTaylorSineCosineCenteredCovarianceMatrixGoodEvent
        M tests epsilon)
    (hlower : ∀ x,
      gamma * dotProduct x x ≤ dotProduct x
        (Matrix.mulVec
          (frozenHiddenTaylorCosineKernelAdaptedFibreMeanMatrix M
            (outerFeatureMatrixEnvironmentTuple n r z) tests) x))
    (x : Fin 5 → ℝ) :
    (gamma - 5 * (epsilon / 3)) * dotProduct x x ≤ dotProduct x
      (Matrix.mulVec
        (frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
          (n := n) (r := r) (M := M) (nonAmplitudeEnvironmentTuple n r z)
          v hv phi) x) := by
  apply Matrix.quadratic_lower_finFive_of_entrywise_abs_sub_le
    (frozenHiddenTaylorCosineKernelAdaptedFibreMeanMatrix M
      (outerFeatureMatrixEnvironmentTuple n r z) tests)
    (frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
      (n := n) (r := r) (M := M) (nonAmplitudeEnvironmentTuple n r z)
      v hv phi)
    hlower
  · positivity
  · exact abs_frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram_sub_fibreMean_le_of_mem
      v hv phi tests hepsilon hidentify hgood

end

end MMNNTrain
