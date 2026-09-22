import MMNNTrain.InitializationFrozenHiddenTaylorFiberGaussianChordReferenceDeterminant

/-!
The joint finite-covariance/reference determinant event.

The literal frozen sine--cosine covariance concentration and the independent
Taylor/Gaussian-chord reference comparison are already available as separate
tails.  This module intersects those events once and records both the
determinant lower bounds and the exact summed failure charge.  It does not
choose the population reference margin or assert that the resulting charge is
small; those remain the analytic inputs of the main theorem.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The simultaneous event on which the literal sine and cosine five-test
covariances lie in the reference determinant neighbourhood. -/
def initializationFrozenHiddenTaylorSineCosineReferenceDeterminantGoodEvent
    (n r N M : ℕ) (B A W H epsilon deviation tau : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  initializationFrozenHiddenTaylorSineCosineCenteredCovarianceMatrixGoodEvent
      M trigonometricFiveTests epsilon ∩
    initializationFrozenHiddenTaylorGaussianChordReferenceGoodEvent
      n r N B A W H deviation tau

/-- The two existing failure bounds add on the joint event, with no
independence assumption. -/
theorem measure_initializationFrozenHiddenTaylorSineCosineReferenceDeterminantGoodEvent_compl_le
    {n r N : ℕ} (k : Fin n) (B A W H profileEpsilon deviation tau : ℝ)
    (hn : n ≠ 0) (hr : 0 < r) (hN : 0 < N)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hprofileEpsilon : 0 ≤ profileEpsilon) (hdeviation : 0 ≤ deviation)
    (hdeviation_lt_reference : ∀ x ∈ compactifiedChordSourceGrid N,
      ∀ y ∈ compactifiedChordSourceGrid N,
        deviation < initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y)
    (htau : 0 ≤ tau) (M : ℕ) (epsilon : ℝ) (hepsilon : 0 ≤ epsilon) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationFrozenHiddenTaylorSineCosineReferenceDeterminantGoodEvent
        n r N M B A W H epsilon deviation tau)ᶜ ≤
      (ENNReal.ofReal (∑ ij : Fin 5 × Fin 5, 4 * Real.exp (-(2 * epsilon) ^ 2 /
        (2 * ∑ _k : Fin n,
          boundedIntervalSubgaussianVariance 0 ((n : ℝ)⁻¹ * (2 * (1 : ℝ)) ^ 2)))) +
        ENNReal.ofReal (∑ ij : Fin 5 × Fin 5, 4 * Real.exp (-(2 * epsilon) ^ 2 /
          (2 * ∑ _k : Fin n,
            boundedIntervalSubgaussianVariance 0 ((n : ℝ)⁻¹ * (2 * (1 : ℝ)) ^ 2))))) +
      (ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H +
        (∑' p : Fin r × {m : ℕ // 0 < m}, factorialCauchyThresholdTail p.2).toReal) +
        ENNReal.ofReal
          (∑ x ∈ compactifiedChordSourceGrid N, ∑ y : compactifiedChordSourceGrid N,
            initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailCharge
              n r x y profileEpsilon deviation +
            2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2)))) := by
  let C := initializationFrozenHiddenTaylorSineCosineCenteredCovarianceMatrixGoodEvent
    (n := n) (r := r) M trigonometricFiveTests epsilon
  let R := initializationFrozenHiddenTaylorGaussianChordReferenceGoodEvent
    n r N B A W H deviation tau
  have hcov :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) Cᶜ ≤
        ENNReal.ofReal (∑ ij : Fin 5 × Fin 5, 4 * Real.exp (-(2 * epsilon) ^ 2 /
          (2 * ∑ _k : Fin n,
            boundedIntervalSubgaussianVariance 0 ((n : ℝ)⁻¹ * (2 * (1 : ℝ)) ^ 2)))) +
          ENNReal.ofReal (∑ ij : Fin 5 × Fin 5, 4 * Real.exp (-(2 * epsilon) ^ 2 /
            (2 * ∑ _k : Fin n,
              boundedIntervalSubgaussianVariance 0 ((n : ℝ)⁻¹ * (2 * (1 : ℝ)) ^ 2)))) := by
    dsimp only [C]
    apply measure_initializationFrozenHiddenTaylorSineCosineCenteredCovarianceMatrixGoodEvent_compl_le
      M trigonometricFiveTests (B := (1 : ℝ)) (epsilon := epsilon)
    · norm_num
    · intro i
      simpa only [trigonometricFiveTests] using
        (orthonormal_trigonometricFiveTests.norm_eq_one i).le
    · exact hepsilon
  have href :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) Rᶜ ≤
        ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H +
          (∑' p : Fin r × {m : ℕ // 0 < m}, factorialCauchyThresholdTail p.2).toReal) +
          ENNReal.ofReal
            (∑ x ∈ compactifiedChordSourceGrid N, ∑ y : compactifiedChordSourceGrid N,
              initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailCharge
                n r x y profileEpsilon deviation +
              2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2))) := by
    dsimp only [R]
    exact initializationFrozenHiddenTaylorGaussianChordReferenceGoodEvent_compl_measure_le_calibrated
      k B A W H profileEpsilon deviation tau hn hr hN hB hA hW hH hprofileEpsilon hdeviation
      hdeviation_lt_reference htau
  have hcover : (C ∩ R)ᶜ ⊆ Cᶜ ∪ Rᶜ := by
    intro z hz
    simp only [Set.mem_compl_iff, Set.mem_inter_iff, not_and_or] at hz
    exact hz
  change (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
    (C ∩ R)ᶜ ≤ _
  calc
    _ ≤ (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (Cᶜ ∪ Rᶜ) := measure_mono hcover
    _ ≤ (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) Cᶜ +
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) Rᶜ :=
      measure_union_le _ _
    _ ≤ _ := by
      exact add_le_add hcov href

/-- The joint event carries both scaled determinant lower bounds. -/
theorem exists_initializationFrozenHiddenTaylorSineCosineReferenceDeterminantGoodEvent
    {n r N : ℕ} (k : Fin n) (B A W H profileEpsilon deviation tau : ℝ)
    (hn : n ≠ 0) (hr : 0 < r) (hN : 0 < N)
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hprofileEpsilon : 0 ≤ profileEpsilon) (hdeviation : 0 ≤ deviation)
    (hdeviation_lt_reference : ∀ x ∈ compactifiedChordSourceGrid N,
      ∀ y ∈ compactifiedChordSourceGrid N,
        deviation < initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y)
    (htau : 0 ≤ tau) (M : ℕ) (epsilon : ℝ)
    (hsmall : initializationFrozenHiddenTaylorGaussianChordUniformError n r M H ≤ 1)
    (hreference : 0 <
      (initializationOuterFeatureMatrixFiberFivePopulationReference n r).det) :
    ∃ rho : Matrix (Fin 5) (Fin 5) ℝ, (∀ i j, 0 < rho i j) ∧
      (∀ z ∈ initializationFrozenHiddenTaylorSineCosineReferenceDeterminantGoodEvent
        n r N M B A W H epsilon deviation tau,
        (initializationOuterFeatureMatrixFiberFivePopulationReference n r).det / 2 ≤
          ((n : ℝ) • initializationFrozenHiddenTaylorCosineCovarianceFiveTestMatrix n r M
            trigonometricFiveTests z).det ∧
        (initializationOuterFeatureMatrixFiberFivePopulationReference n r).det / 2 ≤
          ((n : ℝ) • initializationFrozenHiddenTaylorSineCovarianceFiveTestMatrix n r M
            trigonometricFiveTests z).det) ∧
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (initializationFrozenHiddenTaylorSineCosineReferenceDeterminantGoodEvent
            n r N M B A W H epsilon deviation tau)ᶜ ≤
        (ENNReal.ofReal (∑ ij : Fin 5 × Fin 5, 4 * Real.exp (-(2 * epsilon) ^ 2 /
          (2 * ∑ _k : Fin n,
            boundedIntervalSubgaussianVariance 0 ((n : ℝ)⁻¹ * (2 * (1 : ℝ)) ^ 2)))) +
          ENNReal.ofReal (∑ ij : Fin 5 × Fin 5, 4 * Real.exp (-(2 * epsilon) ^ 2 /
            (2 * ∑ _k : Fin n,
              boundedIntervalSubgaussianVariance 0 ((n : ℝ)⁻¹ * (2 * (1 : ℝ)) ^ 2))))) +
        (ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H +
          (∑' p : Fin r × {m : ℕ // 0 < m}, factorialCauchyThresholdTail p.2).toReal) +
          ENNReal.ofReal
            (∑ x ∈ compactifiedChordSourceGrid N, ∑ y : compactifiedChordSourceGrid N,
              initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailCharge
                n r x y profileEpsilon deviation +
              2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2)))) := by
  obtain ⟨rho, hrho, hstable⟩ :=
    exists_scaledFrozenHiddenTaylorSineCosineCovariance_det_lower_of_referenceGoodEvent
      hn B A W hcenter M epsilon hdeviation htau hsmall hreference
  refine ⟨rho, hrho, ?_, ?_⟩
  · intro z hz
    exact hstable hz.1 hz.2 (by
      intro i j
      exact hrho i j)
  · exact measure_initializationFrozenHiddenTaylorSineCosineReferenceDeterminantGoodEvent_compl_le
      k B A W H profileEpsilon deviation tau hn hr hN hB hA hW hH hprofileEpsilon hdeviation
      hdeviation_lt_reference htau M epsilon (by positivity)

end

end MMNNTrain
