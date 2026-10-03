import MMNNTrain.Scaffold.LinearAlgebra.FiniteFiveMatrixDeterminantStability
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorFiberGaussianChordReferenceTail

/-!
The finite five-test determinant margin on the literal frozen covariance
event.

The reference-tail module already puts both the frozen sine and cosine
five-test covariance matrices in the same entrywise neighbourhood of the
positive Gaussian-chord reference.  This file performs the remaining finite
matrix stability step once, with one common neighbourhood for both factors.
It contains no parameter choice or probability estimate.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- A positive five-test reference determinant gives one common entrywise
neighbourhood on which both scaled literal frozen covariance matrices retain
at least half of that determinant. -/
theorem
    exists_scaledFrozenHiddenTaylorSineCosineCovariance_det_lower_of_referenceGoodEvent
    {n r N : ℕ} (hn : n ≠ 0) (B A W H : ℝ)
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H) (M : ℕ) (epsilon : ℝ)
    {deviation tau : ℝ} (hdeviation : 0 ≤ deviation) (htau : 0 ≤ tau)
    (hsmall : initializationFrozenHiddenTaylorGaussianChordUniformError n r M H ≤ 1)
    (hreference : 0 <
      (initializationOuterFeatureMatrixFiberFivePopulationReference n r).det) :
    ∃ rho : Matrix (Fin 5) (Fin 5) ℝ, (∀ i j, 0 < rho i j) ∧
      ∀ {z : InitializationCoordinate n r → ℝ},
        z ∈ initializationFrozenHiddenTaylorSineCosineCenteredCovarianceMatrixGoodEvent
          M trigonometricFiveTests epsilon →
        z ∈ initializationFrozenHiddenTaylorGaussianChordReferenceGoodEvent
          n r N B A W H deviation tau →
        (∀ i j : Fin 5,
          (n : ℝ) * (epsilon +
            4 * (initializationFrozenHiddenTaylorGaussianChordUniformError n r M H +
              (deviation +
                initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
                  n r N tau))) < rho i j) →
        (initializationOuterFeatureMatrixFiberFivePopulationReference n r).det / 2 ≤
          ((n : ℝ) • initializationFrozenHiddenTaylorCosineCovarianceFiveTestMatrix n r M
            trigonometricFiveTests z).det ∧
        (initializationOuterFeatureMatrixFiberFivePopulationReference n r).det / 2 ≤
          ((n : ℝ) • initializationFrozenHiddenTaylorSineCovarianceFiveTestMatrix n r M
            trigonometricFiveTests z).det := by
  obtain ⟨rho, hrho, hstable⟩ :=
    exists_finiteFiveMatrixEntrywiseClose_det_lower_half_of_det_pos
      (initializationOuterFeatureMatrixFiberFivePopulationReference n r) hreference
  refine ⟨rho, hrho, ?_⟩
  intro z hfinite hjoint hbudget
  constructor
  · apply hstable
    exact
      finiteFiveMatrixEntrywiseClose_reference_scaledFrozenHiddenTaylorCosineCovariance_of_mem
        hn B A W H hcenter M epsilon hfinite hdeviation htau hsmall hjoint rho hbudget
  · apply hstable
    exact
      finiteFiveMatrixEntrywiseClose_reference_scaledFrozenHiddenTaylorSineCovariance_of_mem
        hn B A W H hcenter M epsilon hfinite hdeviation htau hsmall hjoint rho hbudget

end

end MMNNTrain
