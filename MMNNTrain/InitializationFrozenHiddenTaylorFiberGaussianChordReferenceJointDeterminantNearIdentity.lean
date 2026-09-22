import MMNNTrain.InitializationFrozenHiddenTaylorFiberGaussianChordReferenceJointDeterminantTail
import MMNNTrain.InitializationOuterFeatureMatrixFiberGaussianChordReferenceFiveTestMatrixPositive

/-!
Near-identity specialization of the joint frozen-covariance determinant
certificate.  The normalized Gaussian-chord reference determinant is already
known to be positive for widths `5 + m` and ranks `1 + s`; this wrapper feeds
that standard fact into the joint finite-tail theorem and removes the
otherwise repeated determinant premise.
-/

namespace MMNNTrain

open MeasureTheory
open scoped ENNReal

noncomputable section

theorem exists_nearIdentity_frozenHiddenTaylorSineCosineReferenceDeterminantGoodEvent
    {m s N : ℕ} (B A W H profileEpsilon deviation tau : ℝ) (hN : 0 < N)
    (hcenter : 1 ≤ ((5 + m : ℕ) + 1) * H)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hprofileEpsilon : 0 ≤ profileEpsilon) (hdeviation : 0 ≤ deviation)
    (hdeviation_lt_reference : ∀ x ∈ compactifiedChordSourceGrid N,
      ∀ y ∈ compactifiedChordSourceGrid N,
        deviation < initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel
          (5 + m) (1 + s) x y)
    (htau : 0 ≤ tau) (M : ℕ) (epsilon : ℝ)
    (hsmall : initializationFrozenHiddenTaylorGaussianChordUniformError
      (5 + m) (1 + s) M H ≤ 1)
    (hepsilon : 0 ≤ epsilon) :
    ∃ rho : Matrix (Fin 5) (Fin 5) ℝ, (∀ i j, 0 < rho i j) ∧
      (∀ z ∈ initializationFrozenHiddenTaylorSineCosineReferenceDeterminantGoodEvent
        (5 + m) (1 + s) N M B A W H epsilon deviation tau,
        (∀ i j : Fin 5,
          ((5 + m : ℕ) : ℝ) * (epsilon +
            4 * (initializationFrozenHiddenTaylorGaussianChordUniformError
              (5 + m) (1 + s) M H +
              (deviation +
                initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
                  (5 + m) (1 + s) N tau))) < rho i j) →
        (initializationOuterFeatureMatrixFiberFivePopulationReference (5 + m) (1 + s)).det / 2 ≤
          (((5 + m : ℕ) : ℝ) •
            initializationFrozenHiddenTaylorCosineCovarianceFiveTestMatrix
              (5 + m) (1 + s) M trigonometricFiveTests z).det ∧
        (initializationOuterFeatureMatrixFiberFivePopulationReference (5 + m) (1 + s)).det / 2 ≤
          (((5 + m : ℕ) : ℝ) •
            initializationFrozenHiddenTaylorSineCovarianceFiveTestMatrix
              (5 + m) (1 + s) M trigonometricFiveTests z).det) ∧
      (initializationProbabilitySpace (5 + m) (1 + s) :
        Measure (InitializationCoordinate (5 + m) (1 + s) → ℝ))
          (initializationFrozenHiddenTaylorSineCosineReferenceDeterminantGoodEvent
            (5 + m) (1 + s) N M B A W H epsilon deviation tau)ᶜ ≤
        initializationFrozenHiddenTaylorSineCosineReferenceDeterminantFailureCharge
          (5 + m) (1 + s) N B A W H profileEpsilon deviation tau epsilon := by
  have hn : 5 + m ≠ 0 := by omega
  have hk : Fin (5 + m) := ⟨0, by omega⟩
  exact exists_initializationFrozenHiddenTaylorSineCosineReferenceDeterminantGoodEvent
    hk B A W H profileEpsilon deviation tau hn (by omega) hN hcenter hB hA hW hH
    hprofileEpsilon hdeviation hdeviation_lt_reference htau M epsilon hsmall hepsilon
    (det_initializationOuterFeatureMatrixFiberFivePopulationReference_pos_nearIdentityFiveWidth m s)

end

end MMNNTrain
