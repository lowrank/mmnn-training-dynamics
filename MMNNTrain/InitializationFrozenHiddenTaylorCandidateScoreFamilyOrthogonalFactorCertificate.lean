import MMNNTrain.InitializationFrozenHiddenTaylorCandidateScoreFamilyFactorCertificate

/-!
Economical deterministic adapters to the frozen five-score covariance
certificate.  They package the two natural ways to diagonalize the product
covariance: orthogonal coefficient rows or orthogonal normal test projections.
No such orthogonality or diagonal floor is constructed here.
-/

namespace MMNNTrain

noncomputable section

/-- The coefficient-row Gram factor in a frozen candidate-score covariance. -/
def initializationFrozenHiddenTaylorCandidateCoefficientGram
    (n r M : ℕ) (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) (i j : Fin 5) : ℝ :=
  ∑ k, outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M ep.1 ep.2
    target (v i) k *
    outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M ep.1 ep.2 target (v j) k

/-- The normal-projected test Gram factor in a frozen candidate-score covariance. -/
def initializationFrozenHiddenTaylorCandidateProjectedTestGram
    (n r M : ℕ) (u : Fin 5 → Fin r → ℝ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) (i j : Fin 5) : ℝ :=
  inner ℝ
    (outerWeightNormalProjection r
      (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1)
      ((EuclideanSpace.equiv (Fin r) ℝ).symm (u i)))
    (outerWeightNormalProjection r
      (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1)
      ((EuclideanSpace.equiv (Fin r) ℝ).symm (u j)))

/-- The diagonal variance factor in a frozen candidate-score covariance. -/
def initializationFrozenHiddenTaylorCandidateVarianceFactor
    (n r M : ℕ) (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (u : Fin 5 → Fin r → ℝ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) (i : Fin 5) : ℝ :=
  (outerWeightVariance r : ℝ) *
    initializationFrozenHiddenTaylorCandidateCoefficientGram n r M target v ep i i *
      ‖outerWeightNormalProjection r
        (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1)
        ((EuclideanSpace.equiv (Fin r) ℝ).symm (u i))‖ ^ 2

/-- A uniform diagonal floor for the five frozen candidate score coordinates. -/
def HasFrozenCandidateFiveDiagonalFloor
    (n r M : ℕ) (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (u : Fin 5 → Fin r → ℝ)
    (s : ℝ) : Prop :=
  ∀ ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ), ∀ i : Fin 5,
    s ^ 2 ≤ initializationFrozenHiddenTaylorCandidateVarianceFactor n r M target v u ep i

/-- All frozen coefficient rows are pairwise orthogonal in every exposed fiber. -/
def HasFrozenCandidateFiveRowOrthogonal
    (n r M : ℕ) (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) : Prop :=
  ∀ ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ),
    ∀ i j : Fin 5, i ≠ j →
      initializationFrozenHiddenTaylorCandidateCoefficientGram n r M target v ep i j = 0

/-- The five normal-projected test directions are pairwise orthogonal in every exposed fiber. -/
def HasFrozenCandidateFiveProjectedTestOrthogonal
    (n r M : ℕ) (u : Fin 5 → Fin r → ℝ) : Prop :=
  ∀ ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ),
    ∀ i j : Fin 5, i ≠ j →
      initializationFrozenHiddenTaylorCandidateProjectedTestGram n r M u ep i j = 0

/-- Pairwise coefficient-row orthogonality and the diagonal floor give the
product-factor certificate consumed by the five-score small-ball theorem. -/
theorem hasFrozenCandidateFiveFactorCertificate_of_row_orthogonal
    {n r M : ℕ} {target : ℝ → ℝ} {v : Fin 5 → ℝ → ℝ} {u : Fin 5 → Fin r → ℝ} {s : ℝ}
    (hrow : HasFrozenCandidateFiveRowOrthogonal n r M target v)
    (hdiagonal : HasFrozenCandidateFiveDiagonalFloor n r M target v u s) :
    HasFrozenCandidateFiveFactorCertificate n r M target v u s := by
  constructor
  · intro ep i j hij
    left
    simpa only [initializationFrozenHiddenTaylorCandidateCoefficientGram] using hrow ep i j hij
  · intro ep i
    simpa only [initializationFrozenHiddenTaylorCandidateCoefficientGram,
      initializationFrozenHiddenTaylorCandidateVarianceFactor, pow_two] using hdiagonal ep i

/-- Pairwise orthogonality of the projected test directions and the diagonal
floor give the product-factor certificate consumed by the five-score small-ball theorem. -/
theorem hasFrozenCandidateFiveFactorCertificate_of_projected_test_orthogonal
    {n r M : ℕ} {target : ℝ → ℝ} {v : Fin 5 → ℝ → ℝ} {u : Fin 5 → Fin r → ℝ} {s : ℝ}
    (htest : HasFrozenCandidateFiveProjectedTestOrthogonal n r M u)
    (hdiagonal : HasFrozenCandidateFiveDiagonalFloor n r M target v u s) :
    HasFrozenCandidateFiveFactorCertificate n r M target v u s := by
  constructor
  · intro ep i j hij
    right
    simpa only [initializationFrozenHiddenTaylorCandidateProjectedTestGram] using htest ep i j hij
  · intro ep i
    simpa only [initializationFrozenHiddenTaylorCandidateCoefficientGram,
      initializationFrozenHiddenTaylorCandidateVarianceFactor, pow_two] using hdiagonal ep i

end

end MMNNTrain
