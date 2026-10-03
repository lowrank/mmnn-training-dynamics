import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorParametricScoreFamilySmallBall

/-!
The finite covariance data required by the frozen five-score small-ball
estimate. This is only a certificate interface: it does not construct the
five response coordinates or prove their uniform positive margin.
-/

namespace MMNNTrain

noncomputable section

/-- The explicit orthogonality and diagonal-floor certificate consumed by the
frozen five-coordinate candidate small-ball theorem. -/
def HasFrozenCandidateFiveFactorCertificate
    (n r M : ℕ) (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (u : Fin 5 → Fin r → ℝ)
    (s : ℝ) : Prop :=
  (∀ ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ),
    ∀ i j : Fin 5, i ≠ j →
      (∑ k, outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M ep.1 ep.2
        target (v i) k *
        outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M ep.1 ep.2
          target (v j) k) = 0 ∨
      inner ℝ
        (outerWeightNormalProjection r
          (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1)
          ((EuclideanSpace.equiv (Fin r) ℝ).symm (u i)))
        (outerWeightNormalProjection r
          (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1)
          ((EuclideanSpace.equiv (Fin r) ℝ).symm (u j))) = 0) ∧
  (∀ ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ),
    ∀ i : Fin 5,
      s ^ 2 ≤ (outerWeightVariance r : ℝ) *
        (∑ k, outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M ep.1 ep.2
          target (v i) k ^ 2) *
        ‖outerWeightNormalProjection r
          (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1)
          ((EuclideanSpace.equiv (Fin r) ℝ).symm (u i))‖ ^ 2)

/-- The same finite covariance certificate, required only on a selected measurable
environment event.  Its complement is charged by the eventwise kernel integration lemma. -/
def HasFrozenCandidateFiveFactorCertificateOn
    (n r M : ℕ) (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (u : Fin 5 → Fin r → ℝ)
    (s : ℝ) (E : Set (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ))) : Prop :=
  ∀ ep ∈ E,
    (∀ i j : Fin 5, i ≠ j →
      (∑ k, outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M ep.1 ep.2
        target (v i) k *
        outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M ep.1 ep.2
          target (v j) k) = 0 ∨
      inner ℝ
        (outerWeightNormalProjection r
          (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1)
          ((EuclideanSpace.equiv (Fin r) ℝ).symm (u i)))
        (outerWeightNormalProjection r
          (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1)
          ((EuclideanSpace.equiv (Fin r) ℝ).symm (u j))) = 0) ∧
    (∀ i : Fin 5,
      s ^ 2 ≤ (outerWeightVariance r : ℝ) *
        (∑ k, outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M ep.1 ep.2
          target (v i) k ^ 2) *
        ‖outerWeightNormalProjection r
          (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1)
          ((EuclideanSpace.equiv (Fin r) ℝ).symm (u i))‖ ^ 2)

end

end MMNNTrain
