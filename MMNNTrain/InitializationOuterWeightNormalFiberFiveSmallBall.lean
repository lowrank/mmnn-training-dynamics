import MMNNTrain.FiniteFiveMinorAtlas
import MMNNTrain.InitializationOuterWeightEnvironmentHiddenTaylorNormalResponse

/-!
Five-minor small-ball handoff for a frozen normal outer-weight response fiber.
Unlike the existing coordinate-factor box estimate, this wrapper permits an
arbitrary finite-dimensional linear postcomposition and arbitrary bounded test
covectors.  Its covariance representation and diagonal minor remain explicit
finite-dimensional certificates; it proves no uniform certificate or adaptive
probability bound.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real

noncomputable section

/-- A frozen five-coordinate normal-response fiber, after a prescribed finite-dimensional
linear postcomposition, obeys the norm small-ball bound once its covariance is represented by
`H H†` and five bounded test covectors give a diagonal minor with the displayed floor. -/
theorem normalResponse_measure_norm_le_of_fiveMinor
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (n r M : ℕ) (rowCoeffs : Fin 5 → Fin n → ℝ) (testCoeffs : Fin 5 → Fin r → ℝ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ))
    (T : (Fin 5 → ℝ) →L[ℝ] F) (H : E →ₗ[ℝ] F)
    (hcovariance : ∀ a b : F,
      cov[fun x ↦ inner ℝ a (T x), fun x ↦ inner ℝ b (T x);
        initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalResponseConditionalKernel
          n r M 5 rowCoeffs testCoeffs ep] =
        inner ℝ a ((H ∘ₗ H.adjoint) b))
    (a : Fin 5 → F) (diagonal : Fin 5 → ℝ) (ha_norm : ∀ i, ‖a i‖ ≤ 1)
    (hminor : fiveAdjointCovarianceMinor H a = Matrix.diagonal diagonal)
    {σ u : ℝ} (hσ : 0 < σ) (hlower : ∀ i, σ ^ 2 ≤ diagonal i) :
    initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalResponseConditionalKernel
      n r M 5 rowCoeffs testCoeffs ep {x | ‖T x‖ ≤ u} ≤
      (ENNReal.ofReal ((√(2 * Real.pi) * σ)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5 := by
  exact
    measure_norm_le_of_gaussian_covariance_eq_gram_of_fiveAdjointCovarianceMinor_eq_diagonal
      (by
        simpa only [Function.comp_apply, id_eq] using
          (initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalResponseKernel_hasGaussianLaw
            n r M 5 rowCoeffs testCoeffs ep).map_fun
            T)
      H hcovariance a diagonal ha_norm hminor hσ hlower

end

end MMNNTrain
