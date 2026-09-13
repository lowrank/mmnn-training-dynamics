import MMNNTrain.GaussianFiveCovarianceSmallBall

/-!
# A finite five-coordinate covariance atlas

The analytic rank step can be reduced to an explicit `5 × 5` Gram calculation.
For five bounded test covectors `a i` in the target of a finite-dimensional
linear map `H`, `fiveAdjointCovarianceMinor H a` is the Gram matrix of their
adjoint images.  Thus a checked diagonal lower-bound certificate gives the
five Gaussian coordinates needed for the small-ball bound directly.  This
does not prove that a particular point/chord chart has such a certificate.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real

noncomputable section

/-- The `5 × 5` covariance minor seen by five target test covectors.  Its
`(i,j)` entry is the inner product of the adjoint images of those covectors. -/
def fiveAdjointCovarianceMinor
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (H : E →ₗ[ℝ] F) (a : Fin 5 → F) : Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j ↦ inner ℝ (H.adjoint (a i)) (H.adjoint (a j))

/-- The deterministic covariance-minor entry is the corresponding Gram entry
of the codomain covariance operator `H H†`. -/
theorem fiveAdjointCovarianceMinor_apply
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (H : E →ₗ[ℝ] F) (a : Fin 5 → F) (i j : Fin 5) :
    fiveAdjointCovarianceMinor H a i j =
      inner ℝ (a i) ((H ∘ₗ H.adjoint) (a j)) := by
  unfold fiveAdjointCovarianceMinor
  simpa [LinearMap.comp_apply] using LinearMap.adjoint_inner_left H (H.adjoint (a j)) (a i)

/-- A diagonal lower-bound certificate for the explicit five-coordinate
covariance minor gives a Gaussian small-ball estimate for the norm.  The
certificate is finite algebra: in applications its matrix equality can be
proved from a fixed five-by-five minor after the chart and whitening are
specified. -/
theorem measure_norm_le_of_gaussian_covariance_eq_gram_of_fiveAdjointCovarianceMinor_eq_diagonal
    {Ω E F : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    {Y : Ω → F} (hGaussian : HasGaussianLaw Y P) (H : E →ₗ[ℝ] F)
    (hcovariance : ∀ a b : F,
      cov[fun ω ↦ inner ℝ a (Y ω), fun ω ↦ inner ℝ b (Y ω); P] =
        inner ℝ a ((H ∘ₗ H.adjoint) b))
    (a : Fin 5 → F) (d : Fin 5 → ℝ) (ha_norm : ∀ i, ‖a i‖ ≤ 1)
    (hminor : fiveAdjointCovarianceMinor H a = Matrix.diagonal d)
    {σ u : ℝ} (hσ : 0 < σ) (hlower : ∀ i, σ ^ 2 ≤ d i) :
    P {ω | ‖Y ω‖ ≤ u} ≤
      (ENNReal.ofReal ((√(2 * Real.pi) * σ)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5 := by
  let Z : Fin 5 → Ω → ℝ := fun i ω ↦ inner ℝ (a i) (Y ω)
  let L : F →L[ℝ] (Fin 5 → ℝ) := ContinuousLinearMap.pi (fun i ↦ innerSL ℝ (a i))
  have hZGaussian : HasGaussianLaw (fun ω ↦ (Z · ω)) P := by
    simpa [L, Z, innerSL_apply_apply] using hGaussian.map_fun L
  have hZcovariance (i j : Fin 5) (hij : i ≠ j) : cov[Z i, Z j; P] = 0 := by
    change cov[fun ω ↦ inner ℝ (a i) (Y ω), fun ω ↦ inner ℝ (a j) (Y ω); P] = 0
    rw [hcovariance, ← fiveAdjointCovarianceMinor_apply, hminor]
    exact Matrix.diagonal_apply_ne d hij
  have hZvariance (i : Fin 5) : σ ^ 2 ≤ Var[Z i; P] := by
    rw [← covariance_self (hZGaussian.eval i).aemeasurable]
    change σ ^ 2 ≤ cov[fun ω ↦ inner ℝ (a i) (Y ω), fun ω ↦ inner ℝ (a i) (Y ω); P]
    rw [hcovariance, ← fiveAdjointCovarianceMinor_apply, hminor, Matrix.diagonal_apply_eq]
    exact hlower i
  calc
    P {ω | ‖Y ω‖ ≤ u} ≤ P {ω | ∀ i, |inner ℝ (a i) (Y ω)| ≤ u} := by
      apply measure_mono
      intro ω hω i
      calc
        |inner ℝ (a i) (Y ω)| = ‖inner ℝ (a i) (Y ω)‖ := by rw [Real.norm_eq_abs]
        _ ≤ ‖a i‖ * ‖Y ω‖ := norm_inner_le_norm _ _
        _ ≤ ‖Y ω‖ := mul_le_of_le_one_left (norm_nonneg _) (ha_norm i)
        _ ≤ u := hω
    _ = P {ω | ∀ i, |Z i ω| ≤ u} := by rfl
    _ ≤ (ENNReal.ofReal ((√(2 * Real.pi) * σ)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5 := by
      exact measure_finFive_abs_le_of_joint_hasGaussianLaw_of_covariance_eq_zero_of_sq_le_variance
        hZGaussian hZcovariance hσ hZvariance

end

end MMNNTrain
