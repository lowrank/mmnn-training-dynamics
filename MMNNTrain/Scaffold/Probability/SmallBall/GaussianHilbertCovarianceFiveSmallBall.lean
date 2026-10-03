import MMNNTrain.Scaffold.LinearAlgebra.FiniteRankFiveCodomainEigenfamily
import MMNNTrain.Scaffold.Probability.SmallBall.GaussianFiveCovarianceSmallBall
import Mathlib.Analysis.Normed.Module.Normalize

/-!
A finite-dimensional Hilbert-space Gaussian small-ball reduction from a fifth singular-value gap.

The covariance representation is an explicit hypothesis: this file only selects five normalized
codomain eigenvectors and applies the generic Gaussian covariance small-ball theorem.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real

noncomputable section

/-- If the covariance of a Gaussian Hilbert-valued random variable is `H H†`, then a positive
fifth singular-value margin for `H` supplies five orthonormal projections with the explicit box
small-ball estimate. -/
theorem exists_orthonormal_finFive_projection_smallBall_of_covariance_eq_gram
    {Ω E F : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    {Y : Ω → F} (hGaussian : HasGaussianLaw Y P) (H : E →ₗ[ℝ] F)
    (hcovariance : ∀ a b : F,
      cov[fun ω ↦ inner ℝ a (Y ω), fun ω ↦ inner ℝ b (Y ω); P] =
        inner ℝ a ((H ∘ₗ H.adjoint) b))
    {σ u : ℝ} (hσ : 0 < σ) (hsingular : σ ≤ H.singularValues 4) :
    ∃ a : Fin 5 → F, Orthonormal ℝ a ∧
      P {ω | ∀ i, |inner ℝ (a i) (Y ω)| ≤ u} ≤
        (ENNReal.ofReal ((√(2 * Real.pi) * σ)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5 := by
  rcases exists_five_codomainGram_eigenvectors_of_singularValue_four_lower_bound H hσ hsingular
    with ⟨x, hx_ne, hx_orthogonal, hx_eigen, hx_lower⟩
  let a : Fin 5 → F := fun i ↦ NormedSpace.normalize (H (x i))
  have ha_norm (i : Fin 5) : ‖a i‖ = 1 := by
    exact NormedSpace.norm_normalize (by simpa [a] using hx_ne i)
  have ha_orthogonal (i j : Fin 5) (hij : i ≠ j) : inner ℝ (a i) (a j) = 0 := by
    dsimp [a, NormedSpace.normalize]
    rw [real_inner_smul_left, inner_smul_right, hx_orthogonal i j hij, mul_zero]
    simp
  have ha : Orthonormal ℝ a := ⟨ha_norm, fun i j hij ↦ ha_orthogonal i j hij⟩
  have ha_eigen (i : Fin 5) :
      (H ∘ₗ H.adjoint) (a i) = H.singularValues i ^ 2 • a i := by
    simp [a, NormedSpace.normalize, hx_eigen i, smul_smul, mul_comm]
  let Z : Fin 5 → Ω → ℝ := fun i ω ↦ inner ℝ (a i) (Y ω)
  let L : F →L[ℝ] (Fin 5 → ℝ) := ContinuousLinearMap.pi (fun i ↦ innerSL ℝ (a i))
  have hZGaussian : HasGaussianLaw (fun ω ↦ (Z · ω)) P := by
    simpa [L, Z, innerSL_apply_apply] using hGaussian.map_fun L
  have hZcovariance (i j : Fin 5) (hij : i ≠ j) : cov[Z i, Z j; P] = 0 := by
    rw [show cov[Z i, Z j; P] =
      cov[fun ω ↦ inner ℝ (a i) (Y ω), fun ω ↦ inner ℝ (a j) (Y ω); P] by rfl]
    rw [hcovariance, ha_eigen j, inner_smul_right, ha.inner_eq_zero hij, mul_zero]
  have hZvariance (i : Fin 5) : σ ^ 2 ≤ Var[Z i; P] := by
    rw [← covariance_self (hZGaussian.eval i).aemeasurable]
    change σ ^ 2 ≤ cov[fun ω ↦ inner ℝ (a i) (Y ω), fun ω ↦ inner ℝ (a i) (Y ω); P]
    rw [hcovariance, ha_eigen i]
    simpa [inner_smul_right, real_inner_self_eq_norm_sq, ha.norm_eq_one] using hx_lower i
  refine ⟨a, ha, ?_⟩
  simpa [Z] using
    measure_finFive_abs_le_of_joint_hasGaussianLaw_of_covariance_eq_zero_of_sq_le_variance
      hZGaussian hZcovariance hσ hZvariance

end

end MMNNTrain


/-!
Finite-dimensional Hilbert Gaussian small balls after a deterministic shift.

The covariance and fifth-singular-value hypotheses remain those of the
centered source field.  The density estimate is uniform in the shift, which
is the form needed for affine residual fields at initialization.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real

noncomputable section

/-- A deterministic translation of a finite-dimensional Hilbert Gaussian has
the same fifth-direction small-ball estimate as its centered part. -/
theorem exists_orthonormal_finFive_projection_smallBall_const_add_of_covariance_eq_gram
    {Ω E F : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (c : F) {Y : Ω → F} (hGaussian : HasGaussianLaw Y P) (H : E →ₗ[ℝ] F)
    (hcovariance : ∀ a b : F,
      cov[fun ω ↦ inner ℝ a (Y ω), fun ω ↦ inner ℝ b (Y ω); P] =
        inner ℝ a ((H ∘ₗ H.adjoint) b))
    {σ u : ℝ} (hσ : 0 < σ) (hsingular : σ ≤ H.singularValues 4) :
    ∃ a : Fin 5 → F, Orthonormal ℝ a ∧
      P {ω | ∀ i, |inner ℝ (a i) (c + Y ω)| ≤ u} ≤
        (ENNReal.ofReal ((√(2 * Real.pi) * σ)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5 := by
  rcases exists_five_codomainGram_eigenvectors_of_singularValue_four_lower_bound H hσ hsingular
    with ⟨x, hx_ne, hx_orthogonal, hx_eigen, hx_lower⟩
  let a : Fin 5 → F := fun i ↦ NormedSpace.normalize (H (x i))
  have ha_norm (i : Fin 5) : ‖a i‖ = 1 := by
    exact NormedSpace.norm_normalize (by simpa [a] using hx_ne i)
  have ha_orthogonal (i j : Fin 5) (hij : i ≠ j) : inner ℝ (a i) (a j) = 0 := by
    dsimp [a, NormedSpace.normalize]
    rw [real_inner_smul_left, inner_smul_right, hx_orthogonal i j hij, mul_zero]
    simp
  have ha : Orthonormal ℝ a := ⟨ha_norm, fun i j hij ↦ ha_orthogonal i j hij⟩
  have ha_eigen (i : Fin 5) :
      (H ∘ₗ H.adjoint) (a i) = H.singularValues i ^ 2 • a i := by
    simp [a, NormedSpace.normalize, hx_eigen i, smul_smul, mul_comm]
  let Z : Fin 5 → Ω → ℝ := fun i ω ↦ inner ℝ (a i) (Y ω)
  let L : F →L[ℝ] (Fin 5 → ℝ) := ContinuousLinearMap.pi (fun i ↦ innerSL ℝ (a i))
  have hZGaussian : HasGaussianLaw (fun ω ↦ (Z · ω)) P := by
    simpa [L, Z, innerSL_apply_apply] using hGaussian.map_fun L
  have hZcovariance (i j : Fin 5) (hij : i ≠ j) : cov[Z i, Z j; P] = 0 := by
    rw [show cov[Z i, Z j; P] =
      cov[fun ω ↦ inner ℝ (a i) (Y ω), fun ω ↦ inner ℝ (a j) (Y ω); P] by rfl]
    rw [hcovariance, ha_eigen j, inner_smul_right, ha.inner_eq_zero hij, mul_zero]
  have hZvariance (i : Fin 5) : σ ^ 2 ≤ Var[Z i; P] := by
    rw [← covariance_self (hZGaussian.eval i).aemeasurable]
    change σ ^ 2 ≤ cov[fun ω ↦ inner ℝ (a i) (Y ω), fun ω ↦ inner ℝ (a i) (Y ω); P]
    rw [hcovariance, ha_eigen i]
    simpa [inner_smul_right, real_inner_self_eq_norm_sq, ha.norm_eq_one] using hx_lower i
  refine ⟨a, ha, ?_⟩
  simpa only [Z, inner_add_right] using measure_finFive_abs_le_of_joint_hasGaussianLaw_const_add
    (fun i ↦ inner ℝ (a i) c) hZGaussian hZcovariance hσ hZvariance

/-- In particular, the norm of an affine finite-dimensional Hilbert Gaussian
has the same fifth-power small-ball bound. -/
theorem measure_norm_const_add_le_of_hilbertGaussian_fifthMargin
    {Ω E F : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (c : F) {Y : Ω → F} (hGaussian : HasGaussianLaw Y P) (H : E →ₗ[ℝ] F)
    (hcovariance : ∀ a b : F,
      cov[fun ω ↦ inner ℝ a (Y ω), fun ω ↦ inner ℝ b (Y ω); P] =
        inner ℝ a ((H ∘ₗ H.adjoint) b))
    {σ u : ℝ} (hσ : 0 < σ) (hsingular : σ ≤ H.singularValues 4) :
    P {ω | ‖c + Y ω‖ ≤ u} ≤
      (ENNReal.ofReal ((√(2 * Real.pi) * σ)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5 := by
  obtain ⟨a, ha, hsmallBall⟩ :=
    exists_orthonormal_finFive_projection_smallBall_const_add_of_covariance_eq_gram
      c hGaussian H hcovariance hσ hsingular
  calc
    P {ω | ‖c + Y ω‖ ≤ u} ≤ P {ω | ∀ i, |inner ℝ (a i) (c + Y ω)| ≤ u} := by
      apply measure_mono
      intro ω hω i
      calc
        |inner ℝ (a i) (c + Y ω)| = ‖inner ℝ (a i) (c + Y ω)‖ := by
          rw [Real.norm_eq_abs]
        _ ≤ ‖a i‖ * ‖c + Y ω‖ := norm_inner_le_norm _ _
        _ = ‖c + Y ω‖ := by rw [ha.norm_eq_one, one_mul]
        _ ≤ u := hω
    _ ≤ _ := hsmallBall

end

end MMNNTrain
