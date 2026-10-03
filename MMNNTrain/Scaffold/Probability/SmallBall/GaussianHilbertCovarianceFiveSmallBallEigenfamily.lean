import MMNNTrain.Scaffold.Probability.SmallBall.GaussianFiveCovarianceSmallBall

/-!
Finite-dimensional Hilbert Gaussian small balls from a covariance eigenfamily.

This is the direct alternative to a singular-value interface: an orthonormal
five-family of covariance eigenvectors with a common lower eigenvalue bound
already gives the five independent scalar coordinates needed by the standard
Gaussian density estimate.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real

noncomputable section

/-- An orthonormal five-family of covariance eigenvectors with eigenvalues at
least `sigma^2` gives a shifted finite-dimensional Gaussian norm small-ball
bound. -/
theorem measure_norm_const_add_le_of_hilbertGaussian_eigenfamily
    {Ω F : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (c : F) {Y : Ω → F} (hGaussian : HasGaussianLaw Y P)
    (K : F →ₗ[ℝ] F)
    (hcovariance : ∀ a b : F,
      cov[fun ω ↦ inner ℝ a (Y ω), fun ω ↦ inner ℝ b (Y ω); P] =
        inner ℝ a (K b))
    (a : Fin 5 → F) (ha : Orthonormal ℝ a) (lambda : Fin 5 → ℝ)
    (ha_eigen : ∀ i, K (a i) = lambda i • a i)
    {sigma u : ℝ} (hsigma : 0 < sigma)
    (hlower : ∀ i, sigma ^ 2 ≤ lambda i) :
    P {ω | ‖c + Y ω‖ ≤ u} ≤
      (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5 := by
  let Z : Fin 5 → Ω → ℝ := fun i ω ↦ inner ℝ (a i) (Y ω)
  let L : F →L[ℝ] (Fin 5 → ℝ) := ContinuousLinearMap.pi (fun i ↦ innerSL ℝ (a i))
  have hZGaussian : HasGaussianLaw (fun ω ↦ (Z · ω)) P := by
    simpa [L, Z, innerSL_apply_apply] using hGaussian.map_fun L
  have hZcovariance (i j : Fin 5) (hij : i ≠ j) : cov[Z i, Z j; P] = 0 := by
    change cov[fun ω ↦ inner ℝ (a i) (Y ω), fun ω ↦ inner ℝ (a j) (Y ω); P] = 0
    rw [hcovariance, ha_eigen j, inner_smul_right, ha.inner_eq_zero hij, mul_zero]
  have hZvariance (i : Fin 5) : sigma ^ 2 ≤ Var[Z i; P] := by
    rw [← covariance_self (hZGaussian.eval i).aemeasurable]
    change sigma ^ 2 ≤ cov[fun ω ↦ inner ℝ (a i) (Y ω), fun ω ↦ inner ℝ (a i) (Y ω); P]
    rw [hcovariance, ha_eigen i]
    simpa [inner_smul_right, real_inner_self_eq_norm_sq, ha.norm_eq_one] using hlower i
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
    _ = P {ω | ∀ i, |inner ℝ (a i) c + Z i ω| ≤ u} := by
      congr 3
      ext ω
      simp only [Z, inner_add_right]
    _ ≤ (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5 := by
      exact measure_finFive_abs_le_of_joint_hasGaussianLaw_const_add
        (fun i ↦ inner ℝ (a i) c) hZGaussian hZcovariance hsigma hZvariance

end

end MMNNTrain
