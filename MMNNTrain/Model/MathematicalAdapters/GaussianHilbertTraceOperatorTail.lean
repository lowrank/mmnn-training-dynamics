import MMNNTrain.Initialization.ProbabilityBounds.InitializationFiniteGaussianSynthesisNormTail

/-!
# Gaussian Hilbert norm concentration from trace and operator bounds

For a finite Hilbert synthesis of the standardized output amplitudes, the
covariance is one third of `S S*`. A trace bound controls the sum of source
eigenvalues, while an operator bound controls each eigenvalue separately.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The source eigenvalues of an ordinary Hilbert norm are bounded by the
operator norm of the Hilbert covariance. -/
theorem finiteHilbertNormSpectral_eigenvalue_le_covarianceBound
    {n r : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (S : InitialAmplitudeEuclideanSpace n →L[ℝ] H)
    (hn : n ≠ 0) {B : ℝ}
    (hcov : ‖(1 / 3 : ℝ) • (S.comp (ContinuousLinearMap.adjoint S))‖ ≤ B)
    (k : Fin n) :
    (finiteSourceCovarianceResolventQuadraticSpectralDiagonalization (r := r)
      0 S 1 (by norm_num) hn).eigenvalue k ≤ 3 * B := by
  have hnorm : ‖S‖ ^ 2 ≤ 3 * B := by
    have hgram : ‖S.comp (ContinuousLinearMap.adjoint S)‖ = ‖S‖ ^ 2 := by
      have h := ContinuousLinearMap.norm_adjoint_comp_self
        (ContinuousLinearMap.adjoint S)
      rw [ContinuousLinearMap.adjoint_adjoint] at h
      simpa only [LinearIsometryEquiv.norm_map, pow_two] using h
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num :
      (0 : ℝ) ≤ 1 / 3), hgram] at hcov
    nlinarith
  apply finiteSourceCovarianceResolventQuadraticSpectral_eigenvalue_le_of_energy_bound
    (0 : InitialAmplitudeEuclideanSpace n →L[ℝ] H) S 1 (by norm_num) hn (3 * B)
  intro x
  have hresolvent := finiteRankCovarianceResolvent_quadratic_le_norm_sq
    (0 : InitialAmplitudeEuclideanSpace n →L[ℝ] H) (by norm_num : (0 : ℝ) < 1) (S x)
  have hSx : ‖S x‖ ≤ ‖S‖ * ‖x‖ := S.le_opNorm x
  have hSq : ‖S x‖ ^ 2 ≤ (‖S‖ * ‖x‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg S) (norm_nonneg x))).mpr hSx
  calc
    inner ℝ (finiteRankCovarianceResolvent 0 1 (by norm_num) (S x)) (S x) ≤
        ‖S x‖ ^ 2 := by simpa only [div_one, one_mul] using hresolvent
    _ ≤ (‖S‖ * ‖x‖) ^ 2 := hSq
    _ = ‖S‖ ^ 2 * ‖x‖ ^ 2 := by ring
    _ ≤ (3 * B) * ‖x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hnorm (sq_nonneg _)

/-- If the Gaussian covariance has trace at most `K` and operator norm at
most `K / r`, its squared Hilbert norm exceeds `6 K` with probability at most
`exp (-r)`. The trace hypothesis is written as the equivalent column-energy
bound, making the finite-dimensional synthesis interface explicit. -/
theorem measureReal_finiteHilbertGaussian_norm_sq_ge_six_trace_exp_neg_rank
    {n r : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (S : InitialAmplitudeEuclideanSpace n →L[ℝ] H)
    (hn : n ≠ 0) (hr : 0 < r) {K : ℝ} (hK : 0 < K)
    (htrace : ∑ k : Fin n,
      ‖S (EuclideanSpace.basisFun (Fin n) ℝ k)‖ ^ 2 ≤ 3 * K)
    (hcov : ‖(1 / 3 : ℝ) • (S.comp (ContinuousLinearMap.adjoint S))‖ ≤
      K / (r : ℝ)) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      {z | 6 * K ≤
        ‖S (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ ^ 2} ≤
      Real.exp (-(r : ℝ)) := by
  let T : InitialAmplitudeEuclideanSpace n →L[ℝ] H := 0
  have hmatrixTrace :
      (finiteSourceCovarianceResolventQuadraticMatrix T S 1 (by norm_num)).trace ≤
        3 * K := by
    have h := finiteSourceCovarianceResolventQuadraticMatrix_trace_le_hilbertSchmidt_sq_div
      T S (by norm_num : (0 : ℝ) < 1)
    rw [euclideanBasisHilbertSchmidtNorm_sq] at h
    have h' :
        (finiteSourceCovarianceResolventQuadraticMatrix T S 1 (by norm_num)).trace ≤
          ∑ k : Fin n, ‖S (EuclideanSpace.basisFun (Fin n) ℝ k)‖ ^ 2 := by
      simpa only [div_one] using h
    exact h'.trans htrace
  have heigen (k : Fin n) :
      (finiteSourceCovarianceResolventQuadraticSpectralDiagonalization (r := r)
        T S 1 (by norm_num) hn).eigenvalue k ≤ 3 * (K / (r : ℝ)) :=
    finiteHilbertNormSpectral_eigenvalue_le_covarianceBound S hn hcov k
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  have hc : (0 : ℝ) ≤ (r : ℝ) / (2 * K) := by positivity
  have hhalf : ((r : ℝ) / (2 * K)) * (3 * (K / (r : ℝ))) / 3 ≤ 1 / 2 := by
    field_simp [ne_of_gt hK, ne_of_gt hrpos]
    norm_num
  have htail := measureReal_finiteSourceCovarianceResolventEnergy_ge_exp_trace_of_eigenvalueBound
    T S (by norm_num : (0 : ℝ) < 1) (6 * K) ((r : ℝ) / (2 * K))
      (3 * (K / (r : ℝ))) (3 * K) hn hc heigen hhalf hmatrixTrace
  have hresolvent : finiteRankCovarianceResolvent T 1 (by norm_num) =
      ContinuousLinearMap.id ℝ H := by
    have hshift : finiteRankCovarianceShift T 1 = ContinuousLinearMap.id ℝ H := by
      ext y
      simp [T, finiteRankCovarianceShift]
    have h := finiteRankCovarianceShift_mul_resolvent T (by norm_num : (0 : ℝ) < 1)
    rw [hshift] at h
    apply ContinuousLinearMap.ext
    intro y
    have hy := congrArg (fun R : H →L[ℝ] H ↦ R y) h
    simpa only [mul_apply_eq_comp, ContinuousLinearMap.id_apply, one_apply_eq_self] using hy
  have hexponent :
      -(((r : ℝ) / (2 * K)) * (6 * K) / 2) +
        ((r : ℝ) / (2 * K)) * (3 * K) / 3 = -(r : ℝ) := by
    field_simp [ne_of_gt hK]
    ring
  simpa only [hresolvent, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq,
    hexponent] using htail

#print axioms finiteHilbertNormSpectral_eigenvalue_le_covarianceBound
#print axioms measureReal_finiteHilbertGaussian_norm_sq_ge_six_trace_exp_neg_rank

end

end MMNNTrain
