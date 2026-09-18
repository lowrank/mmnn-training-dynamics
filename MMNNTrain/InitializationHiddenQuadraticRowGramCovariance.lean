import MMNNTrain.FiniteFiveGramEigenvalueLowerBound
import MMNNTrain.InitializationHiddenQuadraticRankCertificateCandidate
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
The finite covariance route for the literal linear part of the quadratic
hidden-kick scores.

The literal `5 × n` coefficient row Gram is positive semidefinite, and the
covariance-normalized linearization followed by its adjoint is exactly one
third of its Euclidean realization.  A determinant lower bound and an
explicit trace upper bound therefore give a five-direction covariance
eigenfamily.  This file does not assert either quantitative premise or any
probability of the determinant event.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The literal continuous linearization is the canonical Euclidean matrix
map of its coefficient matrix. -/
theorem sourceInitialHiddenKickQuadraticLiteralLinearization_toEuclideanLin
    {n r : ℕ} (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (e : NonAmplitudeEnvironment n r) :
    (sourceInitialHiddenKickQuadraticLiteralLinearization target v a e).toLinearMap =
      (sourceInitialHiddenKickQuadraticLiteralLinearizationMatrix target v a e)
        .toEuclideanLin := by
  rfl

/-- The literal coefficient row Gram is positive semidefinite at every
frozen non-amplitude environment. -/
theorem posSemidef_sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram
    {n r : ℕ} (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (e : NonAmplitudeEnvironment n r) :
    (sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target v a e).PosSemidef := by
  rw [sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram_eq_matrix_mul_transpose]
  simpa using Matrix.posSemidef_self_mul_conjTranspose
    (sourceInitialHiddenKickQuadraticLiteralLinearizationMatrix target v a e)

/-- Before covariance scaling, the literal linearization followed by its
adjoint is exactly the Euclidean realization of its coefficient row Gram. -/
theorem sourceInitialHiddenKickQuadraticLiteralLinearization_comp_adjoint_eq_rowGram
    {n r : ℕ} (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (e : NonAmplitudeEnvironment n r) :
    (sourceInitialHiddenKickQuadraticLiteralLinearization target v a e).toLinearMap ∘ₗ
        (sourceInitialHiddenKickQuadraticLiteralLinearization target v a e).toLinearMap.adjoint =
      (sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target v a e)
        .toEuclideanLin := by
  rw [sourceInitialHiddenKickQuadraticLiteralLinearization_toEuclideanLin,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  rw [← Matrix.toLpLin_mul]
  rw [Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [← sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram_eq_matrix_mul_transpose]

/-- After the exact standardized-amplitude variance normalization, the
literal five-score covariance operator is one third of the row-Gram map. -/
theorem scaledLiteralLinearization_comp_adjoint_eq_one_third_rowGram
    {n r : ℕ} (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (e : NonAmplitudeEnvironment n r) :
    ((Real.sqrt (1 / 3 : ℝ) •
      sourceInitialHiddenKickQuadraticLiteralLinearization target v a e).toLinearMap) ∘ₗ
        ((Real.sqrt (1 / 3 : ℝ) •
          sourceInitialHiddenKickQuadraticLiteralLinearization target v a e).toLinearMap).adjoint =
      (1 / 3 : ℝ) •
        (sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target v a e)
          .toEuclideanLin := by
  let s : ℝ := Real.sqrt (1 / 3 : ℝ)
  let L := (sourceInitialHiddenKickQuadraticLiteralLinearization target v a e).toLinearMap
  have hs : s * s = 1 / 3 := by
    dsimp [s]
    rw [Real.mul_self_sqrt]
    norm_num
  change (s • L) ∘ₗ (s • L).adjoint = _
  calc
    (s • L) ∘ₗ (s • L).adjoint = (s * s) • (L ∘ₗ L.adjoint) := by
      ext x
      simp [LinearMap.comp_apply, mul_smul]
    _ = (1 / 3 : ℝ) •
        (sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target v a e)
          .toEuclideanLin := by
      rw [hs]
      exact congrArg ((1 / 3 : ℝ) • ·)
        (sourceInitialHiddenKickQuadraticLiteralLinearization_comp_adjoint_eq_rowGram
          target v a e)

/-- The Hermitian row-Gram eigenbasis diagonalizes the covariance-scaled
literal linearization, with every eigenvalue divided by three. -/
theorem scaledLiteralLinearization_comp_adjoint_apply_eigenvectorBasis
    {n r : ℕ} (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (e : NonAmplitudeEnvironment n r) (i : Fin 5) :
    (((Real.sqrt (1 / 3 : ℝ) •
      sourceInitialHiddenKickQuadraticLiteralLinearization target v a e).toLinearMap) ∘ₗ
        ((Real.sqrt (1 / 3 : ℝ) •
          sourceInitialHiddenKickQuadraticLiteralLinearization target v a e).toLinearMap).adjoint)
        ((posSemidef_sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target v a e)
          .isHermitian.eigenvectorBasis i) =
      ((1 / 3 : ℝ) *
        (posSemidef_sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target v a e)
          .isHermitian.eigenvalues i) •
        ((posSemidef_sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target v a e)
          .isHermitian.eigenvectorBasis i) := by
  rw [scaledLiteralLinearization_comp_adjoint_eq_one_third_rowGram,
    LinearMap.smul_apply]
  have heigen :
      (sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target v a e).toEuclideanLin
        ((posSemidef_sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target v a e)
          .isHermitian.eigenvectorBasis i) =
        ((posSemidef_sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target v a e)
          .isHermitian.eigenvalues i) •
          ((posSemidef_sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target v a e)
            .isHermitian.eigenvectorBasis i) := by
    rw [Matrix.toLpLin_apply, ← WithLp.toLp_smul]
    congr 1
    exact Matrix.IsHermitian.mulVec_eigenvectorBasis
      (posSemidef_sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target v a e)
        .isHermitian i
  rw [heigen, smul_smul]

/-- A determinant lower bound and an explicit trace upper bound put the
corresponding lower bound on every literal coefficient row-Gram eigenvalue. -/
theorem literalLinearizationRowGram_eigenvalue_lower_of_det_lower_trace_upper
    {n r : ℕ} (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (e : NonAmplitudeEnvironment n r) {d T : ℝ}
    (hdet : d ≤ (sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target v a e).det)
    (htrace : (sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target v a e).trace ≤ T)
    (hT : 0 < T) (i : Fin 5) :
    d / T ^ 4 ≤
      (posSemidef_sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target v a e)
        .isHermitian.eigenvalues i := by
  exact Matrix.eigenvalue_lower_fin_five_of_posSemidef_det_lower_trace_upper
    (sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target v a e)
    (posSemidef_sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target v a e)
    hdet htrace hT i

/-- The determinant-and-trace hypotheses give the five explicit covariance
eigenvalue lower bounds used by the direct Gaussian eigenfamily route. -/
theorem scaledLiteralLinearization_covarianceEigenvalue_lower_of_det_lower_trace_upper
    {n r : ℕ} (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (e : NonAmplitudeEnvironment n r) {d T : ℝ}
    (hdet : d ≤ (sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target v a e).det)
    (htrace : (sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target v a e).trace ≤ T)
    (hT : 0 < T) (i : Fin 5) :
    (1 / 3 : ℝ) * (d / T ^ 4) ≤
      (1 / 3 : ℝ) *
        (posSemidef_sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target v a e)
          .isHermitian.eigenvalues i := by
  exact mul_le_mul_of_nonneg_left
    (literalLinearizationRowGram_eigenvalue_lower_of_det_lower_trace_upper
      target v a e hdet htrace hT i) (by norm_num)

/-- The determinant-and-trace route exposes a complete five-dimensional
orthonormal covariance eigenfamily for the literal linearization, without a
separate singular-value comparison. -/
theorem exists_scaledLiteralLinearization_covarianceEigenfamily_of_det_lower_trace_upper
    {n r : ℕ} (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (e : NonAmplitudeEnvironment n r) {d T : ℝ}
    (hdet : d ≤ (sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target v a e).det)
    (htrace : (sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target v a e).trace ≤ T)
    (hT : 0 < T) :
    ∃ b : Fin 5 → EuclideanSpace ℝ (Fin 5), ∃ lambda : Fin 5 → ℝ,
      Orthonormal ℝ b ∧
        (∀ i,
          (((Real.sqrt (1 / 3 : ℝ) •
            sourceInitialHiddenKickQuadraticLiteralLinearization target v a e).toLinearMap) ∘ₗ
              ((Real.sqrt (1 / 3 : ℝ) •
                sourceInitialHiddenKickQuadraticLiteralLinearization target v a e).toLinearMap)
                .adjoint) (b i) = lambda i • b i) ∧
        ∀ i, (1 / 3 : ℝ) * (d / T ^ 4) ≤ lambda i := by
  let hG := posSemidef_sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target v a e
  refine ⟨fun i ↦ hG.isHermitian.eigenvectorBasis i,
    fun i ↦ (1 / 3 : ℝ) * hG.isHermitian.eigenvalues i, ?_, ?_, ?_⟩
  · exact hG.isHermitian.eigenvectorBasis.orthonormal
  · intro i
    exact scaledLiteralLinearization_comp_adjoint_apply_eigenvectorBasis target v a e i
  · intro i
    exact scaledLiteralLinearization_covarianceEigenvalue_lower_of_det_lower_trace_upper
      target v a e hdet htrace hT i

end

end MMNNTrain
