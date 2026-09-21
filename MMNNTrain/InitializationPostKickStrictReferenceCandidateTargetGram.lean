import MMNNTrain.InitializationOutputCovarianceNorm
import MMNNTrain.InitializationPostKickStrictReferenceCandidateHilbertSchmidtBound
import MMNNTrain.OuterCovarianceLowerPerturbation
import MMNNTrain.TargetCenteredCoordinateCoercivity
import MMNNTrain.TargetCenteredFiniteRank
import MMNNTrain.TwoByTwoGramLowerBound
import Mathlib.Analysis.Matrix.PosDef

/-!
The literal finite target-margin certificate for the frozen-high reference.

The strict-reference construction already reduces the actual post-kick
covariance error to the source high/complement fields.  Its remaining
target-side input can be stated economically as a lower bound for one
explicit `2 x 2` determinant: the Gram of the candidate feature-map adjoint
on `span {1, target}`.  This file proves the deterministic reduction from
that determinant to a target-subspace lower covariance form.  The required
uniform positive determinant lower bound is deliberately left as the one
analytic/probabilistic assertion, rather than hidden in a parametrix record.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

namespace RealTrigPolynomial

/-- The two-coordinate target Gram of the literal frozen-high one-kick
candidate.  It is formed from the adjoint of the same candidate feature map
used in the strict-reference conditional Gaussian split. -/
noncomputable def initializationPostFirstKickStrictReferenceCandidateTargetGram
    (target : RealTrigPolynomial) {n r : ℕ} (eta : ℝ)
    (e : NonAmplitudeEnvironment n r) (high : InitialAmplitudeEuclideanSpace n) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.gram ℝ fun i =>
    ContinuousLinearMap.adjoint
      (initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta e high)
      (target.centeredTargetL2Basis i)

/-- The candidate target-Gram quadratic form is exactly the frozen-high
covariance quadratic form on the corresponding centered target synthesis. -/
theorem initializationPostFirstKickStrictReferenceCandidateTargetGram_quadratic_eq_covariance
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0) (eta : ℝ)
    (e : NonAmplitudeEnvironment n r) (high : InitialAmplitudeEuclideanSpace n)
    (a : Fin 2 → ℝ) :
    dotProduct a
        (Matrix.mulVec
          (target.initializationPostFirstKickStrictReferenceCandidateTargetGram eta e high) a) =
      inner ℝ
        (initializationPostFirstKickStrictFrozenHighOutputFeatureCovariance target eta e high
          (target.centeredTargetL2Synthesis (a 0) (a 1)))
        (target.centeredTargetL2Synthesis (a 0) (a 1)) := by
  let T := initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta e high
  let f := target.centeredTargetL2Synthesis (a 0) (a 1)
  have hsum : ∑ i, a i • ContinuousLinearMap.adjoint T
      (target.centeredTargetL2Basis i) = ContinuousLinearMap.adjoint T f := by
    calc
      ∑ i, a i • ContinuousLinearMap.adjoint T (target.centeredTargetL2Basis i) =
          ∑ i, ContinuousLinearMap.adjoint T (a i • target.centeredTargetL2Basis i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smul]
      _ = ContinuousLinearMap.adjoint T
          (∑ i, a i • target.centeredTargetL2Basis i) :=
        (map_sum (ContinuousLinearMap.adjoint T)
          (fun i => a i • target.centeredTargetL2Basis i) Finset.univ).symm
      _ = ContinuousLinearMap.adjoint T f := by
        rw [Fin.sum_univ_two]
        simp [f, centeredTargetL2Basis, centeredTargetL2Synthesis, map_add, map_smul]
  calc
    dotProduct a
        (Matrix.mulVec
          (target.initializationPostFirstKickStrictReferenceCandidateTargetGram eta e high) a) =
        inner ℝ (∑ i, a i • ContinuousLinearMap.adjoint T (target.centeredTargetL2Basis i))
          (∑ i, a i • ContinuousLinearMap.adjoint T (target.centeredTargetL2Basis i)) := by
      rw [initializationPostFirstKickStrictReferenceCandidateTargetGram]
      simpa only [star_trivial] using
        (Matrix.star_dotProduct_gram_mulVec (𝕜 := ℝ)
          (fun i => ContinuousLinearMap.adjoint T (target.centeredTargetL2Basis i)) a a)
    _ = inner ℝ (ContinuousLinearMap.adjoint T f) (ContinuousLinearMap.adjoint T f) := by
      rw [hsum]
    _ = inner ℝ (T (ContinuousLinearMap.adjoint T f)) f :=
      ContinuousLinearMap.adjoint_inner_right T (ContinuousLinearMap.adjoint T f) f
    _ = inner ℝ
        (initializationPostFirstKickStrictFrozenHighOutputFeatureCovariance target eta e high f)
        f := by
      rw [← finiteSourceFeatureCovariance_postFirstKickStrictReferenceCandidate target hn]
      rfl

/-- The candidate target Gram is positive semidefinite. -/
theorem initializationPostFirstKickStrictReferenceCandidateTargetGram_posSemidef
    (target : RealTrigPolynomial) {n r : ℕ} (eta : ℝ)
    (e : NonAmplitudeEnvironment n r) (high : InitialAmplitudeEuclideanSpace n) :
    Matrix.PosSemidef
      (target.initializationPostFirstKickStrictReferenceCandidateTargetGram eta e high) := by
  rw [initializationPostFirstKickStrictReferenceCandidateTargetGram]
  exact Matrix.posSemidef_gram ℝ _

/-- A nonzero candidate target determinant is strictly positive.  This is a
qualitative fact only; a useful uniform lower bound remains analytic. -/
theorem initializationPostFirstKickStrictReferenceCandidateTargetGram_det_pos_of_ne_zero
    (target : RealTrigPolynomial) {n r : ℕ} (eta : ℝ)
    (e : NonAmplitudeEnvironment n r) (high : InitialAmplitudeEuclideanSpace n)
    (hdet : (target.initializationPostFirstKickStrictReferenceCandidateTargetGram eta e high).det ≠
      0) :
    0 < (target.initializationPostFirstKickStrictReferenceCandidateTargetGram eta e high).det := by
  have hposDef :
      (target.initializationPostFirstKickStrictReferenceCandidateTargetGram eta e high).PosDef :=
    (initializationPostFirstKickStrictReferenceCandidateTargetGram_posSemidef target eta e high)
      |>.posDef_iff_det_ne_zero.mpr hdet
  exact hposDef.det_pos

private theorem initializationPostFirstKickStrictReferenceCandidateTargetGram_diagonal_eq_covariance
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0) (eta : ℝ)
    (e : NonAmplitudeEnvironment n r) (high : InitialAmplitudeEuclideanSpace n) (i : Fin 2) :
    target.initializationPostFirstKickStrictReferenceCandidateTargetGram eta e high i i =
      inner ℝ
        (initializationPostFirstKickStrictFrozenHighOutputFeatureCovariance target eta e high
          (target.centeredTargetL2Basis i))
        (target.centeredTargetL2Basis i) := by
  change inner ℝ
      (ContinuousLinearMap.adjoint
        (initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta e high)
        (target.centeredTargetL2Basis i))
      (ContinuousLinearMap.adjoint
        (initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta e high)
        (target.centeredTargetL2Basis i)) = _
  rw [ContinuousLinearMap.adjoint_inner_right]
  rw [← finiteSourceFeatureCovariance_postFirstKickStrictReferenceCandidate target hn]
  rfl

/-- Normalization of the output-feature synthesis gives the candidate target
Gram the explicit trace bound needed by the two-by-two determinant reduction. -/
theorem initializationPostFirstKickStrictReferenceCandidateTargetGram_trace_le
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0) (eta : ℝ)
    (e : NonAmplitudeEnvironment n r) (high : InitialAmplitudeEuclideanSpace n) :
    target.initializationPostFirstKickStrictReferenceCandidateTargetGram eta e high 0 0 +
        target.initializationPostFirstKickStrictReferenceCandidateTargetGram eta e high 1 1 ≤
      1 + target.centeredTargetL2Energy := by
  let C := initializationPostFirstKickStrictFrozenHighOutputFeatureCovariance target eta e high
  have hC : ‖C‖ ≤ 1 := by
    dsimp only [C, initializationPostFirstKickStrictFrozenHighOutputFeatureCovariance]
    exact opNorm_normalizedOutputFeatureCovariance_le_one hn _ _
  have hone : ‖oneL2‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_oneL2_self_eq_one]
  have hcentered : ‖target.centeredTargetL2‖ ^ 2 = target.centeredTargetL2Energy := by
    simpa only [centeredTargetL2Energy] using
      (real_inner_self_eq_norm_sq target.centeredTargetL2).symm
  have h00 : target.initializationPostFirstKickStrictReferenceCandidateTargetGram eta e high 0 0 ≤
      1 := by
    rw [target.initializationPostFirstKickStrictReferenceCandidateTargetGram_diagonal_eq_covariance
      hn eta e high 0]
    change inner ℝ (C oneL2) oneL2 ≤ 1
    calc
      inner ℝ (C oneL2) oneL2 ≤ ‖C oneL2‖ * ‖oneL2‖ := real_inner_le_norm _ _
      _ ≤ (‖C‖ * ‖oneL2‖) * ‖oneL2‖ := by
        gcongr
        exact C.le_opNorm oneL2
      _ = ‖C‖ * ‖oneL2‖ ^ 2 := by ring
      _ ≤ 1 * ‖oneL2‖ ^ 2 := mul_le_mul_of_nonneg_right hC (sq_nonneg _)
      _ = 1 := by rw [hone, mul_one]
  have h11 : target.initializationPostFirstKickStrictReferenceCandidateTargetGram eta e high 1 1 ≤
      target.centeredTargetL2Energy := by
    rw [target.initializationPostFirstKickStrictReferenceCandidateTargetGram_diagonal_eq_covariance
      hn eta e high 1]
    change inner ℝ (C target.centeredTargetL2) target.centeredTargetL2 ≤
      target.centeredTargetL2Energy
    calc
      inner ℝ (C target.centeredTargetL2) target.centeredTargetL2 ≤
          ‖C target.centeredTargetL2‖ * ‖target.centeredTargetL2‖ := real_inner_le_norm _ _
      _ ≤ (‖C‖ * ‖target.centeredTargetL2‖) * ‖target.centeredTargetL2‖ := by
        gcongr
        exact C.le_opNorm target.centeredTargetL2
      _ = ‖C‖ * ‖target.centeredTargetL2‖ ^ 2 := by ring
      _ ≤ 1 * ‖target.centeredTargetL2‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hC (sq_nonneg _)
      _ = target.centeredTargetL2Energy := by rw [hcentered, one_mul]
  linarith

/-- A literal determinant lower bound for the frozen-high candidate gives a
quantitative covariance lower form on the two-dimensional target subspace. -/
theorem initializationPostFirstKickStrictFrozenHighCovariance_lower_on_target_of_candidate_det
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0) (eta : ℝ)
    (e : NonAmplitudeEnvironment n r) (high : InitialAmplitudeEuclideanSpace n) {d : ℝ}
    (hd : 0 ≤ d)
    (hdet : d ≤
      (target.initializationPostFirstKickStrictReferenceCandidateTargetGram eta e high).det)
    (f : Lp ℝ 2 normalizedIntervalMeasure) (hf : f ∈ target.targetL2Subspace) :
    (d / ((1 + target.centeredTargetL2Energy) * max 1 target.centeredTargetL2Energy)) *
        ‖f‖ ^ 2 ≤
      inner ℝ
        (initializationPostFirstKickStrictFrozenHighOutputFeatureCovariance target eta e high f)
        f := by
  obtain ⟨a, b, hab⟩ := RealTrigPolynomial.exists_centeredTargetL2Synthesis_eq_of_mem target hf
  let c : Fin 2 → ℝ := ![a, b]
  have hmatrix :
      (d / ((1 + target.centeredTargetL2Energy) * max 1 target.centeredTargetL2Energy)) *
          (c 0 ^ 2 + c 1 ^ 2 * target.centeredTargetL2Energy) ≤
        dotProduct c
          (Matrix.mulVec
            (target.initializationPostFirstKickStrictReferenceCandidateTargetGram eta e high)
            c) := by
    exact Matrix.quadratic_lower_fin_two_weighted_of_posSemidef_det_lower_trace_upper
      (target.initializationPostFirstKickStrictReferenceCandidateTargetGram eta e high)
      (initializationPostFirstKickStrictReferenceCandidateTargetGram_posSemidef target eta e high)
      hd hdet
      (target.initializationPostFirstKickStrictReferenceCandidateTargetGram_trace_le hn eta e high)
      (by nlinarith [target.centeredTargetL2Energy_nonneg]) c
  rw [target.initializationPostFirstKickStrictReferenceCandidateTargetGram_quadratic_eq_covariance
    hn eta e high c] at hmatrix
  change
    (d / ((1 + target.centeredTargetL2Energy) * max 1 target.centeredTargetL2Energy)) *
        (a ^ 2 + b ^ 2 * target.centeredTargetL2Energy) ≤
      inner ℝ
        (initializationPostFirstKickStrictFrozenHighOutputFeatureCovariance target eta e high
          (target.centeredTargetL2Synthesis a b))
        (target.centeredTargetL2Synthesis a b) at hmatrix
  rw [← target.norm_sq_centeredTargetL2Synthesis_eq, hab] at hmatrix
  exact hmatrix

/-- The deterministic actual-versus-frozen-high covariance comparison turns
the same candidate determinant into a target-subspace margin for the literal
post-kick covariance. -/
theorem initializationPostFirstKickOutputCovariance_lower_on_target_of_candidate_det
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0) (eta : ℝ)
    (z : InitializationCoordinate n r → ℝ) (high : InitialAmplitudeEuclideanSpace n)
    {d covarianceError : ℝ} (hd : 0 ≤ d)
    (hdet : d ≤ (target.initializationPostFirstKickStrictReferenceCandidateTargetGram eta
      (nonAmplitudeEnvironmentTuple n r z) high).det)
    (hcomparison :
      ‖initializationPostFirstKickOutputFeatureCovariance target eta z -
          initializationPostFirstKickStrictFrozenHighOutputFeatureCovariance target eta
            (nonAmplitudeEnvironmentTuple n r z) high‖ ≤ covarianceError)
    (f : Lp ℝ 2 normalizedIntervalMeasure) (hf : f ∈ target.targetL2Subspace) :
    (d / ((1 + target.centeredTargetL2Energy) * max 1 target.centeredTargetL2Energy) -
        covarianceError) * ‖f‖ ^ 2 ≤
      inner ℝ (initializationPostFirstKickOutputFeatureCovariance target eta z f) f := by
  apply quadratic_lower_at_vector_sub_opNorm
    (initializationPostFirstKickStrictFrozenHighOutputFeatureCovariance target eta
      (nonAmplitudeEnvironmentTuple n r z) high)
    (initializationPostFirstKickOutputFeatureCovariance target eta z)
    (d / ((1 + target.centeredTargetL2Energy) * max 1 target.centeredTargetL2Energy))
    covarianceError f
  · exact
      target.initializationPostFirstKickStrictFrozenHighCovariance_lower_on_target_of_candidate_det
      hn eta (nonAmplitudeEnvironmentTuple n r z) high hd hdet f hf
  · rw [norm_sub_rev]
    exact hcomparison

end RealTrigPolynomial

end

end MMNNTrain
