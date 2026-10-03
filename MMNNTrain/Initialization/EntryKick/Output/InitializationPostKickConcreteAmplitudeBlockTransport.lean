import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickNormalizedKernelTransport
import MMNNTrain.Initialization.EntryKick.Reference.InitializationPostKickStrictReferenceCandidate
import MMNNTrain.Initialization.Reference.InitializationStrictComplementHilbertSchmidtReduction
import MMNNTrain.Initialization.EntryKick.Output.InitializationFirstKickOuterFeatureMovement

/-!
# Concrete amplitude-block synthesis transport

The normalized output-feature Euclidean synthesis is the actual amplitude
block in the post-kick tangent operator.  Its operator norm is at most one
at every parameter state.  A direct feature-motion estimate below is stated
using the literal outer rows and hidden coordinates; it does not assume a
covariance perturbation.  The row-`ℓ¹` envelope is weaker than the manuscript's
projected row-covariance estimate, so the latter remains to be installed for
the sharp stopped-ball radius.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The normalized concrete amplitude-block synthesis has operator norm at
most one at every nonzero width, including after a parameter update. -/
theorem norm_normalizedOutputFeatureEuclideanSynthesis_le_one
    {n r : ℕ} (hn : n ≠ 0) (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) :
    ‖normalizedOutputFeatureEuclideanSynthesis fixed parameters‖ ≤ 1 := by
  let T := normalizedOutputFeatureEuclideanSynthesis fixed parameters
  have hcov : ‖T.comp (ContinuousLinearMap.adjoint T)‖ ≤ 1 := by
    have h := opNorm_normalizedOutputFeatureCovariance_le_one hn fixed parameters
    rw [← finiteSourceFeatureCovariance_normalizedOutputFeatureEuclideanSynthesis
      hn fixed parameters] at h
    exact h
  have hgram : ‖T.comp (ContinuousLinearMap.adjoint T)‖ = ‖T‖ ^ 2 := by
    have h := ContinuousLinearMap.norm_adjoint_comp_self
      (ContinuousLinearMap.adjoint T)
    rw [ContinuousLinearMap.adjoint_adjoint] at h
    simpa only [LinearIsometryEquiv.norm_map, sq] using h
  rw [hgram] at hcov
  nlinarith [norm_nonneg T]

/-- Literal outer-row and hidden-curve bounds control the movement of the
actual normalized amplitude-block synthesis.  This is a feature-map bound,
not an inference from covariance proximity. -/
theorem norm_sub_normalizedOutputFeatureEuclideanSynthesis_le_of_hiddenCoordinate
    {n r : ℕ} (hn : n ≠ 0) (fixed : FixedParameters n r)
    (center parameters : TrainableParameters n r) (L E : ℝ)
    (hL : 0 ≤ L) (hE : 0 ≤ E)
    (hrow : ∀ k : Fin n, ∑ i, |fixed.outerWeight k i| ≤ L)
    (hhidden : ∀ i : Fin r, ∀ x : ℝ,
      |hiddenCoordinate fixed parameters i x - hiddenCoordinate fixed center i x| ≤ E) :
    ‖normalizedOutputFeatureEuclideanSynthesis fixed parameters -
        normalizedOutputFeatureEuclideanSynthesis fixed center‖ ≤ L * E := by
  let T := normalizedOutputFeatureEuclideanSynthesis fixed parameters -
    normalizedOutputFeatureEuclideanSynthesis fixed center
  have hnreal : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hsqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnreal
  have hinv : 0 ≤ (Real.sqrt (n : ℝ))⁻¹ := (inv_pos.mpr hsqrt).le
  have hLE : 0 ≤ L * E := mul_nonneg hL hE
  have hcolumn (k : Fin n) :
      ‖T (EuclideanSpace.basisFun (Fin n) ℝ k)‖ ≤
        (Real.sqrt (n : ℝ))⁻¹ * (L * E) := by
    have hfeature :
        ‖outerFeatureL2 fixed parameters k - outerFeatureL2 fixed center k‖ ≤
          L * E := by
      calc
        _ ≤ (∑ i, |fixed.outerWeight k i|) * E :=
          norm_sub_outerFeatureL2_le_of_uniform_hiddenCoordinate_parameter_difference
            fixed center parameters k E hE hhidden
        _ ≤ L * E := mul_le_mul_of_nonneg_right (hrow k) hE
    change ‖normalizedOutputFeatureEuclideanSynthesis fixed parameters
        (EuclideanSpace.basisFun (Fin n) ℝ k) -
      normalizedOutputFeatureEuclideanSynthesis fixed center
        (EuclideanSpace.basisFun (Fin n) ℝ k)‖ ≤ _
    rw [normalizedOutputFeatureEuclideanSynthesis_basisFun,
      normalizedOutputFeatureEuclideanSynthesis_basisFun, ← smul_sub,
      norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsqrt)]
    exact mul_le_mul_of_nonneg_left hfeature hinv
  have hhs : euclideanBasisHilbertSchmidtNorm T ≤ L * E := by
    apply (sq_le_sq₀ (norm_nonneg _) hLE).mp
    change euclideanBasisHilbertSchmidtNorm T ^ 2 ≤ (L * E) ^ 2
    rw [euclideanBasisHilbertSchmidtNorm_sq]
    calc
      ∑ k : Fin n, ‖T (EuclideanSpace.basisFun (Fin n) ℝ k)‖ ^ 2 ≤
          ∑ _k : Fin n, ((Real.sqrt (n : ℝ))⁻¹ * (L * E)) ^ 2 := by
        apply Finset.sum_le_sum
        intro k _
        exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hinv hLE)).mpr (hcolumn k)
      _ = (L * E) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hscale : (n : ℝ) * (Real.sqrt (n : ℝ))⁻¹ ^ 2 = 1 := by
          calc
            (n : ℝ) * (Real.sqrt (n : ℝ))⁻¹ ^ 2 =
                (Real.sqrt (n : ℝ)) ^ 2 * (Real.sqrt (n : ℝ))⁻¹ ^ 2 := by
              rw [Real.sq_sqrt hnreal.le]
            _ = 1 := by field_simp [ne_of_gt hsqrt]
        nlinarith [hscale]
  change ‖T‖ ≤ L * E
  calc
    ‖T‖ ≤ euclideanBasisHilbertSchmidtNorm T := by
      apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      intro xi
      calc
        ‖T xi‖ ≤ ‖xi‖ * euclideanBasisHilbertSchmidtNorm T :=
          norm_apply_le_norm_mul_euclideanBasisHilbertSchmidtNorm T xi
        _ = euclideanBasisHilbertSchmidtNorm T * ‖xi‖ := mul_comm _ _
    _ ≤ L * E := hhs

#print axioms norm_normalizedOutputFeatureEuclideanSynthesis_le_one
#print axioms norm_sub_normalizedOutputFeatureEuclideanSynthesis_le_of_hiddenCoordinate

end

end MMNNTrain
