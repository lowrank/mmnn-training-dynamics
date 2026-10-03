import MMNNTrain.Initialization.EntryKick.Reference.InitializationPostKickStrictReferenceCandidateHilbertSchmidt

/-!
The uniform Hilbert--Schmidt bound for normalized output-feature synthesis.

Every outer sine feature has normalized `L²` norm at most one.  The `n⁻¹ᐟ²`
normalization of the source synthesis therefore makes its coordinate
Hilbert--Schmidt norm at most one, uniformly in the frozen-high first kick.
-/

namespace MMNNTrain

noncomputable section

/-- Normalized output-feature synthesis has coordinate Hilbert--Schmidt norm
at most one at every positive source width. -/
theorem euclideanBasisHilbertSchmidtNorm_normalizedOutputFeatureEuclideanSynthesis_le_one
    {n r : ℕ} (hn : n ≠ 0) (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) :
    euclideanBasisHilbertSchmidtNorm
      (normalizedOutputFeatureEuclideanSynthesis fixed parameters) ≤ 1 := by
  have hnreal : 0 < (n : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hn
  have hsqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnreal
  have hinv : 0 ≤ (Real.sqrt (n : ℝ))⁻¹ := (inv_pos.mpr hsqrt).le
  have hnorm : 0 ≤ euclideanBasisHilbertSchmidtNorm
      (normalizedOutputFeatureEuclideanSynthesis fixed parameters) := by
    unfold euclideanBasisHilbertSchmidtNorm
    exact norm_nonneg _
  apply (sq_le_sq₀ hnorm zero_le_one).mp
  rw [euclideanBasisHilbertSchmidtNorm_sq]
  calc
    ∑ k : Fin n, ‖normalizedOutputFeatureEuclideanSynthesis fixed parameters
        (EuclideanSpace.basisFun (Fin n) ℝ k)‖ ^ 2 ≤
        ∑ _k : Fin n, (Real.sqrt (n : ℝ))⁻¹ ^ 2 := by
      apply Finset.sum_le_sum
      intro k _
      have hterm : ‖normalizedOutputFeatureEuclideanSynthesis fixed parameters
          (EuclideanSpace.basisFun (Fin n) ℝ k)‖ ≤ (Real.sqrt (n : ℝ))⁻¹ := by
        rw [normalizedOutputFeatureEuclideanSynthesis_basisFun, norm_smul,
          Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsqrt)]
        exact mul_le_of_le_one_right hinv (norm_outerFeatureL2_le_one fixed parameters k)
      exact (sq_le_sq₀ (norm_nonneg _) hinv).mpr hterm
    _ = 1 ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc
        (n : ℝ) * (Real.sqrt (n : ℝ))⁻¹ ^ 2 =
            (Real.sqrt (n : ℝ)) ^ 2 * (Real.sqrt (n : ℝ))⁻¹ ^ 2 := by
          rw [Real.sq_sqrt (Nat.cast_nonneg _)]
        _ = 1 := by
          rw [← mul_pow]
          simp [ne_of_gt hsqrt]
        _ = 1 ^ 2 := by norm_num

/-- The literal frozen-high one-kick candidate inherits the uniform
Hilbert--Schmidt bound from normalized output-feature synthesis. -/
theorem initializationPostFirstKickStrictReferenceCandidate_hilbertSchmidt_le_one
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0) (eta : ℝ)
    (e : NonAmplitudeEnvironment n r) (high : InitialAmplitudeEuclideanSpace n) :
    euclideanBasisHilbertSchmidtNorm
      (initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta e high) ≤ 1 := by
  simpa only [initializationPostFirstKickStrictReferenceCandidateFeatureMap] using
    euclideanBasisHilbertSchmidtNorm_normalizedOutputFeatureEuclideanSynthesis_le_one
      hn (decodeInitialization (initializationPostFirstKickStrictFrozenHighSample e high)).1
      (initializationPostFirstKickStrictFrozenHighParameters target eta e high)

/-- The literal frozen-high candidate has effective dimension at most the
inverse ridge; no separate finite-width dimension estimate is needed. -/
theorem initializationPostFirstKickStrictReferenceCandidate_effectiveDimension_le_inv
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0) (eta mu : ℝ) (hmu : 0 < mu)
    (e : NonAmplitudeEnvironment n r) (high : InitialAmplitudeEuclideanSpace n) :
    finiteSourceRidgeEffectiveDimension
      (initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta e high)
      mu hmu ≤ mu⁻¹ := by
  simpa only [one_pow, one_div] using
    (finiteSourceRidgeEffectiveDimension_le_of_hilbertSchmidt_le
      (initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta e high)
      hmu
      (initializationPostFirstKickStrictReferenceCandidate_hilbertSchmidt_le_one
        target hn eta e high))

end

end MMNNTrain
