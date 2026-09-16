import MMNNTrain.InitializationOuterFeatureMatrixFiberTargetBasisTestHoeffding
import MMNNTrain.InitializationSourceNormalizationCancellation

/-!
The exact variance proxy of the normalized bounded two-target test Gram.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

namespace RealTrigPolynomial

/-- The finite Hoeffding variance sum for one target-test entry decays as
the inverse width. -/
theorem targetBasisTestGramEntry_varianceSum_eq
    (target : RealTrigPolynomial) {n : ℕ} (hn : n ≠ 0) :
    (∑ _k : Fin n, boundedIntervalSubgaussianVariance
      (-target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope n)
      (target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope n) : ℝ) =
      target.centeredTargetL2BasisRepresentativeEnvelope ^ 4 / (n : ℝ) := by
  unfold outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope
    boundedIntervalSubgaussianVariance
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnnorm, Real.norm_eq_abs]
  have hnReal : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [sub_neg_eq_add, ← two_mul,
    abs_of_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))]
  rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  rw [abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  have hsource : (n : ℝ) * (Real.sqrt (n : ℝ))⁻¹ ^ 2 = 1 := by
    simpa [abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))] using
      sourceNormalization_sq_eq_one n hn
  have hinvSq : (Real.sqrt (n : ℝ))⁻¹ ^ 2 = 1 / (n : ℝ) := by
    apply (eq_div_iff hnReal.ne').2
    nlinarith [hsource]
  rw [← pow_mul]
  norm_num
  rw [mul_pow]
  calc
    (n : ℝ) * ((Real.sqrt (n : ℝ))⁻¹ ^ 4 *
        target.centeredTargetL2BasisRepresentativeEnvelope ^ 4) =
        ((n : ℝ) * (Real.sqrt (n : ℝ))⁻¹ ^ 2) *
          ((Real.sqrt (n : ℝ))⁻¹ ^ 2 *
            target.centeredTargetL2BasisRepresentativeEnvelope ^ 4) := by ring
    _ = (Real.sqrt (n : ℝ))⁻¹ ^ 2 *
          target.centeredTargetL2BasisRepresentativeEnvelope ^ 4 := by rw [hsource]; ring
    _ = target.centeredTargetL2BasisRepresentativeEnvelope ^ 4 / (n : ℝ) := by
      rw [hinvSq]
      ring

end RealTrigPolynomial

end

end MMNNTrain
