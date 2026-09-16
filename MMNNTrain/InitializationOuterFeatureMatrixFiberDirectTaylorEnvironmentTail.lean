import MMNNTrain.InitializationOuterFeatureMatrixFiberDirectTaylorEnvironmentEnvelope
import MMNNTrain.InitializationOuterFeatureMatrixFiberDirectTaylorOuterWeightFourEntryTail

/-!
The conditional four-entry direct-Taylor tail on a bounded common environment.

This composes the environment/row correlation cap with the existing
outer-weight-truncated four-entry Hoeffding tail.  The conclusion remains
fiberwise, centered at the exact truncated fiber mean.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

namespace RealTrigPolynomial

/-- A uniform target-basis norm cap turns the deterministic derivative bound
into one correlation cap for all two target coordinates. -/
def directTaylorEnvironmentCorrelationCap (n r : ℕ) (W H : ℝ) (M : ℕ) (T : ℝ) : ℝ :=
  (1 + entryOuterFeatureDerivativeEnvelope n r W H (M + 1) / M.factorial) * T

/-- The corresponding common bound for all normalized direct-Taylor Gram
summands on retained rows. -/
def directTaylorEnvironmentSummandCap (n r : ℕ) (W H : ℝ) (M : ℕ) (T : ℝ) : ℝ :=
  (|(Real.sqrt (n : ℝ))⁻¹| * directTaylorEnvironmentCorrelationCap n r W H M T) ^ 2

/-- On a bounded common environment, the existing outer-weight truncation
tail applies simultaneously to all four direct-Taylor Gram entries. -/
theorem measureReal_outerFeatureFiberDirectTaylor_fourEntryTail_of_environment_row_cap
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (M : ℕ) {W H ε T : ℝ}
    (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hfrequency : ∀ a : Fin n,
      |e ⟨.innerFrequency a, by
        simp [initializationOuterFeatureCoordinates, initializationOuterBiasCoordinates,
          initializationOuterWeightCoordinates]⟩| ≤ 1)
    (hhidden : ∀ a : Fin r, ∀ b : Fin n,
      |e ⟨.hiddenWeight a b, by
        simp [initializationOuterFeatureCoordinates, initializationOuterBiasCoordinates,
          initializationOuterWeightCoordinates]⟩| ≤ H)
    (hT : ∀ i : Fin 2, ‖target.centeredTargetL2Basis i‖ ≤ T) (hε : 0 ≤ ε) :
    (outerFeatureMatrixFiberRowMeasure n r).real
      (finiteTwoGramEntryDeviationBadEvent
        (target.outerFeatureMatrixFiberDirectTaylorRowSumMatrix e M)
        (target.outerFeatureMatrixFiberDirectTaylorOuterWeightTruncatedMeanMatrix e M W) ε) ≤
      8 * outerFeatureMatrixFiberDirectTaylorOuterWeightEnvelopeTailCharge n r W
        (directTaylorEnvironmentSummandCap n r W H M T) ε := by
  have hbase : 0 ≤ 1 + entryOuterFeatureDerivativeEnvelope n r W H (M + 1) / M.factorial := by
    apply add_nonneg zero_le_one
    exact div_nonneg (entryOuterFeatureDerivativeEnvelope_nonneg n r hW hH (M + 1))
      (by positivity)
  have hTnonneg : 0 ≤ T := by
    exact (norm_nonneg (target.centeredTargetL2Basis 0)).trans (hT 0)
  have hcorrelation : ∀ i k p, p ∈ outerFeatureMatrixFiberOuterWeightRowGoodSet r W →
      target.outerFeatureMatrixFiberDirectTaylorCorrelationEnvelope e M i k p ≤
        directTaylorEnvironmentCorrelationCap n r W H M T := by
    intro i k p hp
    apply (outerFeatureMatrixFiberDirectTaylorCorrelationEnvelope_le_of_environment_row_cap
      e target M hW hH hfrequency hhidden i k p hp).trans
    unfold directTaylorEnvironmentCorrelationCap
    exact mul_le_mul_of_nonneg_left (hT i) hbase
  apply measureReal_outerFeatureFiberDirectTaylor_fourEntryTail_of_envelope e target M hW
  · exact sq_nonneg _
  · intro i j k p hp
    unfold outerFeatureMatrixFiberDirectTaylorGramEntrySummandEnvelope
      directTaylorEnvironmentSummandCap
    rw [pow_two]
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_left (hcorrelation i k p hp) (abs_nonneg _)
    · exact mul_le_mul_of_nonneg_left (hcorrelation j k p hp) (abs_nonneg _)
    · exact mul_nonneg (abs_nonneg _)
        (outerFeatureMatrixFiberDirectTaylorCorrelationEnvelope_nonneg e target M j k p)
    · exact mul_nonneg (abs_nonneg _)
        (mul_nonneg hbase hTnonneg)
  · exact hε

end RealTrigPolynomial

end

end MMNNTrain
