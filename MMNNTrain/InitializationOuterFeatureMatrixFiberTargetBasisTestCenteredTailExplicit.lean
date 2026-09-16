import MMNNTrain.InitializationOuterFeatureMatrixFiberTargetBasisTestCenteredTailVariance
import MMNNTrain.InitializationOuterFeatureMatrixFiberTargetBasisTestGlobalTail

/-!
The centered bounded target-test tail with its width dependence made explicit.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- The simultaneous centered target-test tail has a Hoeffding exponent
linear in the width. -/
theorem measureReal_initializationOuterFeatureMatrixFiberTargetBasisTestCenteredTail_le_explicit
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0) {epsilon : ℝ}
    (hepsilon : 0 ≤ epsilon) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      (initializationOuterFeatureMatrixFiberTargetBasisTestCenteredTailEvent target n r epsilon) ≤
      8 * Real.exp (-epsilon ^ 2 /
        (2 * (target.centeredTargetL2BasisRepresentativeEnvelope ^ 4 / (n : ℝ)))) := by
  have hvariance :
      (↑(∑ _k : Fin n, boundedIntervalSubgaussianVariance
        (-target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope n)
        (target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope n)) : ℝ) =
        target.centeredTargetL2BasisRepresentativeEnvelope ^ 4 / (n : ℝ) := by
    simpa only [NNReal.coe_sum] using targetBasisTestGramEntry_varianceSum_eq target hn
  have htail := measureReal_initializationOuterFeatureMatrixFiberTargetBasisTestCenteredTail_le
    (n := n) (r := r) target hepsilon
  rw [hvariance] at htail
  exact htail

end RealTrigPolynomial

end

end MMNNTrain
