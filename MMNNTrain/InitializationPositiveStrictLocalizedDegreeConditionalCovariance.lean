import MMNNTrain.InitializationPositiveStrictLocalizedHighRadiusCap
import MMNNTrain.InitializationPositiveStrictLocalizedFineShrinkingShell

/-!
# Canonical-degree interface for positive-cutoff covariance

The explicit finite-rank Gaussian radius is now reduced to the growth of the
canonical direct-Taylor degree. This file exposes that exact remaining
asymptotic estimate at the final strict-reference covariance probability
statement, without hiding it in a radius hypothesis.
-/

namespace MMNNTrain

open Filter MeasureTheory
open scoped ENNReal

noncomputable section

/-- The actual positive-cutoff covariance has inverse-square-logarithmic
size with ten-tolerance failure probability if the canonical direct-Taylor
degree has its expected subpower growth. -/
theorem eventually_measure_positiveFineStrictReferenceCovarianceBadEvent_le_tenLogTail_of_degree
    (target : RealTrigPolynomial) (Dnet : ℕ)
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D)
    (hdegree : ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n (D + 5)
      ((generalDeltaStrictTailDegree n r (q / 4) 1 (1 / (n : ℝ) ^ 20) + 1 : ℕ) : ℝ) ≤
        (n : ℝ) ^ ((1 : ℝ) / 200)) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))
        (positiveFineStrictReferenceCovarianceBadEvent target R D n) ≤
          ENNReal.ofReal (10 * logarithmicTailTolerance n D) := by
  exact eventually_measure_positiveFineStrictReferenceCovarianceBadEvent_le_tenLogTail_of_radiusCap
    target Dnet hR hD
      (eventually_scheduledFiniteRankGaussianSourceRadius_le_fortiethPower_of_degree
        hR hD hdegree)

#print axioms eventually_measure_positiveFineStrictReferenceCovarianceBadEvent_le_tenLogTail_of_degree

end

end MMNNTrain
