import MMNNTrain.InitializationPositiveStrictLocalizedDegreeSubpower
import MMNNTrain.InitializationPositiveStrictLocalizedFineShrinkingShell

/-!
# Unconditional positive-cutoff shrinking covariance tail

The actual logarithmic direct-Taylor degree has subpower growth. Therefore
the explicit finite-rank Gaussian high-source radius fits the positive-cutoff
chord margin, and the sample-selected strict-reference covariance has the
scheduled inverse-square-logarithmic high-probability bound.
-/

namespace MMNNTrain

open Filter MeasureTheory
open scoped ENNReal

noncomputable section

/-- The positive-cutoff exposed pair enters the shrinking covariance shell
with failure at most ten inverse-logarithmic tolerances. -/
theorem eventually_measure_positiveFineShrinkingEnvironmentShell_failure_le_tenLogTail
    (target : RealTrigPolynomial) (Dnet : ℕ)
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n (D + 5)
      let M := generalDeltaStrictTailDegree n r (q / 4) 1 (1 / (n : ℝ) ^ 20)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))
        {z | initializationActualStrictEnvironmentHigh M
          (renewalScalePositiveStrictCutoff n r M) z ∉
            strictLocalizedCovarianceFineShrinkingEnvironmentShell target Dnet R D n} ≤
        ENNReal.ofReal (10 * logarithmicTailTolerance n D) := by
  exact eventually_measure_positiveFineShrinkingEnvironmentShell_failure_le_tenLogTail_of_radiusCap
    target Dnet hR hD
      (eventually_positiveStrictLocalizedHighSourceRadius_le_fortiethPower hR hD)

/-- The literal positive-cutoff strict-reference covariance is at most
`(log n)⁻²/64` outside a ten-tolerance exceptional event. -/
theorem eventually_measure_positiveFineStrictReferenceCovarianceBadEvent_le_tenLogTail
    (target : RealTrigPolynomial) (Dnet : ℕ)
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))
        (positiveFineStrictReferenceCovarianceBadEvent target R D n) ≤
          ENNReal.ofReal (10 * logarithmicTailTolerance n D) := by
  exact eventually_measure_positiveFineStrictReferenceCovarianceBadEvent_le_tenLogTail_of_radiusCap
    target Dnet hR hD
      (eventually_positiveStrictLocalizedHighSourceRadius_le_fortiethPower hR hD)

#print axioms eventually_measure_positiveFineShrinkingEnvironmentShell_failure_le_tenLogTail
#print axioms eventually_measure_positiveFineStrictReferenceCovarianceBadEvent_le_tenLogTail

end

end MMNNTrain
