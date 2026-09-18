import MMNNTrain.InitializationGeneralDeltaStrictComplementGlobalTailRate

/-!
The zero-cutoff specialization of the general-`δ` strict-complement tail.

At cutoff zero, the deterministic Hilbert--Schmidt scale is exactly the
Taylor tolerance.  Thus no separate rank, degree, or cutoff schedule is
needed for this tail ledger.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- With zero strict-high cutoff, a logarithmic Taylor-tolerance scale alone
gives the general-`δ` inverse-logarithmic strict-complement tail. -/
theorem generalDelta_logDegree_strictComplement_globalLogarithmicTail_zeroCutoff
    (n r : ℕ) (hn : n ≠ 0) (hr : r ≠ 0)
    {δ meshD tolerance A tailD : ℝ}
    (hδ : 0 < δ) (hδone : δ ≤ 1) (hmeshD : 0 < meshD)
    (htolerance : 0 < tolerance) (htailD : 0 ≤ tailD)
    (hlog : 1 < Real.log (n : ℝ))
    (hscale : tolerance ≤ (Real.log (n : ℝ)) ^ A) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationActualStrictComplementSourceTailEvent n r
        (generalDeltaStrictTailDegree n r δ meshD tolerance) 0
        (strictComplementMarkovRadius n A tailD)) ≤
      ENNReal.ofReal (2 * δ) +
        ENNReal.ofReal ((Real.log (n : ℝ)) ^ (-tailD)) := by
  apply generalDelta_logDegree_strictComplement_globalLogarithmicTail
    n r hn hr hδ hδone hmeshD htolerance (by norm_num) htailD hlog
  · simpa using htolerance.le
  · simpa using hscale

end

end MMNNTrain
