import MMNNTrain.InitializationActualStrictHighSourceTail
import MMNNTrain.InitializationGeneralDeltaStrictComplementGlobalTailRate
import MMNNTrain.InitializationSourceOutputMarkovTailRate

/-!
The global strict-high source tail at the general mesh failure budget.

It is obtained by the deterministic high-plus-complement splitting, so its
only two probability charges are the existing source-output Markov tail and
the calibrated strict-complement tail.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The actual strict-high source field has a global tail bounded by the sum
of the full-source inverse-log charge, the calibrated mesh failure charge,
and the strict-complement inverse-log charge. -/
theorem generalDelta_logDegree_strictHighSource_globalTail
    (n r : ℕ) (hn : n ≠ 0) (hr : r ≠ 0)
    {δ meshD tolerance tau A sourceD tailD : ℝ}
    (hδ : 0 < δ) (hδone : δ ≤ 1) (hmeshD : 0 < meshD)
    (htolerance : 0 < tolerance) (htau : 0 ≤ tau)
    (hsourceD : 0 ≤ sourceD) (htailD : 0 ≤ tailD)
    (hlog : 1 < Real.log (n : ℝ))
    (hrho : 0 ≤ tolerance + tau * Real.sqrt (((r + 1) *
      (generalDeltaStrictTailDegree n r δ meshD tolerance + 1) : ℕ) : ℝ))
    (hscale : tolerance + tau * Real.sqrt (((r + 1) *
      (generalDeltaStrictTailDegree n r δ meshD tolerance + 1) : ℕ) : ℝ) ≤
        (Real.log (n : ℝ)) ^ A) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationActualStrictHighSourceTailEvent n r
        (generalDeltaStrictTailDegree n r δ meshD tolerance) tau
        (sourceOutputMarkovRadius n sourceD + strictComplementMarkovRadius n A tailD)) ≤
      ENNReal.ofReal ((Real.log (n : ℝ)) ^ (-sourceD)) +
        (ENNReal.ofReal (2 * δ) +
          ENNReal.ofReal ((Real.log (n : ℝ)) ^ (-tailD))) := by
  have hfullReal :=
    measureReal_initializationSourceInitialAmplitudeOutputL2NormTailEvent_le_logarithmic
      n r sourceD hsourceD hn hlog measurable_uncurry_sourceInitialAmplitudeOutputL2Norm
  have hfull : (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationSourceInitialAmplitudeOutputL2NormTailEvent n r
        (sourceOutputMarkovRadius n sourceD)) ≤
      ENNReal.ofReal ((Real.log (n : ℝ)) ^ (-sourceD)) := by
    rw [← MeasureTheory.ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal hfullReal
  have hcomplement := generalDelta_logDegree_strictComplement_globalLogarithmicTail
    n r hn hr hδ hδone hmeshD htolerance htau htailD hlog hrho hscale
  exact (measure_initializationActualStrictHighSourceTailEvent_le
    (M := generalDeltaStrictTailDegree n r δ meshD tolerance) tau
    (sourceOutputMarkovRadius n sourceD) (strictComplementMarkovRadius n A tailD)).trans
    (add_le_add hfull hcomplement)

end

end MMNNTrain
