import MMNNTrain.Initialization.ProbabilityBounds.InitializationGeneralDeltaStrictComplementGlobalTail
import MMNNTrain.Initialization.Reference.InitializationStrictComplementMarkovTailRate

/-!
Inverse-logarithmic post-processing for the general-`δ` global source tail.

The mesh-failure charge and the Markov charge remain visibly separate.  This
module performs only their scalar combination after a caller supplies the
actual Hilbert--Schmidt scale estimate.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The canonical general-`δ` strict-complement source tail has failure
`2 δ + (log n)^(-tailD)` once its explicit mesh Hilbert--Schmidt scale is
bounded by `(log n)^A`. -/
theorem generalDelta_logDegree_strictComplement_globalLogarithmicTail
    (n r : ℕ) (hn : n ≠ 0) (hr : r ≠ 0)
    {δ meshD tolerance tau A tailD : ℝ}
    (hδ : 0 < δ) (hδone : δ ≤ 1) (hmeshD : 0 < meshD)
    (htolerance : 0 < tolerance) (htau : 0 ≤ tau) (htailD : 0 ≤ tailD)
    (hlog : 1 < Real.log (n : ℝ))
    (hrho : 0 ≤ tolerance + tau * Real.sqrt (((r + 1) *
      (generalDeltaStrictTailDegree n r δ meshD tolerance + 1) : ℕ) : ℝ))
    (hscale : tolerance + tau * Real.sqrt (((r + 1) *
      (generalDeltaStrictTailDegree n r δ meshD tolerance + 1) : ℕ) : ℝ) ≤
      (Real.log (n : ℝ)) ^ A) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationActualStrictComplementSourceTailEvent n r
        (generalDeltaStrictTailDegree n r δ meshD tolerance) tau
        (strictComplementMarkovRadius n A tailD)) ≤
      ENNReal.ofReal (2 * δ) +
        ENNReal.ofReal ((Real.log (n : ℝ)) ^ (-tailD)) := by
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationActualStrictComplementSourceTailEvent n r
          (generalDeltaStrictTailDegree n r δ meshD tolerance) tau
          (strictComplementMarkovRadius n A tailD)) ≤
        ENNReal.ofReal (2 * δ) +
          ENNReal.ofReal
            ((1 / 3 : ℝ) *
              (tolerance + tau * Real.sqrt (((r + 1) *
                (generalDeltaStrictTailDegree n r δ meshD tolerance + 1) : ℕ) : ℝ)) ^ 2 /
                strictComplementMarkovRadius n A tailD ^ 2) :=
      generalDelta_logDegree_strictComplement_globalMarkovTail n r hn hr hδ hδone hmeshD
        htolerance htau (strictComplementMarkovRadius_pos (A := A) (D := tailD) hlog)
    _ ≤ ENNReal.ofReal (2 * δ) +
          ENNReal.ofReal ((Real.log (n : ℝ)) ^ (-tailD)) :=
      add_le_add_right
        (ENNReal.ofReal_le_ofReal
          (strictComplementMarkov_charge_le_logarithmicTail A tailD
            (tolerance + tau * Real.sqrt (((r + 1) *
              (generalDeltaStrictTailDegree n r δ meshD tolerance + 1) : ℕ) : ℝ))
            htailD hlog hrho hscale)) _

end

end MMNNTrain
