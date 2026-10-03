import MMNNTrain.Initialization.Reference.InitializationActualStrictHighSourceTail
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryFactorialProbabilityCalibration
import MMNNTrain.Initialization.ProbabilityBounds.InitializationGeneralDeltaStrictComplementGlobalTailRate
import MMNNTrain.Initialization.EntryKick.Reference.InitializationPostKickStrictReferenceGoodEvent
import MMNNTrain.Initialization.SourceOutput.InitializationSourceOutputMarkovTailRate

/-!
The concrete inverse-logarithmic probability ledger for the literal
strict-reference shell.

The high source field has already been absorbed into the ordinary source and
strict-complement tails.  Consequently this module spends only the calibrated
full-entry charge and those two existing source-tail charges.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- At the general mesh budget, the literal strict-reference shell has the
full-entry charge, the ordinary source-output charge, and the actual
strict-complement charge.  The remaining strict-reference input is the
separate effective-dimension estimate used after this probability step. -/
theorem generalDelta_logDegree_strictReferenceGoodEvent_lower
    (n r : ℕ) (hn : n ≠ 0) (hr : r ≠ 0)
    {B A W H δ meshD tolerance tau scaleA sourceD tailD : ℝ}
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hδ : 0 < δ) (hδone : δ ≤ 1) (hmeshD : 0 < meshD)
    (htolerance : 0 < tolerance) (htau : 0 ≤ tau)
    (hsourceD : 0 ≤ sourceD) (htailD : 0 ≤ tailD)
    (hlog : 1 < Real.log (n : ℝ))
    (hrho : 0 ≤ tolerance + tau * Real.sqrt (((r + 1) *
      (generalDeltaStrictTailDegree n r δ meshD tolerance + 1) : ℕ) : ℝ))
    (hscale : tolerance + tau * Real.sqrt (((r + 1) *
      (generalDeltaStrictTailDegree n r δ meshD tolerance + 1) : ℕ) : ℝ) ≤
        (Real.log (n : ℝ)) ^ scaleA) :
    1 - (fullEntryGaussianFailureBudget n r B A W H +
      logarithmicTailTolerance n sourceD +
        (2 * δ + logarithmicTailTolerance n tailD)) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostKickStrictReferenceGoodEvent n r
          (generalDeltaStrictTailDegree n r δ meshD tolerance) B A W H tau
          (sourceOutputMarkovRadius n sourceD)
          (strictComplementMarkovRadius n scaleA tailD)) := by
  have hentry :=
    initialization_fullEntry_measure_lower_bound_calibrated n r hB hA hW hH
  have hfull :=
    measureReal_initializationSourceInitialAmplitudeOutputL2NormTailEvent_le_logarithmic
      n r sourceD hsourceD hn hlog measurable_uncurry_sourceInitialAmplitudeOutputL2Norm
  have hcomplementENN := generalDelta_logDegree_strictComplement_globalLogarithmicTail
    n r hn hr hδ hδone hmeshD htolerance htau htailD hlog hrho hscale
  have hdelta_nonneg : 0 ≤ 2 * δ :=
    mul_nonneg (by norm_num) hδ.le
  have htail_nonneg : 0 ≤ (Real.log (n : ℝ)) ^ (-tailD) :=
    Real.rpow_nonneg (le_trans (by norm_num) hlog.le) _
  have hcomplement :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationActualStrictComplementSourceTailEvent n r
          (generalDeltaStrictTailDegree n r δ meshD tolerance) tau
          (strictComplementMarkovRadius n scaleA tailD)) ≤
        2 * δ + logarithmicTailTolerance n tailD := by
    change ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationActualStrictComplementSourceTailEvent n r
        (generalDeltaStrictTailDegree n r δ meshD tolerance) tau
        (strictComplementMarkovRadius n scaleA tailD))).toReal ≤ _
    calc
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (initializationActualStrictComplementSourceTailEvent n r
            (generalDeltaStrictTailDegree n r δ meshD tolerance) tau
            (strictComplementMarkovRadius n scaleA tailD))).toReal ≤
          (ENNReal.ofReal (2 * δ) +
            ENNReal.ofReal ((Real.log (n : ℝ)) ^ (-tailD))).toReal :=
        (ENNReal.toReal_le_toReal (measure_ne_top _ _)
          ((ENNReal.add_ne_top).2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩)).mpr
          hcomplementENN
      _ = 2 * δ + logarithmicTailTolerance n tailD := by
        rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal hdelta_nonneg, ENNReal.toReal_ofReal htail_nonneg]
        rfl
  exact measureReal_initializationPostKickStrictReferenceGoodEvent_lower
    B A W H tau (sourceOutputMarkovRadius n sourceD)
    (strictComplementMarkovRadius n scaleA tailD) hentry hfull hcomplement

end

end MMNNTrain
