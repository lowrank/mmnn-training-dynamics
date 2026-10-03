import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibration
import MMNNTrain.Initialization.Compression.Taylor.InitializationDirectTaylorH10CompactifiedScoreGlobalTail

/-!
Calibration of the direct-Taylor conditional Cauchy event.

The raw radius-seven Cauchy event already has a finite `1 - 2 * δ`
probability ledger.  The conditional direct-Taylor argument exposes a
non-amplitude environment instead.  This module composes the raw-event
invariance transport with that existing ledger, and then inserts the result
into the strict-high source tail.  It leaves the ordinary source tail and the
explicit direct-Taylor Markov charge visible.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The calibrated raw radius-seven Cauchy event controls failure of the
exposed direct-Taylor Cauchy condition with its literal `2 * δ` charge. -/
theorem measure_map_directTaylorH10CauchyEnvironmentPairEvent_compl_le_tailCalibrated
    {n r M : ℕ} (tau : ℝ) (N : ℕ) (hn : n ≠ 0) (hr : r ≠ 0) (hN : 0 < N)
    {δ : ℝ} (hδ : 0 < δ)
    (hnodeBudget : δ / 2 < 8 * (complexDiskLatticeNodeTailCount r N : ℝ))
    (henergyBudget : δ / 2 ≤ 4 * (r : ℝ) * (n : ℝ))
    (hbiasBudget : δ ≤ 4 * (r : ℝ))
    (houtputBudget : δ ≤ 8 * (n : ℝ) * (complexDiskLatticeMesh 7 N).card)
    (houterBudget : δ ≤ 4 * (n : ℝ) * (r : ℝ)) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (initializationDirectTaylorH10StrictEnvironmentHigh n r M tau)
      (initializationDirectTaylorH10CauchyEnvironmentPairEvent n r N
        (complexDiskLatticeNodeThreshold r 7 N (δ / 2))
        (complexDiskLatticeEnergyThreshold n r (δ / 2))
        (initializationComplexDiskLatticeFullHiddenBiasThreshold n r δ)
        (initializationComplexDiskLatticeFullHiddenOuterFeatureOutputTailThreshold n N
          (initializationComplexDiskLatticeFullHiddenEnvelope n 7 N
            (complexDiskLatticeNodeThreshold r 7 N (δ / 2))
            (complexDiskLatticeEnergyThreshold n r (δ / 2))
            (initializationComplexDiskLatticeFullHiddenBiasThreshold n r δ)) δ)
        (initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold
          n r δ))ᶜ ≤ ENNReal.ofReal (2 * δ) := by
  exact measure_map_directTaylorH10CauchyEnvironmentPairEvent_compl_le_of_rawGoodEvent_lower
    (M := M) tau N
    (complexDiskLatticeNodeThreshold r 7 N (δ / 2))
    (complexDiskLatticeEnergyThreshold n r (δ / 2))
    (initializationComplexDiskLatticeFullHiddenBiasThreshold n r δ)
    (initializationComplexDiskLatticeFullHiddenOuterFeatureOutputTailThreshold n N
      (initializationComplexDiskLatticeFullHiddenEnvelope n 7 N
        (complexDiskLatticeNodeThreshold r 7 N (δ / 2))
        (complexDiskLatticeEnergyThreshold n r (δ / 2))
        (initializationComplexDiskLatticeFullHiddenBiasThreshold n r δ)) δ)
    (initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold n r δ)
    (2 * δ)
    (initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent_radiusSeven_measureReal_lower_tail_calibrated
      n r N hn hr hN hδ hnodeBudget henergyBudget hbiasBudget houtputBudget
      houterBudget)

/-- The calibrated raw Cauchy ledger controls the literal direct-Taylor
strict-complement source tail itself.  Keeping this intermediate statement
separate lets downstream split arguments pay the Cauchy failure only where it
is actually used. -/
theorem measure_initializationDirectTaylorH10StrictComplementSourceTailEvent_le_tailCalibrated
    {n r M : ℕ} (N : ℕ) (tau : ℝ) (hn : n ≠ 0) (hr : r ≠ 0) (hN : 0 < N)
    (hM : 10 ≤ M) (htau : 0 ≤ tau) {δ : ℝ} (hδ : 0 < δ)
    (hnodeBudget : δ / 2 < 8 * (complexDiskLatticeNodeTailCount r N : ℝ))
    (henergyBudget : δ / 2 ≤ 4 * (r : ℝ) * (n : ℝ))
    (hbiasBudget : δ ≤ 4 * (r : ℝ))
    (houtputBudget : δ ≤ 8 * (n : ℝ) * (complexDiskLatticeMesh 7 N).card)
    (houterBudget : δ ≤ 4 * (n : ℝ) * (r : ℝ))
    {radius : ℝ} (hradius : 0 < radius) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationDirectTaylorH10StrictComplementSourceTailEvent n r M tau radius) ≤
      ENNReal.ofReal (2 * δ) +
        ENNReal.ofReal ((1 / 3 : ℝ) *
          (tau * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ) +
            initializationDirectTaylorH10CauchyRemainderEnvelope n r N
              (complexDiskLatticeEnergyThreshold n r (δ / 2))
              (initializationComplexDiskLatticeFullHiddenOuterFeatureOutputTailThreshold n N
                (initializationComplexDiskLatticeFullHiddenEnvelope n 7 N
                  (complexDiskLatticeNodeThreshold r 7 N (δ / 2))
                  (complexDiskLatticeEnergyThreshold n r (δ / 2))
                  (initializationComplexDiskLatticeFullHiddenBiasThreshold n r δ)) δ)
              (initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold
                n r δ) M) ^ 2 / radius ^ 2) := by
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationDirectTaylorH10StrictComplementSourceTailEvent n r M tau radius) ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
          (initializationDirectTaylorH10StrictEnvironmentHigh n r M tau)
          (initializationDirectTaylorH10CauchyEnvironmentPairEvent n r N
            (complexDiskLatticeNodeThreshold r 7 N (δ / 2))
            (complexDiskLatticeEnergyThreshold n r (δ / 2))
            (initializationComplexDiskLatticeFullHiddenBiasThreshold n r δ)
            (initializationComplexDiskLatticeFullHiddenOuterFeatureOutputTailThreshold n N
              (initializationComplexDiskLatticeFullHiddenEnvelope n 7 N
                (complexDiskLatticeNodeThreshold r 7 N (δ / 2))
                (complexDiskLatticeEnergyThreshold n r (δ / 2))
                (initializationComplexDiskLatticeFullHiddenBiasThreshold n r δ)) δ)
            (initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold
              n r δ))ᶜ +
          ENNReal.ofReal ((1 / 3 : ℝ) *
            (tau * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ) +
              initializationDirectTaylorH10CauchyRemainderEnvelope n r N
                (complexDiskLatticeEnergyThreshold n r (δ / 2))
                (initializationComplexDiskLatticeFullHiddenOuterFeatureOutputTailThreshold n N
                  (initializationComplexDiskLatticeFullHiddenEnvelope n 7 N
                    (complexDiskLatticeNodeThreshold r 7 N (δ / 2))
                    (complexDiskLatticeEnergyThreshold n r (δ / 2))
                    (initializationComplexDiskLatticeFullHiddenBiasThreshold n r δ)) δ)
                (initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold
                  n r δ) M) ^ 2 / radius ^ 2) := by
      have hpair : initializationDirectTaylorH10CauchyEnvironmentPairEvent n r N
          (complexDiskLatticeNodeThreshold r 7 N (δ / 2))
          (complexDiskLatticeEnergyThreshold n r (δ / 2))
          (initializationComplexDiskLatticeFullHiddenBiasThreshold n r δ)
          (initializationComplexDiskLatticeFullHiddenOuterFeatureOutputTailThreshold n N
            (initializationComplexDiskLatticeFullHiddenEnvelope n 7 N
              (complexDiskLatticeNodeThreshold r 7 N (δ / 2))
              (complexDiskLatticeEnergyThreshold n r (δ / 2))
              (initializationComplexDiskLatticeFullHiddenBiasThreshold n r δ)) δ)
          (initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold n r δ) =
          (initializationDirectTaylorH10CauchyEnvironmentEvent n r N
            (complexDiskLatticeNodeThreshold r 7 N (δ / 2))
            (complexDiskLatticeEnergyThreshold n r (δ / 2))
            (initializationComplexDiskLatticeFullHiddenBiasThreshold n r δ)
            (initializationComplexDiskLatticeFullHiddenOuterFeatureOutputTailThreshold n N
              (initializationComplexDiskLatticeFullHiddenEnvelope n 7 N
                (complexDiskLatticeNodeThreshold r 7 N (δ / 2))
                (complexDiskLatticeEnergyThreshold n r (δ / 2))
                (initializationComplexDiskLatticeFullHiddenBiasThreshold n r δ)) δ)
            (initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold n r δ))
            ×ˢ Set.univ := by
        ext p
        simp only [initializationDirectTaylorH10CauchyEnvironmentPairEvent,
          Set.mem_setOf_eq, Set.mem_prod, Set.mem_univ, and_true]
      rw [hpair]
      exact
        measure_initializationDirectTaylorH10StrictComplementSourceTailEvent_le_of_cauchyEnvironment
          (M := M) N
          (complexDiskLatticeNodeThreshold r 7 N (δ / 2))
          (complexDiskLatticeEnergyThreshold n r (δ / 2))
          (initializationComplexDiskLatticeFullHiddenBiasThreshold n r δ)
          (initializationComplexDiskLatticeFullHiddenOuterFeatureOutputTailThreshold n N
            (initializationComplexDiskLatticeFullHiddenEnvelope n 7 N
              (complexDiskLatticeNodeThreshold r 7 N (δ / 2))
              (complexDiskLatticeEnergyThreshold n r (δ / 2))
              (initializationComplexDiskLatticeFullHiddenBiasThreshold n r δ)) δ)
          (initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold n r δ)
          tau hn hN hM htau hradius
    _ ≤ ENNReal.ofReal (2 * δ) +
          ENNReal.ofReal ((1 / 3 : ℝ) *
            (tau * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ) +
              initializationDirectTaylorH10CauchyRemainderEnvelope n r N
                (complexDiskLatticeEnergyThreshold n r (δ / 2))
                (initializationComplexDiskLatticeFullHiddenOuterFeatureOutputTailThreshold n N
                  (initializationComplexDiskLatticeFullHiddenEnvelope n 7 N
                    (complexDiskLatticeNodeThreshold r 7 N (δ / 2))
                    (complexDiskLatticeEnergyThreshold n r (δ / 2))
                    (initializationComplexDiskLatticeFullHiddenBiasThreshold n r δ)) δ)
                (initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold
                  n r δ) M) ^ 2 / radius ^ 2) :=
      add_le_add_left
        (measure_map_directTaylorH10CauchyEnvironmentPairEvent_compl_le_tailCalibrated
          (M := M) tau N hn hr hN hδ hnodeBudget henergyBudget hbiasBudget
          houtputBudget houterBudget) _

/-- The same calibrated Cauchy ledger turns the direct strict-high source
failure into an ordinary source-tail charge, `2 * δ`, and its explicit
rank-effective direct-Taylor Markov charge. -/
theorem measure_map_directTaylorH10StrictHighSourceBoundEvent_compl_le_tailCalibrated
    {n r M : ℕ} (N : ℕ) (tau : ℝ) (hn : n ≠ 0) (hr : r ≠ 0) (hN : 0 < N)
    (hM : 10 ≤ M) (htau : 0 ≤ tau) {δ : ℝ} (hδ : 0 < δ)
    (hnodeBudget : δ / 2 < 8 * (complexDiskLatticeNodeTailCount r N : ℝ))
    (henergyBudget : δ / 2 ≤ 4 * (r : ℝ) * (n : ℝ))
    (hbiasBudget : δ ≤ 4 * (r : ℝ))
    (houtputBudget : δ ≤ 8 * (n : ℝ) * (complexDiskLatticeMesh 7 N).card)
    (houterBudget : δ ≤ 4 * (n : ℝ) * (r : ℝ))
    (fullRadius : ℝ) {complementRadius : ℝ} (hcomplementRadius : 0 < complementRadius) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (initializationDirectTaylorH10StrictEnvironmentHigh n r M tau)
      (initializationDirectTaylorH10StrictHighSourceBoundEvent n r
        (fullRadius + complementRadius))ᶜ ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationSourceInitialAmplitudeL2HilbertTailEvent n r fullRadius) +
      ENNReal.ofReal (2 * δ) +
        ENNReal.ofReal ((1 / 3 : ℝ) *
          (tau * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ) +
            initializationDirectTaylorH10CauchyRemainderEnvelope n r N
              (complexDiskLatticeEnergyThreshold n r (δ / 2))
              (initializationComplexDiskLatticeFullHiddenOuterFeatureOutputTailThreshold n N
                (initializationComplexDiskLatticeFullHiddenEnvelope n 7 N
                  (complexDiskLatticeNodeThreshold r 7 N (δ / 2))
                  (complexDiskLatticeEnergyThreshold n r (δ / 2))
                  (initializationComplexDiskLatticeFullHiddenBiasThreshold n r δ)) δ)
              (initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold
                n r δ) M) ^ 2 / complementRadius ^ 2) := by
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationDirectTaylorH10StrictEnvironmentHigh n r M tau)
        (initializationDirectTaylorH10StrictHighSourceBoundEvent n r
          (fullRadius + complementRadius))ᶜ ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (initializationDirectTaylorH10StrictHighSourceHilbertTailEvent n r M tau
            (fullRadius + complementRadius)) :=
      measure_map_directTaylorH10StrictHighSourceBoundEvent_compl_le
        tau (fullRadius + complementRadius)
    _ ≤ (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (initializationSourceInitialAmplitudeL2HilbertTailEvent n r fullRadius) +
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (initializationDirectTaylorH10StrictComplementSourceTailEvent n r M tau
            complementRadius) :=
      measure_initializationDirectTaylorH10StrictHighSourceHilbertTailEvent_le
        tau fullRadius complementRadius
    _ ≤ (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (initializationSourceInitialAmplitudeL2HilbertTailEvent n r fullRadius) +
        (ENNReal.ofReal (2 * δ) +
          ENNReal.ofReal ((1 / 3 : ℝ) *
            (tau * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ) +
              initializationDirectTaylorH10CauchyRemainderEnvelope n r N
                (complexDiskLatticeEnergyThreshold n r (δ / 2))
                (initializationComplexDiskLatticeFullHiddenOuterFeatureOutputTailThreshold n N
                  (initializationComplexDiskLatticeFullHiddenEnvelope n 7 N
                    (complexDiskLatticeNodeThreshold r 7 N (δ / 2))
                    (complexDiskLatticeEnergyThreshold n r (δ / 2))
                    (initializationComplexDiskLatticeFullHiddenBiasThreshold n r δ)) δ)
                (initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold
                  n r δ) M) ^ 2 / complementRadius ^ 2)) :=
      add_le_add_right
        (measure_initializationDirectTaylorH10StrictComplementSourceTailEvent_le_tailCalibrated
          (M := M) N tau hn hr hN hM htau hδ hnodeBudget henergyBudget hbiasBudget
          houtputBudget houterBudget hcomplementRadius)
        ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (initializationSourceInitialAmplitudeL2HilbertTailEvent n r fullRadius))
    _ = _ := by ac_rfl

end

end MMNNTrain
