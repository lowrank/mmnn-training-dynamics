import MMNNTrain.Initialization.ProbabilityBounds.InitializationTails

/-!
Two-sided Gaussian tail bounds for the initialized trainable coordinates not
covered by the output-amplitude block: the output bias, hidden biases, and
hidden weights.
-/

namespace MMNNTrain

open MeasureTheory
open ProbabilityTheory

noncomputable section

/-- A generic two-sided tail transfer for any coordinate with the initialized
trainable Gaussian law. -/
theorem initialization_trainableCoordinate_absTail_measure_le
    (n r : ℕ) (tag : InitializationCoordinate n r)
    (hLaw : HasLaw (Function.eval tag) (gaussianReal 0 (trainableVariance n))
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)))
    {ε : ℝ} (hε : 0 ≤ ε) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      {z | ε ≤ |z tag|} ≤
      2 * Real.exp (-ε ^ 2 / (2 * (trainableVariance n : ℝ))) := by
  have hSubgaussian :
      HasSubgaussianMGF (Function.eval tag) (trainableVariance n)
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)) := by
    apply (HasSubgaussianMGF.id_map_iff hLaw.aemeasurable).mp
    rw [hLaw.map_eq]
    exact hasSubgaussianMGF_id_centeredGaussian (trainableVariance n)
  have hPos :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        {z | ε ≤ z tag} ≤
        Real.exp (-ε ^ 2 / (2 * (trainableVariance n : ℝ))) :=
    hSubgaussian.measure_ge_le hε
  have hNeg :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        {z | ε ≤ -z tag} ≤
        Real.exp (-ε ^ 2 / (2 * (trainableVariance n : ℝ))) := by
    simpa only [Pi.neg_apply] using hSubgaussian.neg.measure_ge_le hε
  have hAbs :
      ({z : InitializationCoordinate n r → ℝ | ε ≤ |z tag|}) =
        {z | ε ≤ z tag} ∪ {z | ε ≤ -z tag} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    exact le_abs
  rw [hAbs]
  calc
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
        ({z | ε ≤ z tag} ∪ {z | ε ≤ -z tag}) ≤
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real {z | ε ≤ z tag} +
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real {z | ε ≤ -z tag} :=
      measureReal_union_le _ _
    _ ≤ Real.exp (-ε ^ 2 / (2 * (trainableVariance n : ℝ))) +
        Real.exp (-ε ^ 2 / (2 * (trainableVariance n : ℝ))) := by
      gcongr
    _ = 2 * Real.exp (-ε ^ 2 / (2 * (trainableVariance n : ℝ))) := by ring

/-- The absolute-tail event for the initialized trainable output bias. -/
def outputBiasAbsTailEvent (n r : ℕ) (ε : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  {z | ε ≤ |z (.outputBias : InitializationCoordinate n r)|}

/-- The absolute-tail event for one initialized hidden bias. -/
def hiddenBiasAbsTailEvent (n r : ℕ) (i : Fin r) (ε : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  {z | ε ≤ |z (.hiddenBias i : InitializationCoordinate n r)|}

/-- The absolute-tail event for one initialized hidden weight. -/
def hiddenWeightAbsTailEvent (n r : ℕ) (i : Fin r) (j : Fin n) (ε : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  {z | ε ≤ |z (.hiddenWeight i j : InitializationCoordinate n r)|}

/-- Two-sided tail for the initialized trainable output bias. -/
theorem initialization_outputBias_absTail_measure_le
    (n r : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (outputBiasAbsTailEvent n r ε) ≤
      2 * Real.exp (-ε ^ 2 / (2 * (trainableVariance n : ℝ))) :=
  by
    simpa only [outputBiasAbsTailEvent] using
      (initialization_trainableCoordinate_absTail_measure_le n r .outputBias
        (initialization_outputBias_hasLaw n r) hε)

/-- Two-sided tail for one initialized hidden-bias coordinate. -/
theorem initialization_hiddenBias_absTail_measure_le
    (n r : ℕ) (i : Fin r) {ε : ℝ} (hε : 0 ≤ ε) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (hiddenBiasAbsTailEvent n r i ε) ≤
      2 * Real.exp (-ε ^ 2 / (2 * (trainableVariance n : ℝ))) :=
  by
    simpa only [hiddenBiasAbsTailEvent] using
      (initialization_trainableCoordinate_absTail_measure_le n r (.hiddenBias i)
        (initialization_hiddenBias_hasLaw n r i) hε)

/-- Two-sided tail for one initialized hidden-weight coordinate. -/
theorem initialization_hiddenWeight_absTail_measure_le
    (n r : ℕ) (i : Fin r) (j : Fin n) {ε : ℝ} (hε : 0 ≤ ε) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (hiddenWeightAbsTailEvent n r i j ε) ≤
      2 * Real.exp (-ε ^ 2 / (2 * (trainableVariance n : ℝ))) :=
  by
    simpa only [hiddenWeightAbsTailEvent] using
      (initialization_trainableCoordinate_absTail_measure_le n r (.hiddenWeight i j)
        (initialization_hiddenWeight_hasLaw n r i j) hε)

/-- The event that any remaining trainable coordinate has absolute value at
least `ε`.  Output amplitudes are intentionally excluded. -/
def remainingTrainableAbsTailEvent (n r : ℕ) (ε : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  (outputBiasAbsTailEvent n r ε ∪
    ⋃ i, hiddenBiasAbsTailEvent n r i ε) ∪
    ⋃ i, ⋃ j, hiddenWeightAbsTailEvent n r i j ε

/-- Exact coordinatewise membership characterization of the remaining
trainable-block tail event. -/
theorem mem_remainingTrainableAbsTailEvent_iff (n r : ℕ) (ε : ℝ)
    (z : InitializationCoordinate n r → ℝ) :
    z ∈ remainingTrainableAbsTailEvent n r ε ↔
      ε ≤ |z (.outputBias : InitializationCoordinate n r)| ∨
      (∃ i : Fin r, ε ≤ |z (.hiddenBias i : InitializationCoordinate n r)|) ∨
      ∃ i : Fin r, ∃ j : Fin n,
        ε ≤ |z (.hiddenWeight i j : InitializationCoordinate n r)| := by
  simp only [remainingTrainableAbsTailEvent, outputBiasAbsTailEvent,
    hiddenBiasAbsTailEvent, hiddenWeightAbsTailEvent, Set.mem_union,
    Set.mem_iUnion, Set.mem_ofPred_eq]
  tauto

/-- A finite union bound for the remaining trainable blocks, excluding the
separately treated output-amplitude coordinates. -/
theorem initialization_remainingTrainable_absTail_measure_le
    (n r : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (remainingTrainableAbsTailEvent n r ε) ≤
      2 * Real.exp (-ε ^ 2 / (2 * (trainableVariance n : ℝ))) +
      (∑ _i : Fin r, 2 * Real.exp (-ε ^ 2 / (2 * (trainableVariance n : ℝ)))) +
      (∑ _i : Fin r, ∑ _j : Fin n,
        2 * Real.exp (-ε ^ 2 / (2 * (trainableVariance n : ℝ)))) := by
  let A : Set (InitializationCoordinate n r → ℝ) :=
    outputBiasAbsTailEvent n r ε
  let B : Set (InitializationCoordinate n r → ℝ) :=
    ⋃ i, hiddenBiasAbsTailEvent n r i ε
  let C : Set (InitializationCoordinate n r → ℝ) :=
    ⋃ i, ⋃ j, hiddenWeightAbsTailEvent n r i j ε
  have hA :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real A ≤
        2 * Real.exp (-ε ^ 2 / (2 * (trainableVariance n : ℝ))) := by
    exact initialization_outputBias_absTail_measure_le n r hε
  have hB :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real B ≤
        ∑ _i : Fin r, 2 * Real.exp (-ε ^ 2 / (2 * (trainableVariance n : ℝ))) := by
    calc
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real B ≤
        ∑ i, (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real
          (hiddenBiasAbsTailEvent n r i ε) :=
        measureReal_iUnion_fintype_le (fun i : Fin r =>
          hiddenBiasAbsTailEvent n r i ε)
      _ ≤ ∑ _i : Fin r, 2 * Real.exp (-ε ^ 2 / (2 * (trainableVariance n : ℝ))) := by
        apply Finset.sum_le_sum
        intro i _
        exact initialization_hiddenBias_absTail_measure_le n r i hε
  have hC :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real C ≤
        ∑ _i : Fin r, ∑ _j : Fin n,
          2 * Real.exp (-ε ^ 2 / (2 * (trainableVariance n : ℝ))) := by
    calc
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real C ≤
        ∑ i, (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real
          (⋃ j, hiddenWeightAbsTailEvent n r i j ε) :=
        measureReal_iUnion_fintype_le (fun i : Fin r =>
          ⋃ j, hiddenWeightAbsTailEvent n r i j ε)
      _ ≤ ∑ i, ∑ j, (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real
          (hiddenWeightAbsTailEvent n r i j ε) := by
        apply Finset.sum_le_sum
        intro i _
        exact measureReal_iUnion_fintype_le (fun j : Fin n =>
          hiddenWeightAbsTailEvent n r i j ε)
      _ ≤ ∑ _i : Fin r, ∑ _j : Fin n,
          2 * Real.exp (-ε ^ 2 / (2 * (trainableVariance n : ℝ))) := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        exact initialization_hiddenWeight_absTail_measure_le n r i j hε
  rw [show remainingTrainableAbsTailEvent n r ε = (A ∪ B) ∪ C by rfl]
  calc
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real ((A ∪ B) ∪ C) ≤
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real (A ∪ B) +
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real C :=
      measureReal_union_le _ _
    _ ≤ ((initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real A +
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real B) +
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real C := by
      gcongr
      exact measureReal_union_le _ _
    _ ≤ (2 * Real.exp (-ε ^ 2 / (2 * (trainableVariance n : ℝ))) +
        ∑ _i : Fin r, 2 * Real.exp (-ε ^ 2 / (2 * (trainableVariance n : ℝ)))) +
        ∑ _i : Fin r, ∑ _j : Fin n,
          2 * Real.exp (-ε ^ 2 / (2 * (trainableVariance n : ℝ))) := by
      gcongr
    _ = 2 * Real.exp (-ε ^ 2 / (2 * (trainableVariance n : ℝ))) +
        (∑ _i : Fin r, 2 * Real.exp (-ε ^ 2 / (2 * (trainableVariance n : ℝ)))) +
        (∑ _i : Fin r, ∑ _j : Fin n,
          2 * Real.exp (-ε ^ 2 / (2 * (trainableVariance n : ℝ)))) := by ring

end

end MMNNTrain
