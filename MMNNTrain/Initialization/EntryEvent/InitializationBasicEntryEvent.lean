import MMNNTrain.Initialization.ProbabilityBounds.InitializationOutputBlockGoodEvent
import MMNNTrain.Initialization.EntryEvent.InitializationAllOuterWeightTails
import MMNNTrain.Initialization.EntryEvent.InitializationTangentBounds

/-!
A finite initialization entry package controlling the output blocks and the
fixed outer-weight matrix.  It supplies only deterministic entry upper
bounds; in particular it does not assert a tangent-kernel lower bound or a
Polyak--Lojasiewicz estimate.
-/

namespace MMNNTrain

open MeasureTheory
open ProbabilityTheory

noncomputable section

/-- The good complement of the maximum absolute outer-weight matrix event. -/
def outerWeightMatrixGoodEvent (n r : ℕ) (W : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  (outerWeightMatrixAbsTailEvent n r W)ᶜ

/-- The simultaneous entry event controlling output bias, output amplitudes,
and the outer-weight matrix. -/
def basicEntryEvent (n r : ℕ) (B A W : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  outputBlockGoodEvent n r B A ∩ outerWeightMatrixGoodEvent n r W

/-- The union bad event complementary to `basicEntryEvent`. -/
def basicEntryBadEvent (n r : ℕ) (B A W : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  outputBlockBadEvent n r B A ∪ outerWeightMatrixAbsTailEvent n r W

/-- The basic entry event is the complement of the corresponding union bad
event. -/
theorem basicEntryEvent_eq_compl_badEvent (n r : ℕ) (B A W : ℝ) :
    basicEntryEvent n r B A W = (basicEntryBadEvent n r B A W)ᶜ := by
  ext z
  simp only [basicEntryEvent, outputBlockGoodEvent, outerWeightMatrixGoodEvent,
    basicEntryBadEvent, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_union]
  tauto

private theorem measurableSet_abs_outerWeight_tail
    (n r : ℕ) (k : Fin n) (i : Fin r) (W : ℝ) :
    MeasurableSet (outerWeightAbsTailEvent n r k i W) := by
  change MeasurableSet ((fun z : InitializationCoordinate n r → ℝ =>
    |z (.outerWeight k i)|) ⁻¹' Set.Ici W)
  have hnorm : Measurable (fun z : InitializationCoordinate n r → ℝ =>
      ‖z (.outerWeight k i)‖) :=
    (measurable_pi_apply (.outerWeight k i : InitializationCoordinate n r)).norm
  have hIci : MeasurableSet (Set.Ici W : Set ℝ) := measurableSet_Ici
  convert hIci.preimage hnorm using 1
  ext z
  simp only [Set.mem_preimage, Real.norm_eq_abs]

/-- The finite outer-weight matrix maximum-tail event is measurable. -/
theorem measurableSet_outerWeightMatrixAbsTailEvent (n r : ℕ) (W : ℝ) :
    MeasurableSet (outerWeightMatrixAbsTailEvent n r W) := by
  rw [outerWeightMatrixAbsTailEvent]
  apply MeasurableSet.iUnion
  intro k
  rw [outerWeightRowAbsTailEvent]
  exact MeasurableSet.iUnion fun i =>
    measurableSet_abs_outerWeight_tail n r k i W

/-- The basic union bad event is measurable. -/
theorem measurableSet_basicEntryBadEvent (n r : ℕ) (B A W : ℝ) :
    MeasurableSet (basicEntryBadEvent n r B A W) := by
  exact (measurableSet_outputBlockBadEvent n r B A).union
    (measurableSet_outerWeightMatrixAbsTailEvent n r W)

/-- A point in the basic entry event has decoded outer weights bounded by
`W` in absolute value. -/
theorem basicEntryEvent_decoded_outerWeight_bounds
    (n r : ℕ) (B A W : ℝ) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ basicEntryEvent n r B A W) :
    ∀ k i, |(decodeInitialization z).1.outerWeight k i| ≤ W := by
  have hzOuter : z ∈ outerWeightMatrixGoodEvent n r W := by
    exact (show z ∈ outputBlockGoodEvent n r B A ∩ outerWeightMatrixGoodEvent n r W from hz).2
  have hzNotOuter : z ∉ outerWeightMatrixAbsTailEvent n r W := by
    simpa only [outerWeightMatrixGoodEvent, Set.mem_compl_iff] using hzOuter
  intro k i
  rw [decodeInitialization_outerWeight]
  apply le_of_lt
  apply lt_of_not_ge
  intro h
  apply hzNotOuter
  exact (mem_outerWeightMatrixAbsTailEvent_iff n r W z).2 ⟨k, i, h⟩

/-- On the basic entry event, the decoded parameters satisfy the deterministic
population-loss entry envelope. -/
theorem basicEntryEvent_populationLoss_le
    {n r : ℕ} (fixed : FixedParameters n r) (target : RealTrigPolynomial)
    (B A W : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ basicEntryEvent n r B A W) :
    populationLoss fixed (decodeInitialization z).2 target.eval ≤
      (1 / 2 : ℝ) * (B + (n : ℝ) * A + target.coefficientSum) ^ 2 := by
  apply outputBlockGoodEvent_populationLoss_le fixed target B A hB hA z
  exact (show z ∈ outputBlockGoodEvent n r B A ∩ outerWeightMatrixGoodEvent n r W from hz).1

/-- On the basic entry event, every decoded tangent-kernel diagonal has the
uniform finite upper bound induced by `A` and `W`. -/
theorem basicEntryEvent_tangentKernel_diagonal_le
    {n r : ℕ} (B A W : ℝ) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ basicEntryEvent n r B A W) (x : ℝ) :
    tangentKernel (decodeInitialization z).1 (decodeInitialization z).2 x x ≤
      1 + (n : ℝ) + ((n : ℝ) + 1) * (r : ℝ) * ((n : ℝ) * A * W) ^ 2 := by
  apply tangentKernel_diagonal_le_uniform_outputAmplitude_outerWeight
    (decodeInitialization z).1 (decodeInitialization z).2 A W hA hW
  · exact (outputBlockGoodEvent_decoded_bounds n r B A z
      (show z ∈ outputBlockGoodEvent n r B A ∩ outerWeightMatrixGoodEvent n r W from hz).1).2
  · exact basicEntryEvent_decoded_outerWeight_bounds n r B A W z hz

/-- Finite tail bound for failure of the combined basic entry event. -/
theorem initialization_basicEntry_bad_measure_le
    (n r : ℕ) {B A W : ℝ} (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (basicEntryBadEvent n r B A W) ≤
      (2 * Real.exp (-B ^ 2 / (2 * (trainableVariance n : ℝ))) +
        ∑ _k : Fin n, 2 * Real.exp (-A ^ 2 / (2 * (trainableVariance n : ℝ)))) +
      ∑ _k : Fin n, ∑ _i : Fin r,
        2 * Real.exp (-W ^ 2 / (2 * (outerWeightVariance r : ℝ))) := by
  rw [basicEntryBadEvent]
  calc
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
        (outputBlockBadEvent n r B A ∪ outerWeightMatrixAbsTailEvent n r W) ≤
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real
          (outputBlockBadEvent n r B A) +
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real
          (outerWeightMatrixAbsTailEvent n r W) :=
      measureReal_union_le _ _
    _ ≤ (2 * Real.exp (-B ^ 2 / (2 * (trainableVariance n : ℝ))) +
        ∑ _k : Fin n, 2 * Real.exp (-A ^ 2 / (2 * (trainableVariance n : ℝ)))) +
        ∑ _k : Fin n, ∑ _i : Fin r,
          2 * Real.exp (-W ^ 2 / (2 * (outerWeightVariance r : ℝ))) := by
      gcongr
      · exact initialization_outputBlock_bad_measure_le n r hB hA
      · exact initialization_outerWeight_matrix_absTail_measure_le n r hW

/-- The basic entry event has probability at least one minus its explicit
finite union-bound failure probability. -/
theorem initialization_basicEntry_measure_lower_bound
    (n r : ℕ) {B A W : ℝ} (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) :
    1 - ((2 * Real.exp (-B ^ 2 / (2 * (trainableVariance n : ℝ))) +
        ∑ _k : Fin n, 2 * Real.exp (-A ^ 2 / (2 * (trainableVariance n : ℝ)))) +
      ∑ _k : Fin n, ∑ _i : Fin r,
        2 * Real.exp (-W ^ 2 / (2 * (outerWeightVariance r : ℝ)))) ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (basicEntryEvent n r B A W) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) :=
    initializationProbabilitySpace n r
  have hBad := initialization_basicEntry_bad_measure_le n r hB hA hW
  have hComplement : μ.real (basicEntryBadEvent n r B A W) +
      μ.real (basicEntryEvent n r B A W) = 1 := by
    rw [basicEntryEvent_eq_compl_badEvent]
    exact probReal_add_probReal_compl (measurableSet_basicEntryBadEvent n r B A W)
  change 1 - _ ≤ μ.real (basicEntryEvent n r B A W)
  calc
    1 - ((2 * Real.exp (-B ^ 2 / (2 * (trainableVariance n : ℝ))) +
        ∑ _k : Fin n, 2 * Real.exp (-A ^ 2 / (2 * (trainableVariance n : ℝ)))) +
      ∑ _k : Fin n, ∑ _i : Fin r,
        2 * Real.exp (-W ^ 2 / (2 * (outerWeightVariance r : ℝ)))) ≤
        1 - μ.real (basicEntryBadEvent n r B A W) := by
      exact sub_le_sub_left hBad 1
    _ = μ.real (basicEntryEvent n r B A W) := by linarith

end

end MMNNTrain
