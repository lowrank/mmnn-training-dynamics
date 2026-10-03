import MMNNTrain.Initialization.EntryEvent.InitializationBasicEntryUniformSupport
import MMNNTrain.Initialization.EntryEvent.InitializationTrainableTails

/-!
The full finite initialization entry event: basic output/outer-weight control,
probability-one compact fixed-block support, and a finite bound on each
remaining trainable coordinate.
-/

namespace MMNNTrain

open MeasureTheory
open ProbabilityTheory

noncomputable section

/-- The full entry event combines the basic compact-supported entry event
with the complement of the remaining trainable-coordinate tail event. -/
def fullEntryEvent (n r : ℕ) (B A W H : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  basicEntryUniformSupportEvent n r B A W ∩ (remainingTrainableAbsTailEvent n r H)ᶜ

/-- The charged failure event for `fullEntryEvent`; compact fixed-block
support does not appear because it holds almost everywhere. -/
def fullEntryBadEvent (n r : ℕ) (B A W H : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  basicEntryBadEvent n r B A W ∪ remainingTrainableAbsTailEvent n r H

private theorem measurableSet_abs_coordinate_tail
    (n r : ℕ) (tag : InitializationCoordinate n r) (H : ℝ) :
    MeasurableSet {z : InitializationCoordinate n r → ℝ | H ≤ |z tag|} := by
  change MeasurableSet ((fun z : InitializationCoordinate n r → ℝ => ‖z tag‖) ⁻¹'
    Set.Ici H)
  exact measurableSet_Ici.preimage ((measurable_pi_apply tag).norm)

/-- The remaining trainable-coordinate tail event is measurable. -/
theorem measurableSet_remainingTrainableAbsTailEvent (n r : ℕ) (H : ℝ) :
    MeasurableSet (remainingTrainableAbsTailEvent n r H) := by
  rw [remainingTrainableAbsTailEvent]
  refine (measurableSet_outputBiasAbsTailEvent n r H).union ?_ |>.union ?_
  · exact MeasurableSet.iUnion fun i => by
      simpa only [hiddenBiasAbsTailEvent] using
        measurableSet_abs_coordinate_tail n r (.hiddenBias i) H
  · exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j => by
      simpa only [hiddenWeightAbsTailEvent] using
        measurableSet_abs_coordinate_tail n r (.hiddenWeight i j) H

/-- The charged full failure event is measurable. -/
theorem measurableSet_fullEntryBadEvent (n r : ℕ) (B A W H : ℝ) :
    MeasurableSet (fullEntryBadEvent n r B A W H) :=
  (measurableSet_basicEntryBadEvent n r B A W).union
    (measurableSet_remainingTrainableAbsTailEvent n r H)

/-- Membership in the full event includes membership in the compact-supported
basic entry event. -/
theorem fullEntryEvent_mem_basicEntryUniformSupportEvent
    {n r : ℕ} (B A W H : ℝ) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H) :
    z ∈ basicEntryUniformSupportEvent n r B A W :=
  (show z ∈ basicEntryUniformSupportEvent n r B A W ∩
    (remainingTrainableAbsTailEvent n r H)ᶜ from hz).1

/-- Membership in the full event excludes the remaining trainable tail. -/
theorem fullEntryEvent_not_mem_remainingTrainableAbsTailEvent
    {n r : ℕ} (B A W H : ℝ) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H) :
    z ∉ remainingTrainableAbsTailEvent n r H := by
  simpa only [Set.mem_compl_iff] using
    (show z ∈ basicEntryUniformSupportEvent n r B A W ∩
      (remainingTrainableAbsTailEvent n r H)ᶜ from hz).2

/-- The full entry event retains compact support for the decoded uniform
fixed block. -/
theorem fullEntryEvent_decoded_fixed_mem_compactUniformFixedBlock
    {n r : ℕ} (B A W H : ℝ) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H) :
    (decodeInitialization z).1 ∈ compactUniformFixedBlock n r :=
  basicEntryUniformSupportEvent_decoded_fixed_mem_compactUniformFixedBlock B A W z
    (fullEntryEvent_mem_basicEntryUniformSupportEvent B A W H z hz)

/-- The full entry event retains the basic finite outer-weight coordinate
bound. -/
theorem fullEntryEvent_decoded_outerWeight_bounds
    {n r : ℕ} (B A W H : ℝ) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H) :
    ∀ k i, |(decodeInitialization z).1.outerWeight k i| ≤ W := by
  apply basicEntryEvent_decoded_outerWeight_bounds n r B A W z
  exact (show z ∈ basicEntryEvent n r B A W ∩ allUniformFixedBlockEvent n r from
    fullEntryEvent_mem_basicEntryUniformSupportEvent B A W H z hz).1

/-- The coordinatewise outer-weight cap gives the canonical finite-row
`\ell^1` envelope used by the first-kick covariance transport. -/
theorem fullEntryEvent_decoded_outerWeight_row_sum_le
    {n r : ℕ} (B A W H : ℝ) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H) (k : Fin n) :
    ∑ i, |(decodeInitialization z).1.outerWeight k i| ≤ (r : ℝ) * W := by
  calc
    ∑ i, |(decodeInitialization z).1.outerWeight k i| ≤ ∑ _i : Fin r, W := by
      apply Finset.sum_le_sum
      intro i _
      exact fullEntryEvent_decoded_outerWeight_bounds B A W H z hz k i
    _ = (r : ℝ) * W := by simp

/-- The full entry event retains the basic output-bias and output-amplitude
coordinate bounds. -/
theorem fullEntryEvent_decoded_outputBlock_bounds
    {n r : ℕ} (B A W H : ℝ) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H) :
    |(decodeInitialization z).2.outputBias| ≤ B ∧
      ∀ k, |(decodeInitialization z).2.outputAmplitude k| ≤ A := by
  apply outputBlockGoodEvent_decoded_bounds n r B A z
  exact (show z ∈ outputBlockGoodEvent n r B A ∩ outerWeightMatrixGoodEvent n r W from
    (show z ∈ basicEntryEvent n r B A W ∩ allUniformFixedBlockEvent n r from
      fullEntryEvent_mem_basicEntryUniformSupportEvent B A W H z hz).1).1

/-- The remaining trainable coordinates of a decoded full-entry sample lie
strictly below the separate threshold `H`. -/
theorem fullEntryEvent_decoded_remainingTrainable_bounds
    {n r : ℕ} (B A W H : ℝ) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H) :
    |(decodeInitialization z).2.outputBias| < H ∧
      (∀ i, |(decodeInitialization z).2.hiddenBias i| < H) ∧
      ∀ i j, |(decodeInitialization z).2.hiddenWeight i j| < H := by
  have hnot := fullEntryEvent_not_mem_remainingTrainableAbsTailEvent B A W H z hz
  constructor
  · rw [decodeInitialization_outputBias]
    apply lt_of_not_ge
    intro h
    exact hnot ((mem_remainingTrainableAbsTailEvent_iff n r H z).2 (Or.inl h))
  constructor
  · intro i
    rw [decodeInitialization_hiddenBias]
    apply lt_of_not_ge
    intro h
    exact hnot ((mem_remainingTrainableAbsTailEvent_iff n r H z).2
      (Or.inr (Or.inl ⟨i, h⟩)))
  · intro i j
    rw [decodeInitialization_hiddenWeight]
    apply lt_of_not_ge
    intro h
    exact hnot ((mem_remainingTrainableAbsTailEvent_iff n r H z).2
      (Or.inr (Or.inr ⟨i, j, h⟩)))

/-- The full event retains the basic decoded population-loss entry envelope. -/
theorem fullEntryEvent_decoded_populationLoss_le
    {n r : ℕ} (target : RealTrigPolynomial) (B A W H : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H) :
    populationLoss (decodeInitialization z).1 (decodeInitialization z).2 target.eval ≤
      (1 / 2 : ℝ) * (B + (n : ℝ) * A + target.coefficientSum) ^ 2 :=
  basicEntryUniformSupportEvent_decoded_populationLoss_le target B A W hB hA z
    (fullEntryEvent_mem_basicEntryUniformSupportEvent B A W H z hz)

/-- The full event retains the basic tangent-kernel diagonal entry envelope. -/
theorem fullEntryEvent_tangentKernel_diagonal_le
    {n r : ℕ} (B A W H : ℝ) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H) (x : ℝ) :
    tangentKernel (decodeInitialization z).1 (decodeInitialization z).2 x x ≤
      1 + (n : ℝ) + ((n : ℝ) + 1) * (r : ℝ) * ((n : ℝ) * A * W) ^ 2 :=
  basicEntryUniformSupportEvent_tangentKernel_diagonal_le B A W hA hW z
    (fullEntryEvent_mem_basicEntryUniformSupportEvent B A W H z hz) x

/-- Up to the probability-one compact support event, full entry is exactly
the complement of the charged union of basic and remaining-coordinate tails. -/
theorem ae_eq_fullEntryEvent_compl_fullEntryBadEvent (n r : ℕ) (B A W H : ℝ) :
    fullEntryEvent n r B A W H =ᵐ[
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))]
      (fullEntryBadEvent n r B A W H)ᶜ := by
  filter_upwards [ae_eq_basicEntryUniformSupportEvent_basicEntryEvent n r B A W]
      with z hz
  apply propext
  change (z ∈ basicEntryUniformSupportEvent n r B A W ∧
      z ∉ remainingTrainableAbsTailEvent n r H) ↔
    z ∉ (basicEntryBadEvent n r B A W ∪ remainingTrainableAbsTailEvent n r H)
  have hbasic : z ∈ basicEntryUniformSupportEvent n r B A W ↔
      z ∉ basicEntryBadEvent n r B A W := by
    change basicEntryUniformSupportEvent n r B A W z ↔
      z ∉ basicEntryBadEvent n r B A W
    rw [hz, basicEntryEvent_eq_compl_badEvent]
    rfl
  constructor
  · rintro ⟨hentry, hremaining⟩ hbad
    rcases hbad with hbad | hbad
    · exact (hbasic.mp hentry) hbad
    · exact hremaining hbad
  · intro hbad
    constructor
    · apply hbasic.mpr
      intro hbasic
      exact hbad (Or.inl hbasic)
    · intro hremaining
      exact hbad (Or.inr hremaining)

/-- The full entry event has the explicit lower real-probability bound given
by the basic-entry and remaining-trainable finite union bounds. -/
theorem initialization_fullEntry_measure_lower_bound
    (n r : ℕ) {B A W H : ℝ} (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H) :
    1 -
      (((2 * Real.exp (-B ^ 2 / (2 * (trainableVariance n : ℝ)) ) +
          ∑ _k : Fin n, 2 * Real.exp (-A ^ 2 / (2 * (trainableVariance n : ℝ)))) +
        ∑ _k : Fin n, ∑ _i : Fin r,
          2 * Real.exp (-W ^ 2 / (2 * (outerWeightVariance r : ℝ)))) +
      (2 * Real.exp (-H ^ 2 / (2 * (trainableVariance n : ℝ))) +
        (∑ _i : Fin r, 2 * Real.exp (-H ^ 2 / (2 * (trainableVariance n : ℝ)))) +
        ∑ _i : Fin r, ∑ _j : Fin n,
          2 * Real.exp (-H ^ 2 / (2 * (trainableVariance n : ℝ))))) ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (fullEntryEvent n r B A W H) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  have hbasic := initialization_basicEntry_bad_measure_le n r hB hA hW
  have hremaining := initialization_remainingTrainable_absTail_measure_le n r hH
  have hbad : μ.real (fullEntryBadEvent n r B A W H) ≤
      ((2 * Real.exp (-B ^ 2 / (2 * (trainableVariance n : ℝ)) ) +
          ∑ _k : Fin n, 2 * Real.exp (-A ^ 2 / (2 * (trainableVariance n : ℝ)))) +
        ∑ _k : Fin n, ∑ _i : Fin r,
          2 * Real.exp (-W ^ 2 / (2 * (outerWeightVariance r : ℝ)))) +
      (2 * Real.exp (-H ^ 2 / (2 * (trainableVariance n : ℝ))) +
        (∑ _i : Fin r, 2 * Real.exp (-H ^ 2 / (2 * (trainableVariance n : ℝ)))) +
        ∑ _i : Fin r, ∑ _j : Fin n,
          2 * Real.exp (-H ^ 2 / (2 * (trainableVariance n : ℝ)))) := by
    rw [show fullEntryBadEvent n r B A W H =
      basicEntryBadEvent n r B A W ∪ remainingTrainableAbsTailEvent n r H by rfl]
    calc
      μ.real (basicEntryBadEvent n r B A W ∪ remainingTrainableAbsTailEvent n r H) ≤
          μ.real (basicEntryBadEvent n r B A W) +
            μ.real (remainingTrainableAbsTailEvent n r H) :=
        measureReal_union_le _ _
      _ ≤ ((2 * Real.exp (-B ^ 2 / (2 * (trainableVariance n : ℝ)) ) +
          ∑ _k : Fin n, 2 * Real.exp (-A ^ 2 / (2 * (trainableVariance n : ℝ)))) +
        ∑ _k : Fin n, ∑ _i : Fin r,
          2 * Real.exp (-W ^ 2 / (2 * (outerWeightVariance r : ℝ)))) +
        (2 * Real.exp (-H ^ 2 / (2 * (trainableVariance n : ℝ))) +
          (∑ _i : Fin r, 2 * Real.exp (-H ^ 2 / (2 * (trainableVariance n : ℝ)))) +
          ∑ _i : Fin r, ∑ _j : Fin n,
            2 * Real.exp (-H ^ 2 / (2 * (trainableVariance n : ℝ)))) := by
        gcongr
  have hcomplement : μ.real (fullEntryBadEvent n r B A W H) +
      μ.real (fullEntryBadEvent n r B A W H)ᶜ = 1 :=
    probReal_add_probReal_compl (measurableSet_fullEntryBadEvent n r B A W H)
  have hgood : μ.real (fullEntryEvent n r B A W H) =
      μ.real (fullEntryBadEvent n r B A W H)ᶜ :=
    measureReal_congr (ae_eq_fullEntryEvent_compl_fullEntryBadEvent n r B A W H)
  change 1 - _ ≤ μ.real (fullEntryEvent n r B A W H)
  calc
    1 - _ ≤ 1 - μ.real (fullEntryBadEvent n r B A W H) := sub_le_sub_left hbad 1
    _ = μ.real (fullEntryBadEvent n r B A W H)ᶜ := by linarith
    _ = μ.real (fullEntryEvent n r B A W H) := hgood.symm

end

end MMNNTrain
